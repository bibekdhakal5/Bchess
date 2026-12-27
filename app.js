'use strict';

const appScriptUrl = document.currentScript?.src || document.baseURI;
const engineWorkerUrl = new URL('./engine.js', appScriptUrl);
const WHITE = 1;
const BLACK = -1;
const files = 'abcdefgh';
const boardElement = document.querySelector('#board');
const fields = {
  turnIndicator: document.querySelector('#turn-indicator'),
  turnText: document.querySelector('#turn-text'),
  message: document.querySelector('#game-message'),
  whiteCard: document.querySelector('#white-player'),
  blackCard: document.querySelector('#black-player'),
  whiteTurnLabel: document.querySelector('#white-turn-label'),
  blackTurnLabel: document.querySelector('#black-turn-label'),
  whiteCount: document.querySelector('#white-count'),
  blackCount: document.querySelector('#black-count'),
  moveCount: document.querySelector('#move-count'),
  moveTotal: document.querySelector('#move-total'),
  gameStatus: document.querySelector('#game-status'),
  moveList: document.querySelector('#move-list'),
  undo: document.querySelector('#undo'),
  mode: document.querySelector('#game-mode'),
  modeDescription: document.querySelector('#mode-description'),
  humanColorControl: document.querySelector('#human-color-control'),
  humanColor: document.querySelector('#human-color'),
  thinkTimeControl: document.querySelector('#think-time-control'),
  thinkTime: document.querySelector('#think-time'),
  engineStatus: document.querySelector('#engine-status'),
  pgnInput: document.querySelector('#pgn-input'),
  pgnMessage: document.querySelector('#pgn-message'),
  reviewFirst: document.querySelector('#review-first'),
  reviewPrevious: document.querySelector('#review-previous'),
  reviewPosition: document.querySelector('#review-position'),
  reviewNext: document.querySelector('#review-next'),
  reviewLast: document.querySelector('#review-last'),
  continueFromReview: document.querySelector('#continue-from-review')
};

let game = createGame();
let moveHistory = [];
let undoStack = [];
let selectedSquare = null;
let selectedTargets = new Set();
let flipped = false;
let historyCursor = 0;
let reviewMode = false;
let gameMode = fields.mode.value;
let humanSide = Number(fields.humanColor.value);
let engineWorker = null;
let inlineEngine = null;
let inlineEngineLoading = false;
let engineReady = false;
let aiThinking = false;
let aiTimer = null;
let engineError = '';

function createGame() {
  const board = Array(64).fill(0);
  const unmoved = new Set();
  for (let file = 0; file < 8; file++) {
    board[file] = WHITE;
    board[56 + file] = BLACK;
    unmoved.add(file);
    unmoved.add(56 + file);
  }
  const state = {
    board,
    unmoved,
    turn: WHITE,
    winner: 0,
    result: '',
    lastMove: null,
    repetitions: new Map()
  };
  state.repetitions.set(positionKey(state), 1);
  return state;
}

function positionKey(state) {
  const unmoved = [...state.unmoved].sort((a, b) => a - b).join(',');
  return `${state.board.join(',')}|${unmoved}|${state.turn}`;
}

function legalMovesFrom(state, from) {
  const side = state.board[from];
  if (!side || state.winner !== 0) return [];

  const rank = Math.floor(from / 8);
  const file = from % 8;
  const direction = side === WHITE ? 1 : -1;
  const nextRank = rank + direction;
  const moves = [];

  if (nextRank >= 0 && nextRank < 8) {
    const forward = nextRank * 8 + file;
    if (state.board[forward] === 0) {
      moves.push(forward);
      const doubleRank = rank + direction * 2;
      if (state.unmoved.has(from) && doubleRank >= 0 && doubleRank < 8) {
        const double = doubleRank * 8 + file;
        if (state.board[double] === 0) moves.push(double);
      }
    }

    for (const fileStep of [-1, 1]) {
      const targetFile = file + fileStep;
      if (targetFile < 0 || targetFile > 7) continue;
      const target = nextRank * 8 + targetFile;
      if (state.board[target] === -side) moves.push(target);
    }
  }

  for (const fileStep of [-1, 1]) {
    const targetFile = file + fileStep;
    if (targetFile < 0 || targetFile > 7) continue;
    const target = rank * 8 + targetFile;
    if (state.board[target] === 0) moves.push(target);
  }

  return moves;
}

function legalMovesForSide(state, side) {
  const moves = [];
  for (let from = 0; from < 64; from++) {
    if (state.board[from] !== side) continue;
    for (const to of legalMovesFrom(state, from)) moves.push({ from, to });
  }
  return moves;
}

function squareName(square) {
  return `${files[square % 8]}${Math.floor(square / 8) + 1}`;
}

function savePosition() {
  undoStack.push({
    board: game.board.slice(),
    unmoved: new Set(game.unmoved),
    turn: game.turn,
    winner: game.winner,
    result: game.result,
    lastMove: game.lastMove ? { ...game.lastMove } : null,
    repetitions: new Map(game.repetitions)
  });
}

function applyMoveToState(state, from, to) {
  if (state.winner !== 0 || state.board[from] !== state.turn ||
      !legalMovesFrom(state, from).includes(to)) return null;

  const side = state.turn;
  const captured = state.board[to] === -side;
  const irreversible = Math.floor(from / 8) !== Math.floor(to / 8) || captured;

  state.board[to] = side;
  state.board[from] = 0;
  state.unmoved.delete(from);
  state.unmoved.delete(to);
  state.turn = -side;
  state.lastMove = { from, to };

  if (irreversible) state.repetitions.clear();
  const key = positionKey(state);
  const repetitions = (state.repetitions.get(key) || 0) + 1;
  state.repetitions.set(key, repetitions);

  if ((side === WHITE && Math.floor(to / 8) === 7) ||
      (side === BLACK && Math.floor(to / 8) === 0)) {
    state.winner = side;
    state.result = `${side === WHITE ? 'White' : 'Black'} wins by reaching the goal rank.`;
  } else if (!state.board.includes(-side)) {
    state.winner = side;
    state.result = `${side === WHITE ? 'White' : 'Black'} wins by capturing every opposing pawn.`;
  } else if (repetitions >= 3) {
    state.winner = 2;
    state.result = 'Draw by threefold repetition.';
  } else if (legalMovesForSide(state, state.turn).length === 0) {
    state.winner = side;
    state.result = `${side === WHITE ? 'White' : 'Black'} wins: the opponent has no legal moves.`;
  }

  return { from, to, side, captured };
}

function playMove(from, to, source = 'player') {
  if (reviewMode || (source === 'player' && isComputerTurn())) return false;
  if (game.winner !== 0 || game.board[from] !== game.turn ||
      !legalMovesFrom(game, from).includes(to)) return false;

  savePosition();
  const applied = applyMoveToState(game, from, to);
  if (!applied) {
    undoStack.pop();
    return false;
  }
  moveHistory.push(applied);
  historyCursor = moveHistory.length;
  selectedSquare = null;
  selectedTargets.clear();
  render();
  scheduleComputerTurn();
  return true;
}

function isComputerTurn() {
  return isComputerSide(game.turn);
}

function isComputerSide(side) {
  return gameMode === 'ai-ai' ||
    (gameMode === 'player-ai' && side !== humanSide);
}

function stopEngineWorker() {
  if (aiTimer !== null) clearTimeout(aiTimer);
  aiTimer = null;
  if (engineWorker) engineWorker.terminate();
  engineWorker = null;
  engineReady = false;
  aiThinking = false;
}

function engineFailure(message) {
  stopEngineWorker();
  engineError = message;
  gameMode = 'local';
  fields.mode.value = 'local';
  updateModeControls();
  render();
  fields.message.textContent = `Engine unavailable: ${engineError}. Switched to local play.`;
}

function sendEngineCommand(command) {
  if (engineWorker) engineWorker.postMessage(command);
  else if (inlineEngine) inlineEngine.send(command);
}

function handleEngineLine(rawLine) {
  const line = String(rawLine).trim();
  if (line === 'uciok') {
    sendEngineCommand('isready');
  } else if (line === 'readyok') {
    engineReady = true;
    fields.engineStatus.textContent = gameMode === 'ai-ai'
      ? 'BCHESS engine ready for both sides.'
      : 'BCHESS engine ready.';
    render();
    scheduleComputerTurn();
  } else if (line.startsWith('bestmove ')) {
    aiThinking = false;
    const match = line.match(/^bestmove\s+([a-h][1-8])([a-h][1-8])$/);
    if (!match) {
      render();
      fields.message.textContent = 'The engine returned no legal move for this position.';
      return;
    }

    const from = coordinateToSquare(match[1]);
    const to = coordinateToSquare(match[2]);
    if (!playMove(from, to, 'engine')) {
      render();
      fields.message.textContent = `Engine returned an illegal move (${match[1]}${match[2]}).`;
    }
  }
}

function startInlineEngine() {
  fields.engineStatus.textContent = 'Loading bundled engine for direct-file play…';
  if (inlineEngine) {
    inlineEngine.onMessage(handleEngineLine);
    inlineEngine.send('ucinewgame');
    inlineEngine.send('uci');
    return;
  }
  if (inlineEngineLoading) return;

  inlineEngineLoading = true;
  const script = document.createElement('script');
  script.src = engineWorkerUrl.href;
  script.onload = () => {
    inlineEngineLoading = false;
    if (!window.BChessEngine) {
      engineFailure('The bundled engine.js did not initialize');
      return;
    }
    inlineEngine = window.BChessEngine;
    inlineEngine.onMessage(handleEngineLine);
    if (gameMode !== 'local') {
      inlineEngine.send('ucinewgame');
      inlineEngine.send('uci');
    }
  };
  script.onerror = () => {
    inlineEngineLoading = false;
    engineFailure('Could not load the bundled engine.js beside this page');
  };
  document.head.append(script);
}

function startEngineWorker() {
  if (gameMode === 'local' || engineWorker) return;
  engineError = '';
  if (location.protocol === 'file:') {
    startInlineEngine();
    return;
  }
  fields.engineStatus.textContent = 'Starting BCHESS engine…';

  let worker;
  try {
    worker = new Worker(engineWorkerUrl.href);
  } catch (error) {
    engineFailure(error.message || 'This browser could not start a Web Worker');
    return;
  }

  engineWorker = worker;
  worker.onmessage = (event) => {
    if (worker === engineWorker) handleEngineLine(event.data);
  };
  worker.onerror = (event) => {
    if (worker !== engineWorker) return;
    event.preventDefault();
    engineFailure(event.message || 'The engine worker failed to load');
  };
  worker.postMessage('uci');
}

function coordinateToSquare(name) {
  return files.indexOf(name[0]) + (Number(name[1]) - 1) * 8;
}

function scheduleComputerTurn() {
  if (reviewMode || !isComputerTurn() || game.winner !== 0 || aiThinking || aiTimer !== null ||
      !engineReady || (!engineWorker && !inlineEngine)) return;

  aiTimer = setTimeout(() => {
    aiTimer = null;
    if (reviewMode || !isComputerTurn() || game.winner !== 0) return;

    const moveTime = Math.max(1000, Number(fields.thinkTime.value));
    const moves = moveHistory.map(({ from, to }) =>
      `${squareName(from)}${squareName(to)}`).join(' ');

    aiThinking = true;
    render();
    sendEngineCommand('setoption name OpeningVariety value 0');
    sendEngineCommand(`position startpos moves ${moves}`);
    sendEngineCommand(`go movetime ${moveTime}`);
  }, gameMode === 'ai-ai' ? 180 : 0);
}

function undoMove() {
  if (!undoStack.length || aiThinking || reviewMode) return;
  stopEngineWorker();
  const undoCount = gameMode === 'player-ai' && moveHistory.length > 1 ? 2 : 1;
  for (let index = 0; index < undoCount && undoStack.length; index++) {
    const previous = undoStack.pop();
    game = {
      ...previous,
      board: previous.board.slice(),
      unmoved: new Set(previous.unmoved),
      repetitions: new Map(previous.repetitions)
    };
    moveHistory.pop();
  }
  historyCursor = moveHistory.length;
  selectedSquare = null;
  selectedTargets.clear();
  render();
  startEngineWorker();
}

function selectSquare(square) {
  if (game.winner !== 0 || aiThinking || reviewMode || isComputerTurn()) return;
  if (selectedSquare !== null && selectedTargets.has(square)) {
    playMove(selectedSquare, square);
    return;
  }
  if (game.board[square] === game.turn) {
    selectedSquare = square;
    selectedTargets = new Set(legalMovesFrom(game, square));
  } else {
    selectedSquare = null;
    selectedTargets.clear();
  }
  render();
}

function renderPlayers() {
  const whitePawns = game.board.filter((piece) => piece === WHITE).length;
  const blackPawns = game.board.filter((piece) => piece === BLACK).length;
  const turnLabel = (side) => {
    if (game.winner === side) return 'Winner';
    if (game.winner === 2) return 'Draw';
    if (game.turn === side && isComputerSide(side)) return aiThinking ? 'Thinking' : 'Engine';
    if (game.turn === side && gameMode !== 'local') return 'Your turn';
    return game.turn === side ? 'To move' : isComputerSide(side) ? 'Engine' : 'Waiting';
  };
  fields.whiteCount.textContent = whitePawns;
  fields.blackCount.textContent = blackPawns;
  fields.whiteCard.classList.toggle('active', game.winner === 0 && game.turn === WHITE);
  fields.blackCard.classList.toggle('active', game.winner === 0 && game.turn === BLACK);
  fields.whiteTurnLabel.textContent = turnLabel(WHITE);
  fields.blackTurnLabel.textContent = turnLabel(BLACK);
}

function renderMoves() {
  fields.moveList.replaceChildren();
  if (!moveHistory.length) {
    const empty = document.createElement('li');
    empty.className = 'empty-history';
    empty.textContent = 'The opening move is yours.';
    fields.moveList.append(empty);
  } else {
    for (let index = 0; index < moveHistory.length; index += 2) {
      const row = document.createElement('li');
      const number = document.createElement('span');
      const whiteMove = document.createElement('span');
      const blackMove = document.createElement('span');
      number.className = 'move-number';
      whiteMove.className = 'move-white';
      blackMove.className = 'move-black';
      number.textContent = `${String(Math.floor(index / 2) + 1).padStart(2, '0')}.`;

      const first = moveHistory[index];
      whiteMove.textContent = `${squareName(first.from)}${first.captured ? '×' : '-'}${squareName(first.to)}`;
      if (historyCursor - 1 === index) whiteMove.classList.add('current-move');
      const second = moveHistory[index + 1];
      blackMove.textContent = second
        ? `${squareName(second.from)}${second.captured ? '×' : '-'}${squareName(second.to)}`
        : '…';
      if (second && historyCursor - 1 === index + 1) blackMove.classList.add('current-move');

      row.append(number, whiteMove, blackMove);
      fields.moveList.append(row);
    }
    if (reviewMode) {
      const currentMove = fields.moveList.querySelector('.current-move');
      if (currentMove) currentMove.scrollIntoView({ block: 'nearest' });
      else fields.moveList.scrollTop = 0;
    } else {
      fields.moveList.scrollTop = fields.moveList.scrollHeight;
    }
  }

  const count = moveHistory.length;
  fields.moveCount.textContent = historyCursor;
  fields.moveTotal.textContent = reviewMode
    ? `${historyCursor} / ${count} moves`
    : `${count} ${count === 1 ? 'move' : 'moves'}`;
  fields.reviewPosition.textContent = `${historyCursor} / ${count}`;
  fields.reviewFirst.disabled = historyCursor === 0;
  fields.reviewPrevious.disabled = historyCursor === 0;
  fields.reviewNext.disabled = historyCursor === count;
  fields.reviewLast.disabled = historyCursor === count;
  fields.continueFromReview.hidden = !reviewMode;
  fields.continueFromReview.textContent = historyCursor < count
    ? 'Continue from this position'
    : 'Return to game';
}

function gameResultTag(state = game) {
  if (state.winner === WHITE) return '1-0';
  if (state.winner === BLACK) return '0-1';
  if (state.winner === 2) return '1/2-1/2';
  return '*';
}

function generatePgn() {
  const tokens = [];
  for (let index = 0; index < moveHistory.length; index++) {
    if (index % 2 === 0) tokens.push(`${Math.floor(index / 2) + 1}.`);
    const move = moveHistory[index];
    tokens.push(`${squareName(move.from)}${squareName(move.to)}`);
  }
  tokens.push(gameResultTag());
  return [
    '[Event "BCHESS game"]',
    '[Variant "BCHESS"]',
    `[Result "${gameResultTag()}"]`,
    '',
    tokens.join(' ')
  ].join('\n');
}

function pgnMoveTokens(text) {
  const movetext = text
    .replace(/^\s*\[[^\]\n]*\]\s*$/gm, ' ')
    .replace(/\{[^}]*\}/g, ' ')
    .replace(/;[^\n]*/g, ' ')
    .replace(/\([^)]*\)/g, ' ')
    .replace(/\$\d+/g, ' ');
  const tokens = [];
  for (const raw of movetext.split(/\s+/)) {
    let token = raw.replace(/^\d+\.+/, '').replace(/[!?+#]+$/g, '');
    if (!token || /^(?:1-0|0-1|1\/2-1\/2|\*)$/.test(token) ||
        /^(?:e\.?p\.?)$/i.test(token)) continue;
    tokens.push(token);
  }
  return tokens;
}

function resolvePgnMove(state, token) {
  const coordinate = token.toLowerCase().match(/^([a-h][1-8])[-x]?([a-h][1-8])$/);
  const legal = legalMovesForSide(state, state.turn);
  if (coordinate) {
    const from = coordinateToSquare(coordinate[1]);
    const to = coordinateToSquare(coordinate[2]);
    return legal.some((move) => move.from === from && move.to === to) ? { from, to } : null;
  }

  const pawnNotation = token.toLowerCase().match(/^([a-h])?(x)?([a-h][1-8])$/);
  if (!pawnNotation) return null;
  const to = coordinateToSquare(pawnNotation[3]);
  const sourceFile = pawnNotation[1] ? files.indexOf(pawnNotation[1]) : -1;
  const isCapture = Boolean(pawnNotation[2]);
  const matches = legal.filter((move) =>
    move.to === to &&
    (sourceFile < 0 || move.from % 8 === sourceFile) &&
    (state.board[to] === -state.turn) === isCapture
  );
  return matches.length === 1 ? matches[0] : null;
}

function importPgn() {
  const tokens = pgnMoveTokens(fields.pgnInput.value);
  const hasHeader = /^\s*\[[^\]\n]*\]\s*$/m.test(fields.pgnInput.value);
  if (!tokens.length && !hasHeader) {
    fields.pgnMessage.textContent = 'No BCHESS moves found in that PGN.';
    return;
  }

  const importedGame = createGame();
  const importedMoves = [];
  for (let index = 0; index < tokens.length; index++) {
    const move = resolvePgnMove(importedGame, tokens[index]);
    if (!move) {
      fields.pgnMessage.textContent = `Could not read move ${index + 1}: "${tokens[index]}". The current game was left unchanged.`;
      return;
    }
    const applied = applyMoveToState(importedGame, move.from, move.to);
    if (!applied) {
      fields.pgnMessage.textContent = `Illegal move ${index + 1}: "${tokens[index]}". The current game was left unchanged.`;
      return;
    }
    importedMoves.push(applied);
  }

  stopEngineWorker();
  game = importedGame;
  moveHistory = importedMoves;
  historyCursor = moveHistory.length;
  reviewMode = true;
  undoStack = [];
  selectedSquare = null;
  selectedTargets.clear();
  flipped = false;
  engineError = '';
  render();
  fields.pgnMessage.textContent = `Imported ${importedMoves.length} ${importedMoves.length === 1 ? 'move' : 'moves'}.`;
}

function reviewAtPly(ply) {
  if (!moveHistory.length) return;
  if (!reviewMode) {
    stopEngineWorker();
    reviewMode = true;
  }

  const target = Math.max(0, Math.min(moveHistory.length, ply));
  const position = createGame();
  for (let index = 0; index < target; index++) {
    const move = moveHistory[index];
    if (!applyMoveToState(position, move.from, move.to)) {
      fields.message.textContent = `Could not replay move ${index + 1}.`;
      return;
    }
  }

  game = position;
  historyCursor = target;
  selectedSquare = null;
  selectedTargets.clear();
  render();
}

function continueFromReview() {
  if (!reviewMode) return;
  moveHistory = moveHistory.slice(0, historyCursor);
  undoStack = [];
  reviewMode = false;
  selectedSquare = null;
  selectedTargets.clear();
  engineError = '';
  render();
  startEngineWorker();
}

function copyWithLegacyClipboard(text) {
  const input = document.createElement('textarea');
  input.value = text;
  input.setAttribute('readonly', '');
  input.style.position = 'fixed';
  input.style.opacity = '0';
  document.body.append(input);
  input.select();
  const copied = document.execCommand('copy');
  input.remove();
  return copied;
}

async function copyPgn() {
  const text = generatePgn();
  try {
    if (navigator.clipboard && navigator.clipboard.writeText) {
      await navigator.clipboard.writeText(text);
    } else if (!copyWithLegacyClipboard(text)) {
      throw new Error('Clipboard access is unavailable');
    }
    fields.pgnMessage.textContent = 'PGN copied to clipboard.';
  } catch (error) {
    fields.pgnMessage.textContent = `Could not copy PGN: ${error.message || 'clipboard access denied'}.`;
  }
}

function renderBoard() {
  boardElement.replaceChildren();
  for (let displayRank = 0; displayRank < 8; displayRank++) {
    for (let displayFile = 0; displayFile < 8; displayFile++) {
      const rank = flipped ? displayRank : 7 - displayRank;
      const file = flipped ? 7 - displayFile : displayFile;
      const square = rank * 8 + file;
      const button = document.createElement('button');
      const piece = game.board[square];
      const name = squareName(square);

      button.type = 'button';
      button.className = `square ${(rank + file) % 2 ? 'dark' : 'light'}`;
      button.setAttribute('role', 'gridcell');
      button.setAttribute('data-square', name);
      button.setAttribute('aria-label', `${name}${piece ? piece === WHITE ? ' White pawn' : ' Black pawn' : ''}`);
      if (square === selectedSquare) button.classList.add('selected');
      if (game.lastMove && (game.lastMove.from === square || game.lastMove.to === square))
        button.classList.add('last-move');

      if (selectedTargets.has(square)) {
        const hint = document.createElement('span');
        hint.className = piece ? 'capture-hint' : 'move-dot';
        button.append(hint);
      }

      if (piece) {
        const pawn = document.createElement('span');
        pawn.className = `pawn ${piece === WHITE ? 'white' : 'black'}`;
        pawn.textContent = '♟';
        button.append(pawn);
      }
      if (displayFile === 0) {
        const rankLabel = document.createElement('span');
        rankLabel.className = 'coord rank';
        rankLabel.textContent = String(rank + 1);
        button.append(rankLabel);
      }
      if (displayRank === 7) {
        const fileLabel = document.createElement('span');
        fileLabel.className = 'coord file';
        fileLabel.textContent = files[file];
        button.append(fileLabel);
      }

      button.addEventListener('click', () => selectSquare(square));
      boardElement.append(button);
    }
  }
}

function updateModeControls() {
  gameMode = fields.mode.value;
  humanSide = Number(fields.humanColor.value);
  fields.humanColorControl.hidden = gameMode !== 'player-ai';
  fields.thinkTimeControl.hidden = gameMode === 'local';

  const descriptions = {
    local: 'Take turns on one device. Click a pawn, then choose a highlighted square.',
    'player-ai': 'Play the BCHESS engine as White or Black. The engine moves automatically on its turn.',
    'ai-ai': 'Watch the BCHESS engine play both sides with the same strength and search settings.'
  };
  fields.modeDescription.textContent = descriptions[gameMode];
  document.querySelector('.local-badge').lastChild.textContent =
    gameMode === 'local' ? ' LOCAL' : gameMode === 'ai-ai' ? ' AI MATCH' : ' ENGINE';
  document.querySelector('.header-tag').lastChild.textContent =
    gameMode === 'local' ? ' LOCAL PLAY' : gameMode === 'ai-ai' ? ' AI MATCH' : ' VS ENGINE';
}

function render() {
  renderBoard();
  renderPlayers();
  renderMoves();

  const gameOver = game.winner !== 0;
  fields.turnIndicator.classList.toggle('game-over', gameOver);
  fields.turnText.textContent = gameOver
    ? game.winner === 2 ? 'Game drawn' : `${game.winner === WHITE ? 'White' : 'Black'} wins`
    : aiThinking ? `${game.turn === WHITE ? 'White' : 'Black'} engine thinking`
      : `${game.turn === WHITE ? 'White' : 'Black'} to move`;
  fields.gameStatus.textContent = reviewMode
    ? 'Reviewing'
    : gameOver ? game.winner === 2 ? 'Draw' : 'Finished' : 'In progress';
  fields.message.textContent = engineError || (reviewMode
    ? `Reviewing move ${historyCursor} of ${moveHistory.length}. Use Previous and Next to browse.`
    : game.result || (aiThinking
      ? 'Engine is thinking…'
      : selectedSquare === null
        ? 'Select a pawn to see its legal moves.'
        : `${game.turn === WHITE ? 'White' : 'Black'} pawn selected — choose a highlighted square.`));
  fields.undo.disabled = undoStack.length === 0 || aiThinking || reviewMode;
  fields.engineStatus.textContent = reviewMode && gameMode !== 'local'
    ? 'Game review — engine paused.'
    : gameMode === 'local'
      ? engineError ? `AI unavailable: ${engineError}. Local play is active.` : 'Local game — no engine required.'
      : engineError || (engineReady
        ? gameMode === 'ai-ai' ? 'BCHESS engine ready for both sides.' : 'BCHESS engine ready.'
        : 'Starting BCHESS engine…');
}

function newGame() {
  stopEngineWorker();
  game = createGame();
  moveHistory = [];
  undoStack = [];
  historyCursor = 0;
  reviewMode = false;
  selectedSquare = null;
  selectedTargets.clear();
  flipped = false;
  engineError = '';
  render();
  startEngineWorker();
}

document.querySelector('#new-game').addEventListener('click', newGame);
document.querySelector('#new-game-panel').addEventListener('click', newGame);
fields.undo.addEventListener('click', undoMove);
fields.mode.addEventListener('change', () => {
  updateModeControls();
  fields.pgnMessage.textContent = '';
  newGame();
});
fields.humanColor.addEventListener('change', () => {
  updateModeControls();
  newGame();
});
document.querySelector('#copy-pgn').addEventListener('click', copyPgn);
document.querySelector('#import-pgn').addEventListener('click', importPgn);
fields.reviewFirst.addEventListener('click', () => reviewAtPly(0));
fields.reviewPrevious.addEventListener('click', () => reviewAtPly(historyCursor - 1));
fields.reviewNext.addEventListener('click', () => reviewAtPly(historyCursor + 1));
fields.reviewLast.addEventListener('click', () => reviewAtPly(moveHistory.length));
fields.continueFromReview.addEventListener('click', continueFromReview);
document.querySelector('#flip-board').addEventListener('click', () => {
  flipped = !flipped;
  selectedSquare = null;
  selectedTargets.clear();
  render();
});

document.querySelector('.rules-card summary').addEventListener('click', (event) => {
  const details = event.currentTarget.parentElement;
  const marker = event.currentTarget.querySelector('.summary-mark');
  requestAnimationFrame(() => {
    marker.textContent = details.open ? '−' : '+';
  });
});

updateModeControls();
render();

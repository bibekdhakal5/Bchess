from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path


web_root = Path(__file__).resolve().parent
handler = partial(SimpleHTTPRequestHandler, directory=web_root)
ThreadingHTTPServer(("0.0.0.0", 8000), handler).serve_forever()

"""Render the shared, script-free navigation before rebuilding the map."""
from html import escape
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
PAGES = {
    "index.html": "rank",
    "scripts/map-template.html": "map",
    "combinations.html": "routes",
    "documents.html": "docs",
    "experiment.html": "experiment",
}
LINKS = (
    ("rank", "单题榜", "index.html#rank"),
    ("map", "研究地图", "map.html"),
    ("routes", "组合排行榜", "combinations.html"),
    ("docs", "文档索引", "documents.html"),
    ("experiment", "五站演算", "experiment.html"),
    ("vision", "研究愿景", "index.html#vision"),
)


def navigation(page):
    parts = ['<header class="site-header" id="top">',
             '  <nav class="site-nav" aria-label="主要导航">',
             '    <a class="site-brand" href="index.html"><i aria-hidden="true">∑</i>整数轨道研究</a>',
             '    <div class="site-links">']
    for key, label, url in LINKS:
        current = ' aria-current="page"' if page == key else ''
        if page == 'rank':
            url = url.removeprefix('index.html')
        parts.append(f'      <a data-page="{key}" href="{escape(url)}"{current}>{label}</a>')
    parts.extend(['    </div>',
                  '    <a class="site-repo" href="https://github.com/op15066212/josephus-collatz-bridge">GitHub ↗</a>',
                  '  </nav>', '</header>'])
    return '\n'.join(parts)


if __name__ == '__main__':
    for name, key in PAGES.items():
        path = ROOT / name
        original = path.read_text(encoding='utf8')
        updated, count = re.subn(r'<header class="site-header".*?</header>',
                                 navigation(key), original, flags=re.S)
        if count != 1:
            raise SystemExit(f"{name}: expected exactly one site header")
        if updated != original:
            if sys.argv[1:] != ['--write']:
                raise SystemExit(f"{name}: run python scripts/build-site-nav.py --write")
            path.write_text(updated, encoding='utf8', newline='\n')

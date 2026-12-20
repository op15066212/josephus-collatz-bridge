// A document is not a topic. Resolve its permanent ID before filtering topics.
(() => {
  const docs = window.publicDocs;
  if (!docs) return;
  const entries = Object.entries(docs);
  const query = document.querySelector('#query');
  const result = document.querySelector('#document-result');
  const view = document.querySelector('#reading');
  const home = document.querySelector('main');
  const footer = document.querySelector('footer');
  const title = document.title;
  const normalize = s => s.normalize('NFKC').trim().toLowerCase();
  const destination = (id,doc) => doc.file.endsWith('.md') ? '#'+id : doc.href;
  let hit, loading;
  function match() {
    const word = normalize(query.value).replace(/^文档\s*(?=d\d{5}$)/,'');
    const exact = entries.filter(([id,doc]) => [id,doc.title,doc.file].some(s => normalize(s) === word));
    const byName = exact.length ? exact : entries.filter(([,doc]) => normalize(doc.file.split('/').pop()) === word);
    hit = byName.length === 1 && byName[0];
    result.hidden = !hit;
    if (!hit) return;
    const [id,doc] = hit;
    const link = result.querySelector('a');
    link.href = destination(id,doc);
    link.textContent = id+' · '+doc.title+' →';
    result.querySelector('span').textContent = doc.file.endsWith('.md') ? '阅读原文' : '打开文档';
  }
  query.addEventListener('input',match);
  query.addEventListener('keydown',event => {
    if (event.key === 'Enter' && !event.isComposing && hit) {
      event.preventDefault();
      result.querySelector('a').click();
    }
  });
  document.querySelector('#reset').addEventListener('click',() => { hit = null; result.hidden = true; });
  window.addEventListener('pageshow',match);
  // Keep the original, sometimes revision-pinned, source links as fallbacks.
  for (const source of document.querySelectorAll('.refs a[href]')) {
    const id = /^D\d{5}\b/.exec(source.textContent)?.[0];
    const doc = docs[id];
    if (!doc?.file.endsWith('.md') || !decodeURI(source.pathname).endsWith('/'+doc.file)) continue;
    const link = document.createElement('a');
    link.href = '#'+id;
    link.textContent = source.textContent.replace(/\s*↗$/,'');
    link.title = doc.title;
    source.before(link);
    source.textContent = '源码 ↗';
    source.setAttribute('aria-label',id+' 的 GitHub 源文件');
  }
  function loadBodies() {
    return loading ||= new Promise((resolve,reject) => {
      const script = document.createElement('script');
      script.src = 'reading-body.js';
      script.onload = resolve;
      script.onerror = reject;
      document.head.append(script);
    });
  }
  function articleNodes(markup) {
    const parsed = new DOMParser().parseFromString(markup,'text/html');
    const allowed = new Set('a blockquote br code em h1 h2 h3 h4 h5 h6 hr li ol p pre strong table tbody td th thead tr ul s'.split(' '));
    function copy(node) {
      if (!allowed.has(node.localName)) return document.createTextNode(node.textContent);
      const el = document.createElement(node.localName);
      if (el.localName === 'a' && /^(?:https?:\/\/|#|[a-z-]+\.html(?:#|$))/i.test(node.getAttribute('href'))) {
        el.setAttribute('href',node.getAttribute('href'));
      }
      if (el.localName === 'ol') el.start = node.start;
      el.append(...Array.from(node.childNodes,copy));
      return el;
    }
    return Array.from(parsed.body.childNodes,copy);
  }
  async function route() {
    const id = location.hash.slice(1).toUpperCase();
    const doc = docs[id];
    const active = !!doc?.file.endsWith('.md');
    home.hidden = footer.hidden = active;
    view.hidden = !active;
    document.title = active ? id+' · '+doc.title : title;
    if (!active) { match(); return; }
    const body = view.querySelector('.prose');
    const source = view.querySelector('.original');
    source.href = doc.href;
    source.textContent = id+' · GitHub 原文 ↗';
    body.textContent = '正在打开正文…';
    view.focus({preventScroll:true});
    window.scrollTo(0,0);
    try {
      await loadBodies();
      if (location.hash.slice(1).toUpperCase() !== id) return;
      // Only bundled Markdown rendered with raw HTML disabled, never URL content.
      if (!window.publicBodies[id]) throw new Error(id);
      body.replaceChildren(...articleNodes(window.publicBodies[id]));
    } catch {
      loading = undefined;
      body.textContent = '正文加载失败，请点上方 GitHub 原文。';
    }
  }
  window.addEventListener('hashchange',route);
  route();
})();

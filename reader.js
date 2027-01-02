// A document is not a topic. Resolve its permanent ID before filtering topics.
(() => {
  const bodyURL = document.currentScript.dataset.body || 'reading-body.js';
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
  // Keep pinned revisions and section links intact. Static HTML and the
  // reader bar retain the original GitHub path when a bundled copy exists.
  const local = new Map(entries.filter(([,doc]) => doc.file.endsWith('.md'))
    .map(([id,doc]) => [doc.href, '#'+id]));
  function linkBundled(root) {
    for (const link of root.querySelectorAll('a[href]')) {
      const target = local.get(link.getAttribute('href'));
      if (target) link.setAttribute('href',target);
    }
  }
  linkBundled(home);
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
  function loadBodies() {
    return loading ||= new Promise((resolve,reject) => {
      const script = document.createElement('script');
      script.src = bodyURL;
      script.onload = resolve;
      script.onerror = reject;
      document.head.append(script);
    });
  }
  // The bundled correspondence diagram uses labeled edges and named groups.
  // Keep the original code available, including if a future diagram uses new syntax.
  function showRelations(body) {
    const code = body.querySelector('pre[data-flow] code');
    if (!code) return;
    const labels = new Map(), groups = [], edges = [];
    for (const raw of code.textContent.trim().split('\n')) {
      const line = raw.trim();
      if (!line || line === 'flowchart LR' || line === 'end') continue;
      const group = line.match(/^subgraph \w+\["(.+)"\]$/);
      if (group) { groups.push(group[1]); continue; }
      const simple = line.replace(/(\w+)\["([^"]+)"\]/g, (_,id,label) => {
        labels.set(id,label.replaceAll('<br/>',' '));
        return id;
      });
      if (labels.has(simple)) continue;
      const match = simple.match(/^(\w+) (<-->|-->)\|"(.+)"\| (\w+)$/);
      if (!match) return;
      edges.push(match.slice(1));
    }
    if (!edges.length || edges.some(([a,,,b]) => !labels.has(a) || !labels.has(b))) return;
    const list = document.createElement('div');
    list.className = 'relations';
    const element = (tag,text) => {
      const el = document.createElement(tag);
      el.textContent = text;
      return el;
    };
    for (const name of groups) list.append(element('strong',name));
    for (const [a,dir,condition,b] of edges) {
      const item = document.createElement('div');
      item.className = 'relation';
      const arrow = element('span',dir === '-->' ? '→' : '↔');
      arrow.className = 'arrow';
      arrow.setAttribute('aria-label',dir === '-->' ? '指向' : '双向对应');
      item.append(element('strong',labels.get(a)),arrow,element('strong',labels.get(b)),
        element('small',condition));
      list.append(item);
    }
    const pre = code.parentElement;
    const details = document.createElement('details');
    pre.before(list,details);
    details.append(element('summary','查看 Mermaid 图源'),pre);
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
      if (el.localName === 'pre' && node.querySelector('code.language-mermaid')) el.dataset.flow = '';
      if (el.localName === 'th') el.scope = 'col';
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
    const vision = ['VISION', 'MAINLINE', 'CONJECTURE', 'MAINLINE-TITLE'].includes(id);
    const current = active ? 'docs' : vision ? 'vision' : 'rank';
    for (const link of document.querySelectorAll('.site-links a')) {
      if (link.dataset.page === current) link.setAttribute('aria-current', 'page');
      else link.removeAttribute('aria-current');
    }
    document.title = active ? id+' · '+doc.title : vision ? '研究愿景 · 整数轨道研究' : title;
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
      showRelations(body);
      linkBundled(body);
      for (const table of body.querySelectorAll('table')) {
        const headings = Array.from(table.tHead?.rows[0]?.cells || [], th => th.textContent);
        const cells = Array.from(table.querySelectorAll('td'));
        const wide = headings.length >= 5;
        if (wide || (headings.length >= 2 && cells.some(cell => cell.textContent.length >= 65))) {
          table.classList.add('long-text');
          if (wide && cells.every(cell => !cell.childElementCount && cell.textContent.length <= 14)) {
            table.classList.add('short-values');
          }
          table.setAttribute('role','table');
          for (const row of table.rows) {
            row.setAttribute('role','row');
            for (const cell of row.cells) {
              cell.setAttribute('role',cell.tagName === 'TH' ? 'columnheader' : 'cell');
              if (cell.tagName === 'TD') {
                const label = document.createElement('span');
                label.className = 'column-label';
                label.setAttribute('aria-hidden','true');
                label.textContent = headings[cell.cellIndex];
                cell.prepend(label);
              }
            }
          }
        }
        if (table.scrollWidth > table.clientWidth) table.tabIndex = 0;
      }
    } catch {
      loading = undefined;
      body.textContent = '正文加载失败，请点上方 GitHub 原文。';
    }
  }
  window.addEventListener('hashchange',route);
  route();
})();

'use strict';
const byId = id => document.getElementById(id);
const items = [...document.querySelectorAll('article[data-tier]')];
const levels = [...document.querySelectorAll('[data-level]')];
const query = byId('query');
const kind = byId('kind');
const direction = byId('direction');
const recent = byId('recent');
const empty = byId('empty');
function normalize(value) {
  return value.normalize('NFKC').toLowerCase().replace(/[\s·、,，。:：—–_\-？?「」《》]/gu, '');
}
const reports = {
  'topic-28': '全起点记录的多项式上界 固定终点同字汇合 无界反例的全时长限制 同步来路与周期锁定',
  'topic-41': '无界轨道的稀疏换位定理 原起点与全部补法的精确门槛',
  'topic-45': '永久最大倍率判据 无界轨道的最大倍率判据 最大倍率来路与无界轨道',
  'topic-46': '重叠禁块联合计费 低点切分法 获胜分布误差',
};
const contents = items.map(item => {
  const files = [...item.querySelectorAll('.refs a[href]')].map(link =>
    link.pathname.split('/').pop()).join(' ');
  return normalize([item.dataset.direction, item.textContent, files, reports[item.id]].join(' '));
});
function lookup(value) {
  const raw = value.normalize('NFKC').trim().toLowerCase();
  const rank = /^第\s*0*(\d+)\s*名$/.exec(raw);
  if (rank) return (_, i) => i + 1 === Number(rank[1]);
  const code = /^(?:主题(?:编号)?\s*[:：]?\s*#?|#(?:topic-)?|topic-)\s*0*(\d+)(?!\d)/.exec(raw);
  const words = raw.slice(code?.[0].length || 0).split(/[\s|·]+/).map(normalize).filter(Boolean);
  return (item, i) => (!code || item.id === 'topic-' + code[1]) &&
    words.every(word => contents[i].includes(word));
}
let level = '0';
let onlyNew = false;

function filter() {
  const matches = lookup(query.value);
  let count = 0;
  items.forEach((item, i) => {
    item.hidden = (level !== '0' && item.dataset.tier !== level) ||
      (kind.value !== '' && item.dataset.kind !== kind.value) ||
      (direction.value !== '' && item.dataset.direction !== direction.value) ||
      (onlyNew && !item.hasAttribute('data-new')) ||
      !matches(item, i);
    if (!item.hidden) count++;
  });
  for (const button of levels) button.setAttribute('aria-pressed', String(level === button.dataset.level));
  recent.setAttribute('aria-pressed', String(onlyNew));
  byId('count').textContent = count + ' / ' + items.length + ' 项';
  empty.hidden = count > 0;
  empty.textContent = level === '5' ? '第五层暂无成果。两个猜想都还没有完整证明。' : '没有匹配项。请核对主题编号或重置筛选后再搜。';
}
function reset() {
  query.value = kind.value = direction.value = '';
  level = '0';
  onlyNew = false;
  filter();
}
function reveal() {
  const key = location.hash.slice(1);
  const target = byId(key.replace(/^(?:topic-)?0*([0-9]+)$/, 'topic-$1'));
  if (!target?.matches('article[data-tier]')) return;
  if (target.hidden) reset();
  target.querySelector('details').open = true;
  target.scrollIntoView({block:'start'});
}
for (const button of levels) {
  button.addEventListener('click', () => {
    level = button.dataset.level === level ? '0' : button.dataset.level;
    filter();
  });
}
recent.addEventListener('click', () => { onlyNew = !onlyNew; filter(); });
byId('reset').addEventListener('click', reset);
kind.addEventListener('change', filter);
direction.addEventListener('change', filter);
query.addEventListener('input', filter);
window.addEventListener('hashchange', reveal);
for (const link of document.querySelectorAll('a[href^="#topic-"]')) {
  link.addEventListener('click', () => { if (link.hash === location.hash) reveal(); });
}
document.querySelector('.filters').hidden = false;
filter();
reveal();

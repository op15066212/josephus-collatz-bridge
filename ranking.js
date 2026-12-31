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
  const band = /^第?\s*(\d+)\s*组$/.exec(raw);
  if (band) return item => Number(item.dataset.band) === Number(band[1]);
  const rank = /^(?:序|第)\s*0*(\d+)\s*名?$/.exec(raw);
  if (rank) return (_, i) => i + 1 === Number(rank[1]);
  const code = /^(?:主题(?:编号)?\s*[:：]?\s*#?|#(?:topic-)?|topic-)\s*0*(\d+)(?!\d)/.exec(raw);
  const words = raw.slice(code?.[0].length || 0).split(/[\s|·]+/).map(normalize).filter(Boolean);
  return (item, i) => (!code || item.id === 'topic-' + code[1]) &&
    words.every(word => contents[i].includes(word));
}
let level = '0';
let onlyNew = false;

// 每一组的数字表示：只切换这一组、保留其余条件时，会看到几项。
function countOptions(select, allLabel) {
  const options = new Map();
  for (const option of select.options) {
    // 类型原来省略 value。写入数字之前固定它，避免筛选值跟着标签变。
    const value = option.value;
    option.value = value;
    options.set(value, option);
  }
  return counts => {
    for (const [value, option] of options) {
      const label = (value || allLabel) + ' · ' + (counts.get(value) || 0);
      if (option.textContent !== label) option.textContent = label;
    }
  };
}
const showDirections = countOptions(direction, '全部方向');
const showKinds = countOptions(kind, '全部类型');
function increment(counts, value) {
  counts.set(value, (counts.get(value) || 0) + 1);
  counts.set('', (counts.get('') || 0) + 1);
}
function tally(matches, selectedLevel, onlyRecent) {
  const tiers = new Map(), directions = new Map(), kinds = new Map();
  let count = 0, updates = 0;
  items.forEach((item, i) => {
    if (!matches(item, i)) { item.hidden = true; return; }
    const {tier, direction: area, kind: type} = item.dataset;
    const inTier = !selectedLevel || tier === selectedLevel;
    const inArea = !direction.value || area === direction.value;
    const inKind = !kind.value || type === kind.value;
    const fresh = item.hasAttribute('data-new');
    const inDate = !onlyRecent || fresh;
    if (inArea && inKind && inDate) increment(tiers, tier);
    if (inTier && inKind && inDate) increment(directions, area);
    if (inTier && inArea && inDate) increment(kinds, type);
    if (inTier && inArea && inKind && fresh) updates++;
    item.hidden = !(inTier && inArea && inKind && inDate);
    if (!item.hidden) count++;
  });
  showDirections(directions);
  showKinds(kinds);
  for (const button of levels) {
    const value = button.dataset.level === '0' ? '' : button.dataset.level;
    button.querySelector('b').textContent = String(tiers.get(value) || 0);
    button.setAttribute('aria-pressed', String(value === selectedLevel));
  }
  return {count, updates};
}
function filter() {
  const {count, updates} = tally(lookup(query.value), level === '0' ? '' : level, onlyNew);
  recent.textContent = '近期更新 · ' + updates;
  recent.setAttribute('aria-pressed', String(onlyNew));
  byId('count').textContent = count + ' / ' + items.length + ' 项';
  empty.hidden = count > 0 || !byId('document-result')?.hidden;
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

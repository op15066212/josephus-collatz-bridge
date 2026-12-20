'use strict';

// 标准步保留每个中间值；指标账本只在一轮结束时登记。
function trace(start, limit = 512) {
  const path = [start];
  const seen = new Map([[start, 0]]);
  let cycle = -1;
  while (path.length <= limit) {
    const x = path.at(-1);
    const y = x % 2n ? 3n*x + 1n : x/2n;
    path.push(y);
    if (seen.has(y)) {
      cycle = seen.get(y);
      break;
    }
    seen.set(y, path.length - 1);
  }
  return {path, cycle, drop: path.findIndex(x => x < start), one: path.indexOf(1n)};
}

function ledger(path) {
  const cuts = [1n];
  function index(x) {
    while (cuts.at(-1) <= 2n*x) cuts.push((3n*cuts.at(-1) + 1n)/2n);
    return cuts.findIndex(d => d > 2n*x);
  }
  let odd = 0, halves = 0, resets = 0, step = 0;
  const rows = [];
  const initial = index(path[0]);
  let previous = initial;
  while (step + 1 < path.length) {
    const paired = path[step] % 2n === 1n;
    if (paired && step + 2 >= path.length) break;
    step += paired ? 2 : 1;
    const y = path[step];
    const next = index(y);
    const delta = next - previous;
    if (paired) odd++;
    else {
      halves++;
      if (delta === -1) resets++;
    }
    const kind = paired ? '奇轮' : delta === -1 ? '折半 · 重置' : '折半';
    rows.push([rows.length + 1, step, kind, y, previous + ' → ' + next]);
    previous = next;
  }
  return {rows, initial, end: previous, step, odd, halves, resets};
}

function firstBlock(seed) {
  let x = seed;
  while (x % 2n === 0n) x /= 2n;
  let y = 3n*x + 1n, r = 0;
  while (y % 2n === 0n) { y /= 2n; r++; }
  return {x, y, r};
}

function draw(canvas, path) {
  const ctx = canvas.getContext('2d');
  const values = path.map(x => Math.log2(Number(x)));
  const high = Math.max(1, ...values);
  const y = value => 335 - 310 * value / high;
  ctx.clearRect(0, 0, canvas.width, canvas.height);
  ctx.strokeStyle = '#984121';
  ctx.lineWidth = 3;
  ctx.setLineDash([11, 9]);
  ctx.beginPath();
  ctx.moveTo(10, y(values[0]));
  ctx.lineTo(1790, y(values[0]));
  ctx.stroke();
  ctx.setLineDash([]);
  ctx.strokeStyle = '#076351';
  ctx.lineWidth = 5;
  ctx.beginPath();
  values.forEach((value, i) => ctx.lineTo(10 + i * 1780 / (values.length - 1), y(value)));
  ctx.stroke();
  const peak = path.reduce((a, b) => a > b ? a : b);
  canvas.setAttribute('aria-label', '起点 ' + path[0] + '，峰值 ' + peak + '，末值 ' + path.at(-1));
}

function show(seed) {
  const {path, cycle, drop, one} = trace(seed);
  const {rows, initial, end, step, odd, halves, resets} = ledger(path);
  const {x, y, r} = firstBlock(seed);
  const put = (id, value) => { document.getElementById(id).textContent = value; };
  const length = path.length - 1;
  put('status', '起点 ' + seed + ' · 观察 ' + length + ' 个标准步 · ' +
    (one < 0 ? '窗口内未到 1' : '第 ' + one + ' 步到 1'));
  put('compare', 'J(' + seed + ') = ' + (3n*seed + 1n)/2n + '；考拉兹：' +
    path.slice(0, seed % 2n ? 3 : 2).join(' → ') + (seed % 2n ? '，两步重合。' : '，结果相差三倍。'));
  put('factor', (x === seed ? '' : '先折半到 ' + x + '。') + '3 × ' + x + ' + 1 = 2^' + r + ' × ' + y +
    '，共折半 ' + r + ' 次。');
  put('balance', '前 ' + step + ' 个标准步：' + odd + ' 奇轮，' + halves + ' 次单独折半，' + resets +
    ' 次重置。指标核对：' + end + ' + 2 × ' + halves + ' = ' + initial + ' + ' + odd + ' + ' + resets +
    (step === length ? '。' : '。末步未成一轮，不计入。'));
  put('repeat', cycle < 0 ? '已到演算上限，未见重复值。' :
    '第 ' + length + ' 步和第 ' + cycle + ' 步同为 ' + path[cycle] + '，周期 ' + (length-cycle) + ' 个标准步。');
  put('first', seed === 1n ? '起点已是 1，不适用首降命题。' : drop < 0 ? '观察期内没有严格下降。' :
    '第 ' + drop + ' 个标准步首次降到 ' + path[drop] + '，低于 ' + seed + '。');
  const body = document.getElementById('rows');
  body.replaceChildren();
  for (const cells of rows) {
    const tr = body.insertRow();
    for (const value of cells) tr.insertCell().textContent = String(value);
  }
  draw(document.getElementById('plot'), path);
}

if (typeof document !== 'undefined') {
  const input = document.getElementById('seed');
  const form = document.getElementById('experiment');
  form.addEventListener('submit', event => {
    event.preventDefault();
    show(BigInt(input.value));
  });
  for (const button of document.querySelectorAll('.examples button')) {
    button.addEventListener('click', () => {
      input.value = button.textContent;
      form.requestSubmit();
    });
  }
  show(BigInt(input.value));
}

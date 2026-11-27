const $ = id => document.getElementById(id);
const video = $("camera");
const screen = $("screen");
const ctx = screen.getContext("2d");

const W = 1200, H = 720, LEFT = 600, CW = 600;
const MIRROR = true;
const TOTAL = 6, SWAP_AFTER = 3;
const DOUBLE = new Set([3, 6]);
const HIGH_FIVE_SECONDS = 1.0, HIGH_FIVE_DISTANCE = 30;
const MIN_SEPARATION = 55, SCAN_INTERVAL = 0.20;
const STABLE_SECONDS = 1.0, ANSWER_SECONDS = 0.7;
const CORRECT_SECONDS = 2.5, COVERED_RATIO = 0.50;

const BG = "#e0f7de", CARD = "#f7fff1", INK = "#395443";
const SUB = "#5a7661", GREEN = "#22854a", GOLD = "#ffc400";
const COLORS = {
  red: ["赤", "あか", "#e1393d"],
  blue: ["青", "あお", "#2d6fdc"],
  green: ["緑", "みどり", "#2b9b4b"],
  yellow: ["黄", "きいろ", "#bc8d0a"],
};
const KEYS = Object.keys(COLORS);
const PHOTO_BOXES = [[2, 102, 598, 581], [602, 102, 1198, 581]];

const panel = document.createElement("canvas");
panel.width = CW;
panel.height = H;
const pc = panel.getContext("2d", { willReadFrequently: true });

const view = document.createElement("canvas");
const vc = view.getContext("2d");

let cv, landmarker, stream, audio, soundBuffer, playing;
let state = "START", number = 0, targets = [], previousSingle = null;
let correctSince = 0, lastVideoTime = -1, hint = "";
let shots = [], zoom = null, bits = [];

const clamp = (v, a, b) => Math.max(a, Math.min(b, v));
const dist = (a, b) => Math.hypot(a[0] - b[0], a[1] - b[1]);
const pick = a => a[Math.floor(Math.random() * a.length)];
const time = () => performance.now() / 1000;

class Timer {
  constructor(seconds) {
    this.seconds = seconds;
    this.reset();
  }
  reset() {
    this.start = null;
    this.progress = 0;
  }
  update(valid, now) {
    if (!valid) {
      this.reset();
      return false;
    }
    this.start ??= now;
    this.progress = clamp((now - this.start) / this.seconds, 0, 1);
    return this.progress >= 1;
  }
}

const poseTimer = new Timer(HIGH_FIVE_SECONDS);
const answerTimer = new Timer(ANSWER_SECONDS);

// ── カメラの切り抜き ──────────────────────────

function capture() {
  const sw = video.videoWidth, sh = video.videoHeight;
  if (!sw || !sh || video.readyState < 2) return false;

  let w = sw, h = sh;
  if (sw * H >= sh * CW) w = Math.max(1, Math.round(sh * CW / H));
  else h = Math.max(1, Math.round(sw * H / CW));

  if (view.width !== w) view.width = w;
  if (view.height !== h) view.height = h;

  vc.setTransform(MIRROR ? -1 : 1, 0, 0, 1, MIRROR ? w : 0, 0);
  vc.drawImage(video, Math.floor((sw - w) / 2), Math.floor((sh - h) / 2),
    w, h, 0, 0, w, h);
  pc.drawImage(view, 0, 0, CW, H);
  return true;
}

// ── 姿勢・手の判定 ────────────────────────────

function detect() {
  const players = [];
  for (const pose of landmarker.detect(view).landmarks) {
    const point = (i, threshold) => {
      const p = pose[i];
      if (!p || !(p.x >= 0 && p.x < 1 && p.y >= 0 && p.y < 1)) return null;
      if ([p.visibility, p.presence].some(v => v != null && v < threshold)) {
        return null;
      }
      return [p.x * CW, p.y * H];
    };

    const a = point(11, .30), b = point(12, .30);
    if (!a || !b) continue;

    const hands = [];
    for (const [w, e, ids] of [[15, 13, [17, 19, 21]], [16, 14, [18, 20, 22]]]) {
      const wrist = point(w, .25);
      const fingers = ids.map(i => point(i, .25)).filter(Boolean);
      if (wrist) hands.push([...fingers, wrist]);
      else if (fingers.length >= 2 && point(e, .25)) hands.push(fingers);
    }
    players.push({
      center: [(a[0] + b[0]) / 2, (a[1] + b[1]) / 2],
      hands,
    });
  }
  return players.sort((a, b) => a.center[0] - b.center[0]);
}

function distinct(players) {
  return players.length === 2 &&
    dist(players[0].center, players[1].center) >= MIN_SEPARATION;
}

function highFive(players) {
  if (!distinct(players)) return false;
  const [left, right] = players;
  const [lx, ly] = left.center, [rx, ry] = right.center;
  const gap = rx - lx, rise = Math.max(18, gap * .08);
  const raised = (p, sy) => p.hands.flat().filter(([x, y]) =>
    x >= lx + gap * .15 && x <= rx - gap * .15 && y <= sy - rise);
  const a = raised(left, ly), b = raised(right, ry);
  return a.some(p => b.some(q => dist(p, q) <= HIGH_FIVE_DISTANCE));
}

function handDistance(hand, [x1, y1, x2, y2]) {
  const distance = (x, y) => Math.hypot(
    Math.max(x1 - x, 0, x - x2), Math.max(y1 - y, 0, y - y2));
  let best = Math.min(...hand.map(([x, y]) => distance(x, y)));
  const [wx, wy] = hand[hand.length - 1];
  for (const [x, y] of hand.slice(0, -1)) {
    for (const t of [.25, .5, .75]) {
      best = Math.min(best, distance(x + t * (wx - x), y + t * (wy - y)));
    }
  }
  return best;
}

function candidates(players, cid, boxes) {
  const [x, y, r, s] = boxes[cid];
  const margin = clamp(.3 * Math.min(r - x, s - y), 18, 32);
  const ids = [];
  players.forEach((p, i) => {
    if (p.hands.some(hand => {
      const d = handDistance(hand, boxes[cid]);
      return d <= margin && !KEYS.some(k =>
        k !== cid && handDistance(hand, boxes[k]) <= d);
    })) ids.push(i);
  });
  return ids;
}

// ── マーカー検出・自動登録 ─────────────────────

function percentile(hist, count, q) {
  const rank = (count - 1) * q;
  const low = Math.floor(rank), high = Math.ceil(rank);
  let sum = 0, a = null;
  for (let i = 0; i < hist.length; i++) {
    sum += hist[i];
    if (a === null && sum > low) a = i;
    if (sum > high) return a + (i - a) * (rank - low);
  }
  return 0;
}

function quantiles(data, q1, q2) {
  const hist = new Uint32Array(256);
  for (const n of data) hist[n]++;
  return [percentile(hist, data.length, q1), percentile(hist, data.length, q2)];
}

function grayFrame(rgba) {
  const src = cv.matFromImageData(rgba);
  const gray = new cv.Mat();
  try {
    cv.cvtColor(src, gray, cv.COLOR_RGBA2GRAY);
    return gray;
  } catch (err) {
    gray.delete();
    throw err;
  } finally {
    src.delete();
  }
}

function overlap([x, y, r, s], [p, q, u, v]) {
  const area = Math.max(0, Math.min(r, u) - Math.max(x, p)) *
    Math.max(0, Math.min(s, v) - Math.max(y, q));
  return area / Math.max(1, Math.min((r - x) * (s - y), (u - p) * (v - q)));
}

function findMarkers(rgba, gray) {
  const src = cv.matFromImageData(rgba);
  const rgb = new cv.Mat(), hsv = new cv.Mat();
  const dark = new cv.Mat(H, CW, cv.CV_8UC1);
  const kernel = cv.Mat.ones(3, 3, cv.CV_8U);
  const closed = new cv.Mat();
  const options = Object.fromEntries(KEYS.map(k => [k, []]));

  try {
    cv.cvtColor(src, rgb, cv.COLOR_RGBA2RGB);
    cv.cvtColor(rgb, hsv, cv.COLOR_RGB2HSV);

    const g = gray.data, hsvData = hsv.data, pixels = CW * H;
    const masks = KEYS.map(() => new Uint8Array(pixels));
    for (let i = 0; i < pixels; i++) {
      const h = hsvData[i * 3], s = hsvData[i * 3 + 1], v = hsvData[i * 3 + 2];
      if (s < 45 || v < 42) continue;
      masks[0][i] = h <= 14 || h >= 160;
      masks[1][i] = h >= 87 && h <= 145;
      masks[2][i] = h >= 36 && h <= 94;
      masks[3][i] = h >= 15 && h <= 42;
    }

    function share(x1, y1, x2, y2, yes) {
      let n = 0;
      for (let y = y1; y < y2; y++) {
        for (let x = x1; x < x2; x++) n += yes(y * CW + x);
      }
      return n / ((x2 - x1) * (y2 - y1));
    }

    for (const threshold of [65, 90, 115]) {
      const d = dark.data;
      for (let i = 0; i < pixels; i++) {
        d[i] = g[i] <= threshold && hsvData[i * 3 + 1] <= 135 ? 255 : 0;
      }
      cv.morphologyEx(dark, closed, cv.MORPH_CLOSE, kernel);

      const contours = new cv.MatVector(), hierarchy = new cv.Mat();
      try {
        cv.findContours(closed, contours, hierarchy, cv.RETR_LIST, cv.CHAIN_APPROX_SIMPLE);
        for (let i = 0; i < contours.size(); i++) {
          const contour = contours.get(i);
          let rect, area;
          try {
            rect = cv.boundingRect(contour);
            area = cv.contourArea(contour);
          } finally {
            contour.delete();
          }

          const { x, y, width: w, height: h } = rect;
          if (Math.min(w, h) < 15 || w / h < .65 || w / h > 1.55 ||
              w * h > .10 * pixels || area < .60 * w * h) continue;

          const r = x + w, b = y + h;
          const hist = new Uint32Array(256);
          for (let yy = y; yy < b; yy++) {
            for (let xx = x; xx < r; xx++) hist[g[yy * CW + xx]]++;
          }
          const lo = percentile(hist, w * h, .20);
          const hi = percentile(hist, w * h, .88);
          if (hi - lo < 42) continue;

          const mid = (lo + hi) / 2;
          const light = share(x, y, r, b, j =>
            g[j] >= mid + 8 && hsvData[j * 3 + 1] <= 115);
          if (light < .10 || light > .65) continue;

          const bx = Math.max(2, Math.round(w * .12));
          const by = Math.max(2, Math.round(h * .12));
          const edge = j => g[j] <= mid - 8;
          if (Math.min(
            share(x, y, r, y + by, edge), share(x, b - by, r, b, edge),
            share(x, y, x + bx, b, edge), share(r - bx, y, r, b, edge),
          ) < .55) continue;

          const dx = Math.max(3, Math.round(w * .32));
          const dy = Math.max(3, Math.round(h * .32));
          const gx = Math.max(1, Math.floor(w / 15));
          const gy = Math.max(1, Math.floor(h / 15));
          if (x < dx || y < dy || r + dx > CW || b + dy > H) continue;

          const a = Math.floor(w / 5), c = Math.floor(h / 5);
          const strips = [
            [x + a, y - dy, r - a, y - gy],
            [x + a, b + gy, r - a, b + dy],
            [x - dx, y + c, x - gx, b - c],
            [r + gx, y + c, r + dx, b - c],
          ];
          const votes = [];
          KEYS.forEach((key, k) => {
            const shares = strips.map(box => share(...box, j => masks[k][j]));
            const avg = shares.reduce((p, q) => p + q, 0) / 4;
            if (Math.min(...shares) >= .40 && avg >= .60) votes.push([avg, key]);
          });
          votes.sort((a, b) => b[0] - a[0]);
          if (!votes.length || (votes.length > 1 && votes[0][0] - votes[1][0] < .12)) {
            continue;
          }
          const [score, key] = votes[0];
          options[key].push([score, [x, y, r, b]]);
        }
      } finally {
        contours.delete();
        hierarchy.delete();
      }
    }

    const found = {};
    for (const key of KEYS) {
      const unique = [];
      for (const [, box] of options[key].sort((a, b) => b[0] - a[0])) {
        if (!unique.some(other => overlap(box, other) >= .65)) unique.push(box);
      }
      if (unique.length === 1) found[key] = unique[0];
    }
    return Object.fromEntries(Object.entries(found).filter(([key, box]) =>
      !Object.entries(found).some(([other, rect]) =>
        key !== other && overlap(box, rect) >= .65)));
  } finally {
    src.delete();
    rgb.delete();
    hsv.delete();
    dark.delete();
    kernel.delete();
    closed.delete();
  }
}

class Registry {
  constructor() {
    this.timer = new Timer(STABLE_SECONDS);
    this.clear();
  }
  clear() {
    this.boxes = {};
    this.refs = {};
    this.message = "4まいを カメラに うつしてね";
    this.interrupt();
  }
  interrupt() {
    this.anchor = null;
    this.lastScan = -Infinity;
    this.timer.reset();
  }
  patch(gray, cid) {
    const [x, y, r, b] = this.boxes[cid];
    const roi = gray.roi(new cv.Rect(x, y, r - x, b - y));
    const small = new cv.Mat(), blur = new cv.Mat();
    try {
      cv.resize(roi, small, new cv.Size(64, 64), 0, 0, cv.INTER_AREA);
      cv.GaussianBlur(small, blur, new cv.Size(3, 3), 0);
      return new Uint8Array(blur.data);
    } finally {
      roi.delete();
      small.delete();
      blur.delete();
    }
  }
  autoRegister(now) {
    if (now - this.lastScan < SCAN_INTERVAL) return false;
    this.lastScan = now;

    const rgba = pc.getImageData(0, 0, CW, H);
    const gray = grayFrame(rgba);
    try {
      this.boxes = findMarkers(rgba, gray);
      const missing = KEYS.filter(k => !this.boxes[k]);
      if (missing.length) {
        this.anchor = null;
        this.timer.reset();
        this.message = "さがしている色：" + missing.map(k => COLORS[k][0]).join("・");
        return false;
      }

      const refs = {};
      for (const k of KEYS) {
        const data = this.patch(gray, k);
        const [lo, hi] = quantiles(data, .15, .85);
        if (hi - lo < 30) {
          this.anchor = null;
          this.timer.reset();
          this.message = "手を はなして 白黒のもようを 見せてね";
          return false;
        }
        refs[k] = { data, mid: (lo + hi) / 2 };
      }

      const moved = !this.anchor || KEYS.some(k => {
        const old = this.anchor[k], box = this.boxes[k];
        const tolerance = Math.max(3, .15 * Math.min(old[2] - old[0], old[3] - old[1]));
        return box.some((n, i) => Math.abs(n - old[i]) > tolerance);
      });
      if (moved) {
        this.anchor = { ...this.boxes };
        this.timer.reset();
      }
      this.message = "4まい みつけたよ！ そのまま まってね";
      if (!this.timer.update(true, now)) return false;
      this.refs = refs;
      return true;
    } finally {
      gray.delete();
    }
  }
  hidden(gray, cid) {
    const { data, mid } = this.refs[cid];
    const current = this.patch(gray, cid);
    let black = 0, changed = 0;
    for (let i = 0; i < data.length; i++) {
      if (data[i] <= mid - 10) {
        black++;
        if (current[i] - data[i] >= 30) changed++;
      }
    }
    return black ? changed / black : 0;
  }
}

const reg = new Registry();

// ── 正解音・紙吹雪・記念写真 ───────────────────

function makeSound() {
  if (!audio || soundBuffer) return;
  const rate = 44100;
  soundBuffer = audio.createBuffer(1, rate, rate);
  const data = soundBuffer.getChannelData(0);
  for (const [start, hz] of [[0, 1046.5], [.17, 784], [.48, 1046.5], [.65, 784]]) {
    for (let i = 0; i < Math.floor(rate * .27); i++) {
      const t = i / rate;
      const envelope = Math.min(t / .01, 1) * Math.exp(-16 * t) *
        clamp((.27 - t) / .03, 0, 1);
      data[Math.floor(start * rate) + i] += Math.sin(2 * Math.PI * hz * t) * envelope;
    }
  }
  let peak = 1;
  for (const n of data) peak = Math.max(peak, Math.abs(n));
  for (let i = 0; i < data.length; i++) data[i] *= (11000 / 32768) / peak;
}

function playSound() {
  if (!soundBuffer || audio.state !== "running") return;
  if (playing) {
    try { playing.stop(); } catch {}
  }
  const node = audio.createBufferSource();
  node.buffer = soundBuffer;
  node.connect(audio.destination);
  playing = node;
  node.onended = () => {
    node.disconnect();
    if (playing === node) playing = null;
  };
  node.start();
}

function startConfetti() {
  const palette = ["#ff6487", GOLD, "#46bfe9", "#6bcd69", "#b17ce5", "#ff934a"];
  const rnd = (a, b) => a + Math.floor(Math.random() * (b - a));
  bits = Array.from({ length: 85 }, () =>
    [rnd(0, CW), rnd(0, H), rnd(100, 230), rnd(7, 15), pick(palette)]);
}

function paintConfetti(c, elapsed) {
  for (const [x0, y0, speed, s, color] of bits) {
    const x = ((x0 + 15 * Math.sin(elapsed * 2 + y0)) % CW + CW) % CW;
    const y = (y0 + speed * elapsed) % (H + 30) - 15;
    c.fillStyle = color;
    c.beginPath();
    c.moveTo(x, y);
    c.lineTo(x + s, y + 2);
    c.lineTo(x + s - 2, y + s);
    c.lineTo(x - 2, y + s - 2);
    c.closePath();
    c.fill();
  }
}

function takePhoto(n) {
  const photo = document.createElement("canvas");
  photo.width = view.width;
  photo.height = view.height;
  const c = photo.getContext("2d");
  c.drawImage(view, 0, 0);
  c.scale(photo.width / CW, photo.height / H);
  paintConfetti(c, 0);
  const stamp = new Date().toISOString().replace(/[:.]/g, "-");
  shots.push({ n, photo, filename: `question_${n}_${stamp}.png`, url: null });
}

function clearPhotos() {
  for (const shot of shots) if (shot.url) URL.revokeObjectURL(shot.url);
  shots = [];
  zoom = null;
  $("save").removeAttribute("href");
}

function openPhoto(shot) {
  if (!shot) return;
  zoom = shot;
  state = "ZOOM";
  $("save").removeAttribute("href");
  $("save").textContent = "写真を準備中…";
  const setLink = () => {
    if (state !== "ZOOM" || zoom !== shot) return;
    $("save").href = shot.url;
    $("save").download = shot.filename;
    $("save").textContent = "写真を保存";
  };
  if (shot.url) setLink();
  else shot.photo.toBlob(blob => {
    if (!shots.includes(shot)) return;
    if (!blob) {
      if (zoom === shot) $("save").textContent = "写真を準備できませんでした";
      return;
    }
    shot.url ??= URL.createObjectURL(blob);
    setLink();
  }, "image/png");
}

// ── 画面描画 ──────────────────────────────────

function label(s, x, y, size, color = INK) {
  if (!s) return;
  ctx.font = `${size}px "Hiragino Maru Gothic ProN", "Hiragino Sans", sans-serif`;
  ctx.textAlign = "center";
  ctx.textBaseline = "middle";
  ctx.fillStyle = color;
  ctx.fillText(s, x, y);
}

function box(x, y, w, h, fill = CARD, outline = INK, lw = 3, r = 20) {
  ctx.beginPath();
  ctx.roundRect(x, y, w, h, r);
  ctx.fillStyle = fill;
  ctx.fill();
  if (outline) {
    ctx.strokeStyle = outline;
    ctx.lineWidth = lw;
    ctx.stroke();
  }
}

function gauge(x, y, w, h, progress) {
  box(x, y, w, h, "#bcDabb", null, 0, h / 2);
  const n = w * clamp(progress, 0, 1);
  if (n > 0) box(x, y, n, h, GREEN, null, 0, Math.min(n, h) / 2);
}

function people(cx, bottom, scale = 1) {
  ctx.save();
  ctx.translate(cx, bottom);
  ctx.scale(scale, scale);
  ctx.lineWidth = 3;
  ctx.strokeStyle = INK;
  ctx.lineJoin = "round";
  for (const side of [-1, 1]) {
    const hx = 104 * side;
    ctx.beginPath();
    ctx.arc(hx, -147, 34, 0, Math.PI * 2);
    ctx.fillStyle = CARD;
    ctx.fill();
    ctx.stroke();
    ctx.fillStyle = INK;
    for (const x of [-11, 11]) {
      ctx.beginPath();
      ctx.arc(hx + x, -152, 2, 0, Math.PI * 2);
      ctx.fill();
    }
    ctx.beginPath();
    ctx.ellipse(hx, -140, 13, 9, 0, .17, Math.PI - .17);
    ctx.stroke();
    for (const path of [
      [[78, -115], [55, -123], [30, -160], [5, -213]],
      [[69, -91], [42, -108], [18, -148], [0, -204]],
      [[69, -91], [65, -30], [69, 0], [139, 0], [145, -89], [130, -116]],
      [[137, -108], [159, -87], [166, -59]],
    ]) {
      ctx.beginPath();
      path.forEach(([x, y], i) => i ? ctx.lineTo(x * side, y) : ctx.moveTo(x * side, y));
      ctx.stroke();
    }
  }
  ctx.restore();
}

function instruction() {
  box(12, 324, 576, 233, "#fffbd8", GOLD, 10, 28);
  const pieces = [["記号", "きごう"], ["を", ""], ["両手", "りょうて"], ["で", ""]];
  ctx.font = '69px "Hiragino Maru Gothic ProN", "Hiragino Sans", sans-serif';
  const widths = pieces.map(([word]) => ctx.measureText(word).width);
  let x = 300 - widths.reduce((a, b) => a + b, 0) / 2;
  pieces.forEach(([word, ruby], i) => {
    const middle = x + widths[i] / 2;
    label(word, middle, 413, 69);
    label(ruby, middle, 363, 21, SUB);
    x += widths[i];
  });
  label("かくしてね！", 300, 507, 69);
}

function fitPhoto(photo, [x, y, r, b]) {
  const scale = Math.min((r - x) / photo.width, (b - y) / photo.height);
  const w = photo.width * scale, h = photo.height * scale;
  ctx.drawImage(photo, x + (r - x - w) / 2, y + (b - y - h) / 2, w, h);
}

function draw(now) {
  ctx.fillStyle = BG;
  ctx.fillRect(0, 0, W, H);
  if (!["FINISH", "ZOOM"].includes(state)) ctx.drawImage(panel, LEFT, 0);

  if (state === "START") {
    label("色をタッチしよう！", 300, 88, 43);
    box(35, 145, 530, 103);
    label("かたより 上で 手をあわせて", 300, 179, 28);
    label("1びょう キープ！", 300, 220, 25, GREEN);
    people(300, 521);
    label("プレイヤー①", 177, 554, 19, SUB);
    label("プレイヤー②", 423, 554, 19, SUB);
    gauge(104, 678, 392, 14, poseTimer.progress);
  } else if (state === "CALIBRATE") {
    label("マーカーの じどうとうろく", 300, 83, 33);
    label(`${Object.keys(reg.boxes).length} / 4`, 300, 169, 48, GREEN);
    label("4色のマーカーから 手をはなしてね", 300, 280, 25);
    label(reg.message, 300, 367, 22, GREEN);
    gauge(85, 444, 430, 20, reg.timer.progress);
    label("そろったら ゲームが はじまるよ", 300, 530, 25);
    label("タップは いりません", 300, 590, 19, SUB);
    ctx.lineWidth = 4;
    for (const [k, [x, y, r, b]] of Object.entries(reg.boxes)) {
      ctx.strokeStyle = COLORS[k][2];
      ctx.strokeRect(LEFT + x, y, r - x, b - y);
    }
  } else if (["PLAY", "CORRECT", "NEXT"].includes(state)) {
    label(`${number} / ${TOTAL} もん`, 300, 35, 24, SUB);
    box(36, 65, 528, 180);
    const positions = targets.length === 1 ? [300] : [178, 422];
    targets.forEach((k, i) => {
      const [name, kana, color] = COLORS[k], x = positions[i];
      label(kana, x, 105, 22, SUB);
      label(name, x, 179, targets.length === 1 ? 88 : 68, color);
    });
    if (targets.length === 2) label("と", 300, 179, 30);

    if (state === "PLAY") {
      label(targets.length === 1 ? "プレイヤー①に つたえよう" :
        "ふたりで ひとり1まいずつ", 300, 284, targets.length === 1 ? 27 : 29);
      instruction();
      label(hint, 300, 588, 20, SUB);
      gauge(92, 623, 416, 19, answerTimer.progress);
    } else {
      label("せいかい！", 300, 377, 62, GREEN);
      label("できたね！", 300, 457, 32, GREEN);
      ctx.save();
      ctx.beginPath();
      ctx.rect(LEFT, 0, CW, H);
      ctx.clip();
      ctx.translate(LEFT, 0);
      paintConfetti(ctx, now - correctSince);
      ctx.restore();
    }
  } else if (state === "SWAP") {
    label("こうたい！", 300, 112, 54);
    label("プレイヤー①と②を こうたいしてね", 300, 210, 26);
    people(300, 502, .95);
  } else if (state === "FINISH") {
    label("全問正解！", W / 2, 39, 49, GREEN);
    shots.forEach(({ n, photo }, i) => {
      const rect = PHOTO_BOXES[i];
      label(`${n}もんめ`, (rect[0] + rect[2]) / 2, 84, 20, SUB);
      fitPhoto(photo, rect);
    });
    label("しゃしんを タップすると 大きくなるよ", W / 2, 605, 22);
  } else if (state === "ZOOM" && zoom) {
    fitPhoto(zoom.photo, [0, 0, W, H]);
  }

  $("start").hidden = state !== "START";
  $("next").hidden = state !== "NEXT";
  $("swap").hidden = state !== "SWAP";
  $("finish").hidden = state !== "FINISH";
  $("reset").hidden = state !== "PLAY";
  $("photo3").hidden = state !== "FINISH" || !shots[0];
  $("photo6").hidden = state !== "FINISH" || !shots[1];
  $("zoom-controls").hidden = state !== "ZOOM";
}

// ── ゲーム進行 ────────────────────────────────

function beginCalibration() {
  reg.clear();
  clearPhotos();
  poseTimer.reset();
  answerTimer.reset();
  previousSingle = null;
  state = "CALIBRATE";
}

function question(n) {
  number = n;
  if (DOUBLE.has(n)) {
    const a = pick(KEYS);
    targets = [a, pick(KEYS.filter(k => k !== a))];
  } else {
    const a = pick(KEYS.filter(k => k !== previousSingle));
    previousSingle = a;
    targets = [a];
  }
  answerTimer.reset();
  hint = "";
  state = "PLAY";
}

function update(now, freshFrame) {
  if (state === "CORRECT" && now - correctSince >= CORRECT_SECONDS) {
    if (number === TOTAL) state = "FINISH";
    else if (number === SWAP_AFTER) state = "NEXT";
    else question(number + 1);
    return;
  }
  if (!freshFrame) return;

  if (state === "START") {
    if (poseTimer.update(highFive(detect()), now)) beginCalibration();
  } else if (state === "CALIBRATE") {
    if (reg.autoRegister(now)) question(1);
  } else if (state === "PLAY") {
    const players = detect();
    const gray = grayFrame(pc.getImageData(0, 0, CW, H));
    let covered;
    try {
      covered = targets.map(k => reg.hidden(gray, k)).every(r => r >= COVERED_RATIO);
    } finally {
      gray.delete();
    }
    const ids = targets.map(k => candidates(players, k, reg.boxes));
    let handsOK;
    if (targets.length === 1) {
      // 元のゲームと同じく、両手が重なって片手しか見えなくても可。
      handsOK = ids[0].length > 0;
    } else {
      const twoPeople = distinct(players);
      handsOK = twoPeople && ids[0].some(a => ids[1].some(b => a !== b));
      hint = !twoPeople ? "ふたりが うつるように ならんでね" :
        !handsOK ? "ひとり 1まいずつ おおってね" :
        !covered ? "白黒のもようを おおってね" : "そのまま キープ！";
    }
    if (answerTimer.update(covered && handsOK, now)) {
      state = "CORRECT";
      correctSince = now;
      startConfetti();
      playSound();
      if (DOUBLE.has(number)) takePhoto(number);
    }
  }
}

let lastGoodFrame = null;
let running = false;

function resetHolds() {
  poseTimer.reset();
  answerTimer.reset();
  if (state === "CALIBRATE") reg.interrupt();
}

function loop() {
  if (!running) return;
  try {
    const now = time();
    let freshFrame = false;
    if (!document.hidden && state !== "FINISH" && state !== "ZOOM" &&
        video.currentTime !== lastVideoTime && capture()) {
      if (lastGoodFrame !== null && now - lastGoodFrame > .5) resetHolds();
      lastVideoTime = video.currentTime;
      lastGoodFrame = now;
      freshFrame = true;
    }
    if (!document.hidden) {
      update(now, freshFrame);
      draw(now);
    }
    requestAnimationFrame(loop);
  } catch (err) {
    running = false;
    stream?.getTracks().forEach(track => track.stop());
    $("gate").hidden = false;
    $("enable").disabled = false;
    $("status").textContent = `ゲームを続けられませんでした：${err.message || err}`;
    console.error(err);
  }
}

$("start").onclick = beginCalibration;
$("next").onclick = () => { state = "SWAP"; };
$("swap").onclick = () => question(SWAP_AFTER + 1);
$("reset").onclick = beginCalibration;
$("finish").onclick = () => {
  poseTimer.reset();
  state = "START";
};
$("photo3").onclick = () => openPhoto(shots[0]);
$("photo6").onclick = () => openPhoto(shots[1]);
$("back").onclick = () => { state = "FINISH"; };
screen.onclick = () => { if (state === "ZOOM") state = "FINISH"; };

document.addEventListener("keydown", e => {
  if (!running) return;
  if (e.key.toLowerCase() === "r" && ["CALIBRATE", "PLAY"].includes(state)) {
    beginCalibration();
  } else if (e.key === "Escape" && state === "ZOOM") {
    state = "FINISH";
  }
});

document.addEventListener("visibilitychange", () => {
  resetHolds();
  lastVideoTime = -1;
  lastGoodFrame = null;
});

// ── ライブラリ・カメラの起動 ───────────────────

const MP_BASE = "https://cdn.jsdelivr.net/npm/@mediapipe/tasks-vision@0.10.21";
const CV_URL = "https://docs.opencv.org/4.10.0/opencv.js";

function loadOpenCV() {
  return new Promise((resolve, reject) => {
    const script = document.createElement("script");
    let settled = false;
    const timeout = setTimeout(() => fail(new Error("OpenCV.jsの読み込みがタイムアウトしました")), 60000);
    function fail(err) {
      if (settled) return;
      settled = true;
      clearTimeout(timeout);
      reject(err);
    }
    function ready() {
      if (settled || typeof globalThis.cv?.Mat !== "function") return;
      settled = true;
      clearTimeout(timeout);
      resolve(globalThis.cv);
    }

    globalThis.Module = {
      onRuntimeInitialized: () => setTimeout(ready, 0),
    };
    script.async = true;
    script.src = CV_URL;
    script.onload = () => {
      // OpenCV.jsのビルドによってはcvがPromiseとして提供される。
      if (typeof globalThis.cv?.then === "function") {
        globalThis.cv.then(instance => {
          globalThis.cv = instance;
          ready();
        }, fail);
      } else {
        if (globalThis.cv && typeof globalThis.cv.Mat !== "function") {
          const previous = globalThis.cv.onRuntimeInitialized;
          globalThis.cv.onRuntimeInitialized = function () {
            if (typeof previous === "function") previous.call(this);
            ready();
          };
        }
        ready();
      }
    };
    script.onerror = () => fail(new Error("OpenCV.jsを取得できませんでした"));
    document.head.append(script);
  });
}

let cvLoading;
let poseLoading;

async function loadPose() {
  const { FilesetResolver, PoseLandmarker } = await import(`${MP_BASE}/vision_bundle.mjs`);
  const files = await FilesetResolver.forVisionTasks(`${MP_BASE}/wasm`);
  return PoseLandmarker.createFromOptions(files, {
    baseOptions: {
      modelAssetPath: new URL("./pose_landmarker_lite.task", import.meta.url).href,
      delegate: "CPU",
    },
    runningMode: "IMAGE",
    numPoses: 2,
    minPoseDetectionConfidence: .35,
    minPosePresenceConfidence: .35,
  });
}

$("enable").onclick = async () => {
  const button = $("enable"), status = $("status");
  button.disabled = true;
  status.textContent = "カメラを じゅんびしています…";

  try {
    if (!window.isSecureContext || !navigator.mediaDevices?.getUserMedia) {
      throw new Error("iPadのSafariでHTTPSのページを開いてください。");
    }

    // Safariの音声制限に対応：タップの処理内でresumeを呼ぶ。
    try {
      const Audio = window.AudioContext || window.webkitAudioContext;
      if (Audio) {
        audio ??= new Audio();
        audio.resume().catch(console.warn);
        makeSound();
      }
    } catch (err) {
      console.warn("音なしで起動します", err);
    }

    stream = await navigator.mediaDevices.getUserMedia({
      video: {
        facingMode: { ideal: "user" },
        width: { ideal: 640 },
        height: { ideal: 480 },
      },
      audio: false,
    });
    video.srcObject = stream;
    await video.play();

    status.textContent = "姿勢推定とマーカー判定を 読みこんでいます…";
    cvLoading ??= loadOpenCV().catch(err => { cvLoading = null; throw err; });
    poseLoading ??= loadPose().catch(err => { poseLoading = null; throw err; });
    [cv, landmarker] = await Promise.all([cvLoading, poseLoading]);

    state = "START";
    resetHolds();
    lastVideoTime = -1;
    lastGoodFrame = null;
    $("gate").hidden = true;
    running = true;
    requestAnimationFrame(loop);
  } catch (err) {
    stream?.getTracks().forEach(track => track.stop());
    video.srcObject = null;
    status.textContent = err.name === "NotAllowedError"
      ? "カメラが許可されていません。Safariのサイト設定でカメラを許可してください。"
      : `起動できませんでした：${err.message || err}`;
    console.error(err);
  } finally {
    button.disabled = false;
  }
};

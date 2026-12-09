// Sound for the history map. Everything is synthesised with Web Audio: no recordings, nothing to license.
//  - effects: each element makes the noise of what it is (pen on paper, a card slapped down, a stamp, marching drums,
//    a blast, fire, a camera shutter for a photo); the camera whooshes when it flies.
//  - music: a travelling score in D at 96 bpm, mostly major with the folk flat seventh and one minor chord: a moving
//    bass, two sung voices, a plucked panduri-like figure in eighths and a soft frame drum. Hopeful, not cheerful.
// The same code renders live (AudioContext, cue by cue as the story plays) and offline for video export
// (OfflineAudioContext, every cue at once), so the video sounds exactly like the site.
"use strict";
(function () {
  const NOTE = n => 440 * Math.pow(2, (n - 69) / 12);       // MIDI number -> Hz
  // A journey in D: mostly major with the folk flat seventh (C), one minor chord for weight. Each chord is two 4/4
  // measures at 96 bpm. b: bass root; v: two sung voices; arp: the plucked figure.
  const PROG = [
    [38, [57, 62], [62, 66, 69, 74]], [36, [55, 64], [60, 64, 67, 72]], [43, [55, 62], [59, 62, 67, 71]], [38, [57, 66], [62, 66, 69, 74]],
    [38, [57, 62], [62, 66, 69, 74]], [36, [55, 64], [60, 64, 67, 72]], [45, [57, 64], [57, 61, 64, 69]], [38, [57, 62], [62, 66, 69, 74]],
    [43, [55, 62], [55, 59, 62, 67]], [38, [57, 66], [62, 66, 69, 74]], [47, [54, 62], [59, 62, 66, 71]], [45, [57, 64], [57, 61, 64, 69]],
    [43, [55, 62], [55, 59, 62, 67]], [36, [55, 64], [60, 64, 67, 72]], [45, [57, 64], [57, 61, 64, 69]], [38, [57, 62], [62, 66, 69, 74]]];
  const BEAT = 60 / 96, BAR = BEAT * 8;     // seconds per chord (two measures)
  const ARP = [0, 1, 2, 3, 2, 1, 2, 3, 0, 1, 2, 3, 3, 2, 1, 2];     // which arp note on each eighth

  function rngf(seed) { let s = seed >>> 0 || 1; return () => ((s = Math.imul(s ^ (s >>> 15), 2246822507) ^ Math.imul(s ^ (s >>> 13), 3266489909)) >>> 0) / 4294967296; }

  class Score {
    constructor(ctx, out) {
      this.ctx = ctx; this.out = out;
      const sr = ctx.sampleRate, n = sr * 2, buf = ctx.createBuffer(1, n, sr), d = buf.getChannelData(0), r = rngf(7);
      for (let i = 0; i < n; i++) d[i] = r() * 2 - 1;
      this.noise = buf;
      this.sfx = ctx.createGain(); this.sfx.gain.value = 0.7;
      const soft = ctx.createBiquadFilter(); soft.type = "lowpass"; soft.frequency.value = 7500; soft.Q.value = 0.5; this.sfx.connect(soft); soft.connect(out);     // paper, not hiss
      this.mus = ctx.createGain(); this.mus.gain.value = 0.8; this.mus.connect(out);
      // a small room for both: a generated impulse response, 2.4 s decay
      const ir = ctx.createBuffer(2, Math.floor(sr * 2.4), sr);
      for (let c = 0; c < 2; c++) { const x = ir.getChannelData(c), q = rngf(11 + c); for (let i = 0; i < x.length; i++) x[i] = (q() * 2 - 1) * Math.pow(1 - i / x.length, 3.2); }
      this.verb = ctx.createConvolver(); this.verb.buffer = ir; const wet = ctx.createGain(); wet.gain.value = 0.32; this.verb.connect(wet); wet.connect(out);
      this.mus.connect(this.verb);
      const sw = ctx.createGain(); sw.gain.value = 0.25; this.sfx.connect(sw); sw.connect(this.verb);
      this.r = rngf(3);
    }
    // ---- building blocks
    env(g, t, a, peak, d, end = 0.0001) { g.gain.setValueAtTime(0.0001, t); g.gain.exponentialRampToValueAtTime(peak, t + a); g.gain.exponentialRampToValueAtTime(end, t + a + d); }
    noiseSrc(t, dur, rate = 1) { const s = this.ctx.createBufferSource(); s.buffer = this.noise; s.loop = true; s.playbackRate.value = rate; s.start(t, this.r() * 1.5); s.stop(t + dur + 0.05); return s; }
    filt(type, f, q = 1) { const b = this.ctx.createBiquadFilter(); b.type = type; b.frequency.value = f; b.Q.value = q; return b; }
    chain(...nodes) { for (let i = 0; i < nodes.length - 1; i++) nodes[i].connect(nodes[i + 1]); return nodes[nodes.length - 1]; }
    tone(t, f, dur, type = "sine", peak = 0.2, a = 0.005, dest = this.sfx, f1) {
      const o = this.ctx.createOscillator(), g = this.ctx.createGain(); o.type = type; o.frequency.setValueAtTime(f, t);
      if (f1) o.frequency.exponentialRampToValueAtTime(f1, t + dur);
      this.env(g, t, a, peak, dur); o.connect(g); g.connect(dest); o.start(t); o.stop(t + a + dur + 0.05); return g;
    }
    burstN(t, dur, type, f, peak, q = 1, a = 0.003, rate = 1) { const g = this.ctx.createGain(); this.env(g, t, a, peak, dur); this.chain(this.noiseSrc(t, a + dur, rate), this.filt(type, f, q), g, this.sfx); return g; }

    // ---- effects, one per kind of thing that appears
    paper(t, v = 1) { this.burstN(t, 0.09, "bandpass", 1800, 0.22 * v, 0.7); this.tone(t, 110, 0.08, "sine", 0.12 * v); }       // a sheet slapped down
    whoosh(t, dur) {
      dur = Math.min(2.2, Math.max(0.35, dur)); const g = this.ctx.createGain(), f = this.filt("bandpass", 300, 1.3);
      f.frequency.setValueAtTime(260, t); f.frequency.exponentialRampToValueAtTime(1400, t + dur * 0.55); f.frequency.exponentialRampToValueAtTime(380, t + dur);
      g.gain.setValueAtTime(0.0001, t); g.gain.exponentialRampToValueAtTime(0.13, t + dur * 0.5); g.gain.exponentialRampToValueAtTime(0.0001, t + dur);
      this.chain(this.noiseSrc(t, dur), f, g, this.sfx);
    }
    pen(t, dur, v = 1) {        // felt marker dragged across paper: filtered noise with a scratchy wobble
      dur = Math.min(2.5, Math.max(0.2, dur)); const g = this.ctx.createGain(), f = this.filt("bandpass", 3200, 0.8), lfo = this.ctx.createOscillator(), lg = this.ctx.createGain();
      g.gain.setValueAtTime(0.0001, t); g.gain.linearRampToValueAtTime(0.05 * v, t + 0.04); g.gain.setValueAtTime(0.05 * v, t + dur - 0.06); g.gain.linearRampToValueAtTime(0.0001, t + dur);
      lfo.frequency.value = 9 + this.r() * 5; lg.gain.value = 0.025 * v; lfo.connect(lg); lg.connect(g.gain); lfo.start(t); lfo.stop(t + dur);
      this.chain(this.noiseSrc(t, dur), f, g, this.sfx);
    }
    typing(t, dur) { for (let x = 0; x < Math.min(dur, 1.8); x += 0.08 + this.r() * 0.07) this.burstN(t + x, 0.018, "bandpass", 1800 + this.r() * 1200, 0.035, 1.2); }
    stamp(t) { this.tone(t, 90, 0.22, "sine", 0.4, 0.002, this.sfx, 45); this.burstN(t, 0.06, "lowpass", 900, 0.35); }
    letters(t, n) { for (let i = 0; i < n; i++) this.paper(t + i * 0.11, 0.6); }
    boom(t) { this.tone(t, 70, 1.1, "sine", 0.5, 0.004, this.sfx, 30); this.burstN(t, 1.3, "lowpass", 600, 0.45, 0.7, 0.004); this.burstN(t, 0.12, "highpass", 1500, 0.2); }
    drums(t, dur) { for (let x = 0; x < Math.min(dur, 3); x += 0.42) { this.tone(t + x, 95, 0.18, "sine", 0.22, 0.002, this.sfx, 60); this.burstN(t + x, 0.05, "lowpass", 700, 0.12); } }
    fire(t) { for (let i = 0; i < 26; i++) this.burstN(t + this.r() * 1.6, 0.015 + this.r() * 0.03, "bandpass", 900 + this.r() * 2400, 0.12 * this.r(), 2); this.burstN(t, 1.6, "lowpass", 400, 0.08, 0.7, 0.3); }
    thud(t) { this.tone(t, 60, 0.4, "sine", 0.45, 0.003, this.sfx, 38); this.burstN(t, 0.25, "lowpass", 300, 0.3); }
    shutter(t) { this.burstN(t, 0.018, "highpass", 3000, 0.28, 0.8, 0.001); this.burstN(t + 0.075, 0.03, "bandpass", 2200, 0.22, 1.2, 0.001); }
    chime(t) { for (const [n, d] of [[74, 0], [81, 0.12], [86, 0.24]]) this.tone(t + d, NOTE(n), 1.6, "triangle", 0.07, 0.004); }
    swell(t) { this.burstN(t, 0.6, "lowpass", 700, 0.06, 0.7, 0.25); }
    cue(c, t) {
      switch (c.type) {
        case "whoosh": return this.whoosh(t, c.dur);
        case "card": case "piece": case "flag": case "caption": return this.paper(t, c.type === "piece" ? 0.7 : 1);
        case "type": return this.typing(t, c.dur);
        case "ink": case "army-ink": return this.pen(t, c.dur, c.v ?? 1);
        case "note": return this.pen(t, c.dur ?? 0.5, 0.8);
        case "tag": return this.paper(t, 0.45);
        case "stamp": return this.stamp(t);
        case "year": return this.letters(t, c.n || 4);
        case "burst": return this.boom(t);
        case "army": return this.drums(t, c.dur);
        case "fire": return this.fire(t);
        case "castle": return this.thud(t);
        case "photo": return this.shutter(t);
        case "rays": return this.chime(t);
        case "paint": return this.swell(t);
      }
    }

    // ---- music, chord by chord from absolute index i at context time t. It builds: voices and bass first, the plucked
    // figure from the second chord, the drum from the third; every fourth loop drops the drum for a breath.
    bar(i, t) {
      const ctx = this.ctx, [b, [m, tp], arp] = PROG[i % PROG.length], end = t + BAR + 0.9, loop = Math.floor(i / PROG.length);
      const voice = (n, peak, form) => {      // a sung "ah": two detuned saws through a vowel filter
        const g = ctx.createGain(), f1 = this.filt("bandpass", form, 1.8), f2 = this.filt("lowpass", 2200, 0.5);
        g.gain.setValueAtTime(0.0001, t); g.gain.exponentialRampToValueAtTime(peak, t + 0.7); g.gain.setValueAtTime(peak, t + BAR - 0.3); g.gain.exponentialRampToValueAtTime(0.0001, end);
        for (const dt of [-5, 6]) { const o = ctx.createOscillator(); o.type = "sawtooth"; o.frequency.value = NOTE(n); o.detune.value = dt; o.connect(f1); o.start(t); o.stop(end + 0.1); }
        f1.connect(f2); f2.connect(g); g.connect(this.mus);
      };
      voice(m, 0.032, 900); voice(tp, 0.026, 1300);
      {   // bass: the root, re-struck on each measure so it moves rather than drones
        for (const k of [0, 4]) {
          const tt = t + k * BEAT, g = ctx.createGain(), f = this.filt("lowpass", 420, 0.8);
          g.gain.setValueAtTime(0.0001, tt); g.gain.exponentialRampToValueAtTime(0.085, tt + 0.03); g.gain.exponentialRampToValueAtTime(0.03, tt + 1.2); g.gain.exponentialRampToValueAtTime(0.0001, tt + 4 * BEAT + 0.2);
          for (const [n, dt] of [[b, -3], [b, 3], [b + 12, 0]]) { const o = ctx.createOscillator(); o.type = "sawtooth"; o.frequency.value = NOTE(n); o.detune.value = dt; o.connect(f); o.start(tt); o.stop(tt + 4 * BEAT + 0.3); }
          f.connect(g); g.connect(this.mus);
        }
      }
      if (i >= 1) {     // the plucked figure in eighths, like a panduri, accented on the beat
        for (let k = 0; k < 16; k++) {
          const tt = t + k * BEAT / 2, n = arp[ARP[k]] + (k === 12 && i % 2 ? 12 : 0), acc = k % 2 ? 0.6 : 1;
          const o = ctx.createOscillator(), g = ctx.createGain(), f = this.filt("lowpass", 2400, 1);
          o.type = "sawtooth"; o.frequency.value = NOTE(n); f.frequency.setValueAtTime(3400, tt); f.frequency.exponentialRampToValueAtTime(500, tt + 0.35);
          this.env(g, tt, 0.003, 0.036 * acc, 0.42); o.connect(f); f.connect(g); g.connect(this.mus); o.start(tt); o.stop(tt + 0.5);
        }
      }
      if (i >= 2 && loop % 4 !== 3) {     // a soft frame drum on 1 and 3, a lighter tap on the "and" of 4; a brush on the off-beats
        for (let k = 0; k < 8; k++) {
          const tt = t + k * BEAT;
          if (k % 2 === 0) { this.tone(tt, 82, 0.35, "sine", k % 4 === 0 ? 0.16 : 0.11, 0.003, this.mus, 52); }
          const gb = ctx.createGain(); this.env(gb, tt + BEAT / 2, 0.004, 0.012, 0.08); this.chain(this.noiseSrc(tt + BEAT / 2, 0.1), this.filt("highpass", 5000, 0.7), gb, this.mus);
          if (k % 4 === 3) this.tone(tt + BEAT / 2, 120, 0.18, "sine", 0.06, 0.003, this.mus, 80);
        }
      }
    }
  }

  // ---- what plays when: cues in story time, built from the engine's elements and camera keys
  function cues(eng) {
    const out = [], K = eng.camKeys;
    for (let i = 0; i < K.length - 1; i++) {
      const a = eng.shot(K[i].shot), b = eng.shot(K[i + 1].shot), d = K[i + 1].t - K[i].t;
      const move = Math.hypot(a[0] - b[0], a[1] - b[1]) * Math.min(a[2], b[2]) + Math.abs(Math.log(b[2] / a[2])) * 600;
      if (d > 0.2 && move > 160) out.push({ at: K[i].t, type: "whoosh", dur: d });
    }
    for (const e of eng.els) {
      const at = e.at, k = e.kind;
      if (k === "label" || k === "dot" || k === "spread") continue;
      if (k === "caption") { out.push({ at: at + 0.1, type: "type", dur: 1.6 }); continue; }
      if (k === "ink") { out.push({ at, type: "ink", dur: e.dur ?? 0.4, v: e.style === "sweep" ? 1.2 : 1 }); continue; }
      if (k === "year") { out.push({ at, type: "year", n: String(HistoryMap.tr(e.text, "en") || "").length || 4 }); continue; }
      if (k === "army") { out.push({ at, type: "army", dur: e.dur ?? 1.5 }); continue; }
      if (k === "piece" && e.drop) { out.push({ at, type: "stamp" }); continue; }
      out.push({ at, type: k, dur: e.dur });
    }
    for (const o of eng.ops) if (o.kind === "paint") out.push({ at: o.at, type: "paint" });
    return out.sort((x, y) => x.at - y.at);
  }

  // ---- live: one AudioContext, music scheduled a few seconds ahead, effects fired as the story passes them
  class Live {
    constructor(eng) { this.eng = eng; this.on = localStorage.getItem("hm-sound") !== "off"; this.list = cues(eng); this.ctx = null; this.nextBar = 0; this.barT = 0; }
    start() {       // call from a user gesture (browsers block sound before one)
      if (!this.on) return;
      if (!this.ctx) {
        const AC = window.AudioContext || window.webkitAudioContext; if (!AC) return;
        this.ctx = new AC(); this.master = this.ctx.createGain(); this.master.gain.value = 0.85; this.master.connect(this.ctx.destination);
        this.score = new Score(this.ctx, this.master); this.barT = this.ctx.currentTime + 0.1;
        this.timer = setInterval(() => this.ahead(), 500); this.ahead();
      }
      if (this.ctx.state === "suspended") this.ctx.resume();
    }
    ahead() { if (!this.ctx || !this.on) return; while (this.barT < this.ctx.currentTime + 4) { this.score.bar(this.nextBar++, this.barT); this.barT += BAR; } }
    set(on) {
      this.on = on; localStorage.setItem("hm-sound", on ? "on" : "off");
      if (!this.ctx) { if (on) this.start(); return; }
      const now = this.ctx.currentTime; this.master.gain.cancelScheduledValues(now); this.master.gain.setTargetAtTime(on ? 0.85 : 0, now, 0.08);
      if (on) { this.barT = Math.max(this.barT, now + 0.05); this.ctx.resume(); this.ahead(); }
    }
    // story time advanced from t0 to t1 while playing at `rate`: fire the cues in between, at their exact moments
    pass(t0, t1, rate) {
      if (!this.ctx || !this.on || t1 <= t0 || t1 - t0 > 1) return;
      const now = this.ctx.currentTime;
      for (const c of this.list) { if (c.at <= t0) continue; if (c.at > t1) break; this.score.cue(Object.assign({}, c, { dur: (c.dur ?? 0) / rate }), now + 0.03); }
    }
  }

  // ---- offline: the whole soundtrack of a video as 16-bit stereo WAV bytes
  async function render(eng, t0, t1, rate) {
    const sr = 48000, len = (t1 - t0) / rate + 1.5, ctx = new OfflineAudioContext(2, Math.ceil(sr * len), sr);
    const master = ctx.createGain(); master.gain.value = 0.85; master.connect(ctx.destination);
    const sc = new Score(ctx, master);
    for (let i = 0, t = 0.05; t < len; i++, t += BAR) sc.bar(i, t);
    for (const c of cues(eng)) if (c.at >= t0 - 1e-6 && c.at < t1) sc.cue(Object.assign({}, c, { dur: (c.dur ?? 0) / rate }), (c.at - t0) / rate + 0.02);
    master.gain.setValueAtTime(0.85, Math.max(0, len - 2.5)); master.gain.linearRampToValueAtTime(0, len);     // fade out at the end
    const buf = await ctx.startRendering(), n = buf.length, L = buf.getChannelData(0), R = buf.getChannelData(1);
    const out = new DataView(new ArrayBuffer(44 + n * 4)), str = (o, s) => [...s].forEach((ch, i) => out.setUint8(o + i, ch.charCodeAt(0)));
    str(0, "RIFF"); out.setUint32(4, 36 + n * 4, true); str(8, "WAVE"); str(12, "fmt "); out.setUint32(16, 16, true); out.setUint16(20, 1, true); out.setUint16(22, 2, true);
    out.setUint32(24, sr, true); out.setUint32(28, sr * 4, true); out.setUint16(32, 4, true); out.setUint16(34, 16, true); str(36, "data"); out.setUint32(40, n * 4, true);
    let peak = 0; for (let i = 0; i < n; i++) peak = Math.max(peak, Math.abs(L[i]), Math.abs(R[i]));
    const k = peak > 0.98 ? 0.98 / peak : 1;      // never clip
    for (let i = 0; i < n; i++) { out.setInt16(44 + i * 4, Math.max(-1, Math.min(1, L[i] * k)) * 32767, true); out.setInt16(46 + i * 4, Math.max(-1, Math.min(1, R[i] * k)) * 32767, true); }
    return out.buffer;
  }

  window.HistorySound = { Live, render, cues };
})();

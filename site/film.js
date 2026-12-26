import {angles, loadFilm, makePlate, marks} from "./threads.js";

const $ = selector => document.querySelector(selector);
const canvas = $("canvas"), plate = $(".plate"), slider = $("#clock"), play = $("#play");
const views = document.querySelectorAll("[data-view]");
const reduce = matchMedia("(prefers-reduced-motion: reduce)");
const clamp = (x, a=0, b=1) => Math.max(a,Math.min(b,x));
const ease = x => clamp(x)**2 * (3-2*clamp(x));
const gap = .78;
const finalAngle = [.61,-.64];
const icons = {
  play: "M6 4l13 8-13 8Z",
  pause: "M5 4h5v16H5z M14 4h5v16h-5z",
  push: "M3 11h14l-6-6 1.5-1.5L21 12l-8.5 8.5L11 19l6-6H3z"
};
const cues = {
  cover: ["Two threads", "One line of particles, filmed in two flows."],
  film: ["The excursion", "The films agree. We show them apart."],
  home: ["The return", "Every tracer has come home."],
  back: ["Rewind", "Put the two films together. Stop halfway."],
  ready: ["At rest", "Both fluids are still. Both drives are active."],
  replay: ["The push", "The same sideways push. Each drive runs as before."],
  stop: ["Switch-off", "Both drives are off. Watch the two lights on each thread."],
  coast: ["The coast", "Gold moves in its plane. Blue rises and falls."],
  end: ["The exposure", "Try looking from above. Then turn the view."],
  cut: ["Early cut", "The same push. This time the drives stop immediately."],
  early: ["The coast", "The two threads move together. Both keep their heights."],
  together: ["The exposure", "Both keep their curve. In the first replay gold went flat."]
};

function start(samples) {
  const draw = makePlate(canvas, samples);
  const state = {t:.5, run:"original", separation:gap, zoom:1, exposure:1};
  let cover = true, playing = false, elapsed = 0, last = 0, frame = 0;
  let manual = null, view = "angle", transition = null, current = "", action = "";
  let showReadings = false;
  const original = () => state.run === "original";
  const end = () => original() ? 8 : 13;
  const setText = (el, value) => { if (el.textContent !== value) el.textContent = value; };
  function progress(el) {
    el.style.setProperty("--pos", 100 * el.valueAsNumber / el.max + "%");
  }

  // Film time is only a playback control. Model time t runs backwards on
  // rewind and holds at the instant both drives stop. Scrubbing is reversible.
  function scene() {
    const q=elapsed, cut=state.run==="cut";
    state.separation=0;
    if (original()) {
      state.separation = gap*(1-ease((q-6.2)/1.8));
      if (cover) { state.t=.5; return "cover"; }
      if (q < 5.5) { state.t=q/5.5; return "film"; }
      if (q < 6.2) { state.t=1; return "home"; }
      if (q < 8) { state.t=1-.5*ease((q-6.2)/1.8); return "back"; }
      state.t=.5;
      return "ready";
    }
    if (q < 4) { state.t=.5+q/8; return cut ? "cut" : "replay"; }
    if (q <= 5) { state.t=1; return cut ? "early" : "stop"; }
    const x=(q-5)/8;
    state.t=1+x*(1+3*x);
    return cut ? (q<13 ? "early" : "together") : (q<13 ? "coast" : "end");
  }

  function camera(now) {
    if (transition) {
      const u=ease((now-transition.start)/550);
      manual=transition.from.map((v,i) => v+(transition.to[i]-v)*u);
      if (u===1) { manual=transition.to; transition=null; }
    }
    let angle=manual || angles.angle;
    if (!manual && reduce.matches) {
      angle = angles.side;
      view = "side";
    } else if (!manual && original()) {
      view = "angle";
    } else if (!manual) {
      const toSide = 1-ease((elapsed-1)/2.6), turn = ease((elapsed-8.6)/4.25);
      angle=angles.angle.map((v,i)=>v*toSide+finalAngle[i]*turn);
      view = toSide===0 && turn===0 ? "side" : "angle";
    }
    [state.azimuth,state.tilt]=angle;
    for (const button of views) button.setAttribute("aria-pressed",button.dataset.view===view);
  }

  function render(now) {
    frame=0;
    if (playing) {
      elapsed=Math.min(end(),elapsed + clamp((now-last)/1000,0,.08));
      last=now;
      if (elapsed>=end()) playing=false;
    }
    const phase=scene();
    const waiting=phase==="ready";
    if (phase!==current) {
      current=phase;
      setText($("#chapter"),cues[phase][0]);
      showReadings=state.run==="cut" || (state.run==="push" && state.t>=1);
    }
    const btn = playing ? "Pause" : cover ? "Play film" : waiting ? "Push both" :
      elapsed===end() ? "Replay" : "Play";
    if (btn!==action) {
      action=btn;
      setText($("#play span"),btn);
      $("#play path").setAttribute("d",icons[playing ? "pause" : waiting ? "push" : "play"]);
      play.classList.toggle("push",waiting);
    }
    // Reserve exact dates for actual instants, even while scrubbing or
    // rewinding. At a rounded event date tell which side the frame is on.
    const date = state.t.toFixed(2), target = Number(date);
    const relation = state.t === target ? "=" : [0,.5,1,5].includes(target)
      ? (state.t < target ? "<" : ">") : "≈";
    setText($("#date span"), relation+" "+date);
    slider.value=Math.round(10000*(cover ? 2.75 : elapsed)/end());
    slider.setAttribute("aria-valuetext", cues[phase][0]+", t "+relation+" "+date);
    progress(slider);
    camera(now);
    const message = transition ? "Turning the view."
      : state.run==="cut" && view==="side"
      ? "The motion is straight toward or away from you. Try Oblique."
      : state.run==="push" && (phase==="stop" || phase==="coast") && view==="above"
      ? "The drives are off. The lights overlap from above. Try Side."
      : !original() && elapsed===end() && view==="above"
      ? "From above the two threads coincide. Try Side."
      : (phase==="stop" || phase==="coast") && view!=="side"
      ? "The drives are off. Choose Side to isolate the change in height."
      : phase==="end" && view==="side" ? "Choose Oblique to see how far gold has moved."
      : cues[phase][1];
    setText($("#cue"),message);
    let guide=cover ? "The same motion, shown twice. Drag to turn the preview." : "The two films are shown apart. Drag to turn the view.";
    if (phase==="back") guide="The two views are coming together as we rewind to the push.";
    else if (waiting) guide="The two films now coincide. The push changes velocity instantly.";
    else if (!original() && !showReadings) guide="The two films now share one frame. Side looks along the push.";
    else if (showReadings) {
      const {blue,gold}=marks(samples,state.t,state.run);
      guide="Height of the original trough. Blue "+blue.toFixed(3)+" · Gold "+gold.toFixed(3)+".";
    }
    setText($("#guide"),guide);
    if (!original() && state.t>=1) $("#compare").hidden=false;
    draw(state);
    if (playing || transition) request();
  }

  function request() { frame ||= requestAnimationFrame(render); }
  function resume() { playing=true; last=performance.now(); request(); }
  function pause() { playing=false; request(); }
  function take(run, time=0, autoplay=true) {
    plate.classList.toggle("edited",run!=="original");
    state.run=run;
    cover=false;
    elapsed=time;
    setText($("#compare"),run==="cut" ? "Keep drives to 1" : "Cut at the push");
    setText($("#horizon"),run==="cut" ? "Old finish" : "At switch-off");
    if (autoplay) resume(); else pause();
  }
  function toggle() {
    if (playing) pause();
    else if (cover) take("original");
    else if (elapsed===end()) take(original() ? "push" : state.run);
    else resume();
  }
  play.onclick=toggle;
  $("#reset").onclick=()=>{
    transition=manual=null; view="angle";
    state.zoom=state.exposure=1;
    $("#compare").hidden=true;
    $("#exposure").value=100;
    progress($("#exposure"));
    take("original");
  };
  slider.oninput=()=>{ cover=false; elapsed=end()*slider.valueAsNumber/10000; pause(); };
  $("#exposure").oninput=e=>{ state.exposure=e.target.valueAsNumber/100; progress(e.target); request(); };
  progress($("#exposure"));
  $("#horizon").onclick=()=>take(state.run,4.5,false);
  $("#compare").onclick=()=>take(state.run==="cut" ? "push" : "cut");

  function choose(key, instantly=false) {
    const target=(key==="angle" && !original()) ? finalAngle : angles[key];
    transition=null;
    view=key;
    state.zoom=1;
    if (instantly || reduce.matches) manual=target;
    else transition={start:performance.now(),from:[state.azimuth,state.tilt],to:target};
    request();
  }
  for(const button of views) button.onclick=()=>choose(button.dataset.view);
  for(const button of document.querySelectorAll("[data-jump]")) button.onclick=()=>{
    const goal=button.dataset.jump;
    if(goal==="cut") { take("cut"); choose("angle",true); }
    else { take("push",goal==="side" ? 4.5 : 13,false); choose(goal,true); }
    plate.scrollIntoView({block:"center"});
    play.focus({preventScroll:true});
  };
  function expand() {
    const big=plate.classList.toggle("expanded");
    const full=$("#full");
    full.title=big ? "Exit full view" : "Full view";
    full.setAttribute("aria-label",full.title);
    $("#full path").setAttribute("d",big ? "M10 4v6H4m16 0h-6V4m0 16v-6h6M4 14h6v6" : "M4 10V4h6m4 0h6v6m0 4v6h-6m-4 0H4v-6");
    for (const el of document.querySelectorAll("header,figcaption,article,footer")) el.inert=big;
    request();
  }
  $("#full").onclick=expand;
  document.addEventListener("keydown",e=>{
    if (e.key==="Escape" && plate.classList.contains("expanded")) expand();
  });
  // Pausing preserves the same sampled curves and the same open shutter.
  document.addEventListener("visibilitychange",()=>{ if (document.hidden) pause(); });
  new IntersectionObserver(([entry])=>{ if (!entry.isIntersecting) pause(); }).observe(plate);
  new ResizeObserver(request).observe($(".screen"));

  function turn(dx,dy) {
    transition=null;
    const [a,b]=manual || [state.azimuth,state.tilt];
    manual=[a+dx,clamp(b+dy,-Math.PI/2,Math.PI/2)];
    view="free";
    request();
  }
  function zoom(k) { state.zoom=clamp(state.zoom*k,.55,3); request(); }
  const fingers=new Map();
  const distance=()=>{
    const [a,b]=fingers.values();
    return Math.max(1,Math.hypot(a.x-b.x,a.y-b.y));
  };
  canvas.onpointerdown=e=>{
    canvas.setPointerCapture(e.pointerId);
    fingers.set(e.pointerId,e);
  };
  canvas.onpointermove=e=>{
    const f=fingers.get(e.pointerId);
    if (!f) return;
    const old=fingers.size===2 && distance();
    fingers.set(e.pointerId,e);
    if (old) zoom(distance()/old);
    else turn(4*(e.x-f.x)/canvas.clientWidth,3*(e.y-f.y)/canvas.clientHeight);
  };
  canvas.onpointercancel=canvas.onlostpointercapture=canvas.onpointerup=e=>fingers.delete(e.pointerId);
  canvas.ondblclick=()=>choose("angle");
  canvas.onkeydown=e=>{
    switch (e.key) {
      case "ArrowLeft": turn(-.09,0); break;
      case "ArrowRight": turn(.09,0); break;
      case "ArrowUp": turn(0,.09); break;
      case "ArrowDown": turn(0,-.09); break;
      case "+": case "=": zoom(1.12); break;
      case "-": zoom(1/1.12); break;
      case "Home": choose("angle"); break;
      case " ": toggle(); break;
      default: return;
    }
    e.preventDefault();
  };
  $("a[href='#calculation']").onclick=()=>{ $("#calculation").open=true; };
  canvas.hidden=false;
  $(".screen img").hidden=true;
  $(".shortcuts").hidden=false;
  render(performance.now());
}

loadFilm().then(start).catch(error=>{
  console.error(error);
  canvas.hidden=true;
  $(".screen img").hidden=false;
  $(".shortcuts").hidden=true;
  $("#guide").textContent="Still exposure. Reload for the interactive film, or read the experiment below.";
});

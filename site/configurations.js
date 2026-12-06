"use strict";

function drawConfigurations() {
  const canvas = get("configurations");
  const context = canvas.getContext("2d");
  if (!context) return;
  const { width, height } = canvas;
  const retroPixel = 1;
  const retroWidth = width / retroPixel;
  const retroHeight = height / retroPixel;
  const radius = 166;
  const centerY = height / 2;
  const pitch = 0.43;
  const sinPitch = Math.sin(pitch);
  const cosPitch = Math.cos(pitch);
  const fadeStart = -0.48;
  const fadeEnd = 0.28;
  const depthStops = [-0.48, -0.32, -0.16, 0, 0.14, 0.28];
  let retro = document.documentElement.dataset.theme === "schwartz";

  function frontWeight(depth) {
    const t = Math.max(0, Math.min(1, (depth - fadeStart) / (fadeEnd - fadeStart)));
    return t * t * (3 - 2 * t);
  }

  function latPoint(latitude, angle) {
    return [
      Math.cos(latitude) * Math.cos(angle),
      Math.cos(latitude) * Math.sin(angle),
      Math.sin(latitude),
    ];
  }

  const rotation = get("configuration-angle");
  const aSlider = get("configuration-a");
  const bSlider = get("configuration-b");
  const tbp = get("lock-tbp");
  const pyramid = get("lock-pyramid");
  const demo = canvas.closest(".depth-demo");
  const parameters = demo.querySelector(".depth-parameters");
  const coupling = parameters.querySelector(".depth-coupling");
  let a = Number(aSlider.value);
  let b = Number(bSlider.value);
  let lock = "free";

  const model = {
    centerX: width / 2,
    retroFill: [232, 218, 255],
    retroGrid: [190, 170, 223],
    retroEdges: [[178, 148, 202], [138, 96, 177], [96, 62, 151], [60, 35, 117]],
  };
  const pyramidEdges = [[1, 3], [3, 2], [2, 4], [4, 1], [0, 1], [0, 2], [0, 3], [0, 4]];

  function updateModel() {
    const da = Math.sqrt(1 - a * a);
    const db = Math.sqrt(1 - b * b);
    model.vertices = [[0, 0, 1], [da, 0, -a], [-da, 0, -a], [0, db, -b], [0, -db, -b]];
    if (a === 0 && b === 0.5) model.edges = [...pyramidEdges, [3, 4]];
    else if (a === 0.5 && b === 0) model.edges = [...pyramidEdges, [1, 2]];
    else model.edges = pyramidEdges;
  }

  function projector(centerX, yaw) {
    const sinYaw = Math.sin(yaw);
    const cosYaw = Math.cos(yaw);
    return ([x, y, z]) => {
      const depth = x * sinYaw + y * cosYaw;
      return [
        centerX + radius * (x * cosYaw - y * sinYaw),
        centerY - radius * (z * cosPitch - depth * sinPitch),
        depth * cosPitch + z * sinPitch,
      ];
    };
  }

  function stroke(target, points) {
    target.beginPath();
    points.forEach(([x, y], index) => index ? target.lineTo(x, y) : target.moveTo(x, y));
    target.stroke();
  }

  const backdrop = document.createElement("canvas");
  const background = backdrop.getContext("2d");

  function visitGridSegments(centerX, visit) {
    const project = projector(centerX, 0.34);
    function drawCurve(pointAt) {
      let last = project(pointAt(0));
      for (let i = 1; i <= 72; i += 1) {
        const point = project(pointAt(i * Math.PI / 36));
        visit(last, point);
        last = point;
      }
    }
    for (const latitude of [-0.64, 0, 0.64]) drawCurve((angle) => latPoint(latitude, angle));
    for (const angle of [0, Math.PI / 3, 2 * Math.PI / 3]) drawCurve((latitude) => latPoint(latitude, angle));
  }

  function drawSphereGrid({ centerX }) {
    const haloRadius = radius * 1.23;
    const halo = background.createRadialGradient(centerX, centerY, radius * 0.5,
      centerX, centerY, haloRadius);
    halo.addColorStop(0, "#7572e527");
    halo.addColorStop(1, "#7774e500");
    background.fillStyle = halo;
    background.fillRect(centerX - haloRadius, centerY - haloRadius, 2 * haloRadius, 2 * haloRadius);

    background.beginPath();
    background.arc(centerX, centerY, radius, 0, Math.PI * 2);
    background.fillStyle = "#495da128";
    background.fill();
    background.strokeStyle = "#a9bafa90";
    background.lineWidth = 1.4;
    background.stroke();

    visitGridSegments(centerX, (last, point) => {
      const opacity = 0.13 + 0.20 * frontWeight((last[2] + point[2]) / 2);
      background.strokeStyle = `rgba(164, 176, 240, ${opacity})`;
      background.lineWidth = 1;
      stroke(background, [last, point]);
    });
  }

  let retroBackdrop;
  let retroFrame;
  const retroOutline = [31, 45, 94];
  const retroNearPoint = [255, 203, 68];
  const retroFarPoint = [235, 160, 68];

  function writePixel(pixels, x, y, color) {
    const offset = (y * retroWidth + x) * 4;
    pixels[offset] = color[0];
    pixels[offset + 1] = color[1];
    pixels[offset + 2] = color[2];
    pixels[offset + 3] = 255;
  }

  function visitLinePixels(a, b, visit) {
    const x = Math.floor(a[0] / retroPixel);
    const y = Math.floor(a[1] / retroPixel);
    const dx = Math.floor(b[0] / retroPixel) - x;
    const dy = Math.floor(b[1] / retroPixel) - y;
    const steps = Math.max(Math.abs(dx), Math.abs(dy), 1);
    const length = Math.hypot(b[0] - a[0], b[1] - a[1]);
    for (let step = 0; step <= steps; step += 1) {
      const t = step / steps;
      visit(x + Math.round(t * dx), y + Math.round(t * dy), t, Math.floor(length * t));
    }
  }

  function drawRetroSphere({ centerX, retroFill, retroGrid }) {
    const x0 = centerX / retroPixel;
    const y0 = centerY / retroPixel;
    const r = radius / retroPixel;
    const innerRadiusSquared = ((radius - 5) / retroPixel) ** 2;
    function distanceSquared(x, y) {
      return (x + 0.5 - x0) ** 2 + (y + 0.5 - y0) ** 2;
    }
    for (let y = Math.floor(y0 - r); y < y0 + r; y += 1) {
      for (let x = Math.floor(x0 - r); x < x0 + r; x += 1) {
        const distance = distanceSquared(x, y);
        if (distance <= r * r) {
          writePixel(retroBackdrop, x, y, distance < innerRadiusSquared ? retroFill : retroOutline);
        }
      }
    }
    visitGridSegments(centerX, (a, b) => {
      visitLinePixels(a, b, (x, y) => {
        if (distanceSquared(x, y) < innerRadiusSquared) writePixel(retroBackdrop, x, y, retroGrid);
      });
    });
  }

  function configureCanvas() {
    const scale = Math.max(2, Math.ceil(window.devicePixelRatio || 1));
    canvas.width = retro ? retroWidth : width * scale;
    canvas.height = retro ? retroHeight : height * scale;
    if (retro) {
      if (!retroFrame) {
        retroFrame = context.createImageData(retroWidth, retroHeight);
        retroBackdrop = new Uint8ClampedArray(retroFrame.data.length);
        drawRetroSphere(model);
      }
      return;
    }
    context.setTransform(scale, 0, 0, scale, 0, 0);
    backdrop.width = width * scale;
    backdrop.height = height * scale;
    background.setTransform(scale, 0, 0, scale, 0, 0);
    drawSphereGrid(model);
  }

  function chordColor(weight, dashed, ink) {
    const opacity = dashed ? 0.52 * (1 - weight) : 0.95 * weight;
    return `rgba(${ink}, ${opacity})`;
  }

  function drawChord(a, b, dashed, ink) {
    const startWeight = frontWeight(a[2]);
    const endWeight = frontWeight(b[2]);
    const invisible = dashed ? 1 : 0;
    if (startWeight === invisible && endWeight === invisible) return;
    if (a[0] === b[0] && a[1] === b[1]) return;
    if (startWeight === endWeight) {
      context.strokeStyle = chordColor(startWeight, dashed, ink);
    } else {
      const fade = context.createLinearGradient(a[0], a[1], b[0], b[1]);
      fade.addColorStop(0, chordColor(startWeight, dashed, ink));
      for (const depth of depthStops) {
        const fraction = (depth - a[2]) / (b[2] - a[2]);
        if (fraction > 0 && fraction < 1) {
          fade.addColorStop(fraction, chordColor(frontWeight(depth), dashed, ink));
        }
      }
      fade.addColorStop(1, chordColor(endWeight, dashed, ink));
      context.strokeStyle = fade;
    }
    stroke(context, [a, b]);
  }

  function drawModel(model, yaw) {
    const points = model.vertices.map(projector(model.centerX, yaw));
    // Keep each dash anchored to its chord so its opacity can change continuously during rotation.
    context.lineCap = "round";
    context.lineWidth = 1.8;
    context.setLineDash([4.0, 5.4]);
    for (const [start, end] of model.edges) drawChord(points[start], points[end], true, "167, 186, 250");
    context.setLineDash([]);
    context.lineWidth = 2.7;
    for (const [start, end] of model.edges) drawChord(points[start], points[end], false, "225, 218, 255");

    for (const [x, y, depth] of points.sort((a, b) => a[2] - b[2])) {
      const weight = frontWeight(depth);
      context.beginPath();
      context.arc(x, y, 5 + 0.75 * weight, 0, Math.PI * 2);
      context.fillStyle = `rgb(${234 + 21 * weight}, ${187 + 36 * weight}, ${131 + 33 * weight})`;
      context.fill();
      context.strokeStyle = `rgba(255, 240, 207, ${0.52 + 0.48 * weight})`;
      context.lineWidth = 1;
      context.stroke();
    }
  }

  function drawRetroModel(pixels, model, yaw) {
    const points = model.vertices.map(projector(model.centerX, yaw));

    // Paint back edges first so a front edge always wins at a crossing.
    for (const solidPass of [false, true]) {
      for (const [start, end] of model.edges) {
        const a = points[start];
        const b = points[end];
        const nearVertical = Math.abs(b[1] - a[1]) > Math.abs(b[0] - a[0]);
        visitLinePixels(a, b, (x, y, t, distance) => {
          const weight = frontWeight(a[2] + t * (b[2] - a[2]));
          const band = Math.min(3, Math.floor(weight * 4));
          const solid = band >= 2;
          if (solid === solidPass && (solid || distance % 20 < 8)) {
            const color = model.retroEdges[band];
            writePixel(pixels, x, y, color);
            if (solid) writePixel(pixels, x + Number(nearVertical), y + Number(!nearVertical), color);
          }
        });
      }
    }

    for (const [x, y, depth] of points.sort((a, b) => a[2] - b[2])) {
      const column = Math.floor(x / retroPixel);
      const row = Math.floor(y / retroPixel);
      const color = depth >= 0 ? retroNearPoint : retroFarPoint;
      for (let dy = -2; dy <= 2; dy += 1) {
        for (let dx = -2; dx <= 2; dx += 1) {
          const distance = dx * dx + dy * dy;
          if (distance <= 5) writePixel(pixels, column + dx, row + dy, distance <= 2 ? color : retroOutline);
        }
      }
    }
  }

  function paint() {
    const yaw = Number(rotation.value) * Math.PI / 180;
    get("configuration-angle-value").value = rotation.value + "°";
    if (retro) {
      retroFrame.data.set(retroBackdrop);
      drawRetroModel(retroFrame.data, model, yaw);
      context.putImageData(retroFrame, 0, 0);
      return;
    }
    context.clearRect(0, 0, width, height);
    context.drawImage(backdrop, 0, 0, width, height);
    drawModel(model, yaw);
  }

  function syncCoupling() {
    if (lock !== "pyramid") return;
    const top = aSlider.getBoundingClientRect();
    const bottom = bSlider.getBoundingClientRect();
    const box = parameters.getBoundingClientRect();
    const thumb = parseFloat(getComputedStyle(aSlider).getPropertyValue("--depth-thumb"));
    const x = top.left - box.left + thumb / 2 + 2 * a * (top.width - thumb);
    coupling.style.left = x + "px";
    coupling.style.top = top.top - box.top + top.height / 2 + "px";
    coupling.style.height = bottom.top + bottom.height / 2 - top.top - top.height / 2 + "px";
  }

  function syncDepth() {
    demo.dataset.lock = lock;
    aSlider.disabled = bSlider.disabled = lock === "tbp";
    tbp.setAttribute("aria-pressed", String(lock === "tbp"));
    pyramid.setAttribute("aria-pressed", String(lock === "pyramid"));
    aSlider.value = a;
    bSlider.value = b;
    get("configuration-a-value").value = a.toFixed(3);
    get("configuration-b-value").value = b.toFixed(3);
    syncCoupling();
    updateModel();
    paint();
  }

  function toggleLock(preset) {
    lock = lock === preset ? "free" : preset;
    if (lock === "tbp") {
      a = 0;
      b = 0.5;
    } else if (lock === "pyramid") {
      a = b = Math.round((a + b) * 500) / 1000;
    }
    syncDepth();
  }

  aSlider.addEventListener("input", () => {
    if (lock === "tbp") return;
    a = Number(aSlider.value);
    if (lock === "pyramid") b = a;
    syncDepth();
  });
  bSlider.addEventListener("input", () => {
    if (lock === "tbp") return;
    b = Number(bSlider.value);
    if (lock === "pyramid") a = b;
    syncDepth();
  });
  rotation.addEventListener("input", paint);
  tbp.addEventListener("click", () => toggleLock("tbp"));
  pyramid.addEventListener("click", () => toggleLock("pyramid"));
  document.addEventListener("dashboard-theme-change", () => {
    retro = document.documentElement.dataset.theme === "schwartz";
    configureCanvas();
    paint();
  });
  if ("ResizeObserver" in window) new ResizeObserver(syncCoupling).observe(parameters);
  configureCanvas();
  syncDepth();
}

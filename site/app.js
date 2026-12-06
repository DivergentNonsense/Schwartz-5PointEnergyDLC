"use strict";

const DATA = window.MONOTONE_PROGRESS ?? { groups: [], tasks: [], replay: {} };
const TASKS = DATA.tasks;
const GROUPS = new Map(DATA.groups.map((group) => [group.id, group.title]));
const LOOKUP = new Map(TASKS.map((task) => [task.id, task]));
const PAGE_SIZE = 12;
const STATES = {
  complete: "证明通过验收",
  conditional: "条件证明",
  partial: "部分完成",
  claimed: "已认领",
  statement: "题面已审定",
  blocked: "题面待定",
  pending: "待交付",
};
const dateFormat = new Intl.DateTimeFormat("zh-CN", {
  timeZone: "Asia/Shanghai", dateStyle: "medium", timeStyle: "short",
});
const numberFormat = new Intl.NumberFormat("zh-CN");
const fmt = (value) => Number.isFinite(value) ? numberFormat.format(value) : "—";
const get = (id) => document.getElementById(id);

function element(tag, className, value) {
  const node = document.createElement(tag);
  if (className) node.className = className;
  if (value !== undefined) node.textContent = value;
  return node;
}

function projectLink(path, label, className) {
  const name = typeof path === "string" ? path.replaceAll("\\", "/") : "";
  const components = name.split("/");
  if (!components.every((part) => part && part !== "." && part !== ".." && !part.includes(":"))) {
    return element("span", className, label);
  }
  const link = element("a", className, label);
  link.href = (DATA.sourceBase ?? "../") + components.map(encodeURIComponent).join("/");
  return link;
}

function leanPath(task) {
  if (task.module?.endsWith(".lean")) return task.module;
  return task.module ? task.module.replaceAll(".", "/") + ".lean" : "";
}

function issueLink(task) {
  const link = element("a", "text-link", "认领 Issue #" + task.issue);
  link.href = task.issueUrl;
  return link;
}

function claimLink(task) {
  const link = element("a", "text-link", "@" + task.claimedBy);
  link.href = task.claimUrl;
  return link;
}

function badge(task) {
  return element("span", "tag " + (STATES[task.status] ? task.status : "pending"), STATES[task.status] ?? STATES.pending);
}

function setupTheme() {
  const button = get("theme-switch");
  const label = get("theme-switch-label");
  const root = document.documentElement;
  function apply(retro) {
    root.dataset.theme = retro ? "schwartz" : "standard";
    label.textContent = retro ? "离开结界" : "结界展开";
    button.setAttribute("aria-pressed", String(retro));
    document.dispatchEvent(new Event("dashboard-theme-change"));
  }
  const key = "five-point-monotone-theme";
  let retro = false;
  try { retro = localStorage.getItem(key) === "schwartz"; }
  catch { /* Theme choice can stay in memory for this page. */ }
  apply(retro);
  button.hidden = false;
  button.addEventListener("click", () => {
    retro = !retro;
    apply(retro);
    try { localStorage.setItem(key, root.dataset.theme); }
    catch { /* Theme choice can stay in memory for this page. */ }
  });
}

function numberMonster(value, className) {
  if (value < 1 || value > 100) return null;
  const art = element("span", "number-monster " + className);
  art.setAttribute("aria-hidden", "true");
  art.style.backgroundPosition = `${((value - 1) % 10) * 100 / 9}% ${Math.floor((value - 1) / 10) * 100 / 9}%`;
  return art;
}

function renderStats() {
  const complete = TASKS.filter((task) => task.status === "complete").length;
  const cards = [
    ["已验收", complete, "complete"],
    ["总任务", TASKS.length, ""],
  ];
  get("stats").replaceChildren(...cards.map(([title, value, tone]) => {
    const card = element("div", "stat");
    const figure = element("div", "stat-figure");
    const art = numberMonster(value, "stat-monster") ?? element("span", "stat-monster blank");
    art.setAttribute("aria-hidden", "true");
    figure.append(element("strong", "stat-value " + tone, value), art);
    card.append(element("span", "stat-name", title), figure);
    return card;
  }));
}

function setupTasks(initiallyFocused) {
  const group = get("group-filter");
  const status = get("status-filter");
  const search = get("task-search");
  const tbody = get("task-rows");
  const count = get("task-count");
  const pagination = get("pagination");
  let page = 0;
  for (const [value, label] of GROUPS) group.append(new Option(label, value));
  for (const state of new Set(TASKS.map((task) => task.status))) {
    const label = STATES[state];
    if (label) status.append(new Option(label, state));
  }

  function render() {
    const q = search.value.trim().toLocaleLowerCase("zh-CN");
    const rows = TASKS.filter((task) =>
      (!group.value || task.group === group.value) && (!status.value || task.status === status.value) &&
      (!q || [task.id, task.title, task.statement].join(" ").toLocaleLowerCase("zh-CN").includes(q)));
    const pageCount = Math.max(1, Math.ceil(rows.length / PAGE_SIZE));
    page = Math.min(page, pageCount - 1);
    get("clear-filters").hidden = !q && !group.value && !status.value;
    count.textContent = "共 " + fmt(rows.length) + " 项任务";
    pagination.hidden = pageCount < 2;
    get("prev-page").disabled = page === 0;
    get("next-page").disabled = page === pageCount - 1;
    get("page-label").textContent = (page + 1) + " / " + pageCount;
    tbody.replaceChildren();
    for (const task of rows.slice(page * PAGE_SIZE, (page + 1) * PAGE_SIZE)) {
      const row = element("tr");
      const title = element("td");
      title.append(projectLink(task.card, task.title, "task-card-link"));
      if (task.issueUrl) title.append(document.createTextNode(" · "), issueLink(task));
      if (task.claimUrl) title.append(document.createTextNode(" · "), claimLink(task));
      if (task.statement) title.append(projectLink(leanPath(task), task.statement, "lean-link"));
      if (Number.isFinite(task.numeric?.witnesses) && Number.isFinite(task.numeric?.claims)) {
        title.append(element("span", "task-numeric-note", fmt(task.numeric.witnesses) + " 份见证 · " + fmt(task.numeric.claims) + " 条弦序"));
      }
      const state = element("td");
      state.append(badge(task));
      const deps = element("td", "table-deps");
      for (const key of task.deps ?? []) {
        const a = element("a", undefined, key);
        a.href = "#route-" + key;
        a.addEventListener("click", (event) => {
          event.preventDefault();
          initiallyFocused(key, true);
        });
        deps.append(a);
      }
      if (!deps.childElementCount) deps.textContent = "—";
      row.append(element("td", undefined, task.id), title, state, deps);
      tbody.append(row);
    }
    if (!rows.length) {
      const row = element("tr");
      const cell = element("td", "empty", TASKS.length ? "这组筛选条件下没有任务。" : "任务登记表尚无题面。");
      cell.colSpan = 4;
      row.append(cell);
      tbody.append(row);
    }
  }
  function reset() { page = 0; render(); }
  search.addEventListener("input", reset);
  group.addEventListener("change", reset);
  status.addEventListener("change", reset);
  get("clear-filters").addEventListener("click", () => {
    group.value = status.value = search.value = "";
    reset();
    search.focus();
  });
  get("prev-page").addEventListener("click", () => { page -= 1; render(); });
  get("next-page").addEventListener("click", () => { page += 1; render(); });
  render();
  return (groupId) => {
    group.value = groupId;
    search.value = status.value = "";
    reset();
    window.location.hash = "tasks";
  };
}

function renderGroups(filter) {
  const rows = Array.from(GROUPS, ([key, title]) => {
    const tasks = TASKS.filter((task) => task.group === key);
    const proved = tasks.filter((task) => task.status === "complete").length;
    const conditional = tasks.filter((task) => task.status === "conditional").length;
    const draft = tasks.filter((task) => ["blocked", "pending"].includes(task.status)).length;
    const stated = tasks.length - proved - conditional - draft;
    const button = element("button", "group-row");
    button.type = "button";
    const label = element("span", "group-title");
    label.append(element("span", "group-id", key), element("span", undefined, title));
    const bar = element("span", "bar");
    bar.setAttribute("aria-hidden", "true");
    for (const [style, width] of [["complete", proved], ["conditional", conditional], ["statement", stated], ["pending", draft]]) {
      const item = element("span", style);
      item.style.flexGrow = width;
      bar.append(item);
    }
    const caption = element("span", "group-count");
    caption.append(element("strong", undefined, proved + " / " + tasks.length), document.createTextNode(" 证明已验收"));
    button.append(label, bar, caption);
    button.addEventListener("click", () => filter(key));
    return button;
  });
  get("group-rows").replaceChildren(...rows);
}

function setupDependencies() {
  const container = get("dependency-route");
  const nodes = new Map();
  const groups = [];
  const internalPaths = [];
  let current = "";
  const order = ["F", "G", "RZ", "B", "M"];
  const svg = (tag, attrs = {}) => {
    const node = document.createElementNS("http://www.w3.org/2000/svg", tag);
    for (const [name, value] of Object.entries(attrs)) node.setAttribute(name, value);
    return node;
  };

  function groupTasks(key) {
    const entries = [];
    const done = new Set();
    function visit(task) {
      if (done.has(task.id)) return;
      done.add(task.id);
      for (const dep of task.deps) {
        const prerequisite = LOOKUP.get(dep);
        if (prerequisite?.group === key) visit(prerequisite);
      }
      entries.push(task);
    }
    for (const task of TASKS) if (task.group === key) visit(task);
    return entries;
  }

  function buildGroup(key, entries) {
    const section = element("section", "roadmap-group");
    section.id = "roadmap-group-" + key;
    const h = element("h3", "roadmap-group-title");
    h.append(element("span", "group-id", key), document.createTextNode(GROUPS.get(key)),
      element("span", "roadmap-group-count", entries.length + " 项"));
    section.append(h);
    const plane = element("div", "route-plane");
    const list = element("div", "route-stack");
    const arrows = svg("svg", { class: "route-edges", "aria-hidden": "true" });
    const defs = svg("defs");
    for (const tone of ["base", "active"]) {
      const marker = svg("marker", { id: `route-tip-${key}-${tone}`, markerWidth: 7, markerHeight: 8,
        markerUnits: "userSpaceOnUse", refX: 6, refY: 4, orient: "auto" });
      marker.append(svg("path", { d: "M 0 0 L 7 4 L 0 8 Z", class: "route-tip " + tone }));
      defs.append(marker);
    }
    arrows.append(defs);
    plane.append(list, arrows);
    section.append(plane);

    const levels = new Map();
    const layers = [];
    const edges = [];
    for (const task of entries) {
      const parents = task.deps.filter((id) => levels.has(id));
      const level = parents.length ? 1 + Math.max(...parents.map((id) => levels.get(id))) : 0;
      levels.set(task.id, level);
      if (!layers[level]) {
        layers[level] = element("ol", "route-level");
        list.append(layers[level]);
      }
      for (const from of parents) {
        const path = svg("path", { class: "route-edge", "data-from": from, "data-to": task.id, "marker-end": `url(#route-tip-${key}-base)` });
        edges.push({ from, to: task.id, path });
        arrows.append(path);
      }

      const row = element("li", "route-row");
      const button = element("button", "roadmap-module " + task.status);
      button.type = "button";
      button.id = "route-" + task.id;
      button.setAttribute("aria-expanded", "false");
      button.setAttribute("aria-controls", "route-detail-" + task.id);
      button.append(element("span", "roadmap-code", task.id),
        element("span", "roadmap-module-title", task.title), badge(task));
      const detail = element("div", "route-detail");
      detail.id = "route-detail-" + task.id;
      detail.hidden = true;
      button.addEventListener("click", () => focus(current === task.id ? "" : task.id));
      row.append(button, detail);
      layers[level].append(row);
      nodes.set(task.id, { button, detail });
    }
    internalPaths.push(...edges.map((edge) => ({ ...edge, key, arrows })));
    groups.push({ plane, list, entries, edges });
    return section;
  }

  const groupSections = new Map();
  for (const key of order) {
    const entries = groupTasks(key);
    if (!entries.length) continue;
    groupSections.set(key, buildGroup(key, entries));
  }

  function down() {
    const arrow = element("div", "roadmap-down");
    arrow.setAttribute("aria-hidden", "true");
    return arrow;
  }
  const left = element("div", "roadmap-branch");
  const right = element("div", "roadmap-branch");
  const branches = element("div", "roadmap-branches");
  if (groupSections.has("G")) left.append(groupSections.get("G"));
  const foundation = groupSections.get("F");
  const riesz = groupSections.get("RZ");
  if (foundation) container.append(foundation);
  if (riesz) {
    const fork = svg("svg", { class: "roadmap-fork", viewBox: "0 0 1000 56", preserveAspectRatio: "none", "aria-hidden": "true" });
    fork.append(svg("path", { d: "M500 1V20H250V47M500 20H750V47" }),
      svg("polygon", { points: "242,44 258,44 250,55" }),
      svg("polygon", { points: "742,44 758,44 750,55" }));
    if (foundation) container.append(fork);
    right.append(riesz);
  } else if (foundation) container.append(down());
  if (left.childElementCount) branches.append(left);
  if (right.childElementCount) branches.append(right);
  if (branches.childElementCount) container.append(branches);
  const orders = groupSections.get("B");
  const main = groupSections.get("M");
  if (orders) {
    if (left.childElementCount) {
      const bent = svg("svg", { class: "roadmap-fork roadmap-bend", viewBox: "0 0 1000 56",
        preserveAspectRatio: "none", "aria-hidden": "true" });
      bent.append(svg("path", { d: "M250 1V21H500V47" }),
        svg("polygon", { points: "492,44 508,44 500,55" }));
      container.append(bent);
    }
    container.append(orders);
  }
  if (main) {
    if (orders) container.append(down());
    container.append(main);
  }

  function roundedRoute(points) {
    const distinct = points.filter(([x, y], i) => i === 0 || x !== points[i - 1][0] || y !== points[i - 1][1]);
    const [start, ...rest] = distinct;
    const end = rest.pop();
    let route = `M ${start.join(" ")}`;
    for (const [i, point] of rest.entries()) {
      const previous = i === 0 ? start : rest[i - 1];
      const next = rest[i + 1] ?? end;
      const a = Math.hypot(previous[0] - point[0], previous[1] - point[1]);
      const b = Math.hypot(next[0] - point[0], next[1] - point[1]);
      const radius = Math.min(7, a / 2, b / 2);
      const inset = (toward, length) => point.map((value, axis) => value + (toward[axis] - value) * radius / length);
      route += ` L ${inset(previous, a).join(" ")} Q ${point.join(" ")} ${inset(next, b).join(" ")}`;
    }
    return route + ` L ${end.join(" ")}`;
  }

  function drawEdges() {
    for (const { plane, list, entries, edges } of groups) {
      const bounds = plane.getBoundingClientRect();
      const cards = new Map(entries.map(({ id }) => [id, nodes.get(id).button.getBoundingClientRect()]));
      const occupied = [...cards.values(), ...list.querySelectorAll(".route-detail:not([hidden])")]
        .map((item) => item instanceof Element ? item.getBoundingClientRect() : item);
      for (const { from, to, path } of edges) {
        const a = cards.get(from);
        const b = cards.get(to);
        const x1 = a.left + a.width / 2 - bounds.left;
        const x2 = b.left + b.width / 2 - bounds.left;
        const y1 = a.bottom - bounds.top + 1;
        const y2 = b.top - bounds.top - 2;
        const gap = Math.min(16, (y2 - y1) / 2);
        const between = occupied.filter((rect) => rect.bottom > a.bottom + gap && rect.top < b.top - gap);
        path.classList.toggle("long", between.length > 0);
        if (!between.length) {
          path.setAttribute("d", Math.abs(x2 - x1) < 9
            ? `M ${x1} ${y1} C ${x1} ${y1 + gap} ${x2} ${y2 - gap} ${x2} ${y2}`
            : roundedRoute([[x1, y1], [x1, y1 + gap], [x2, y1 + gap], [x2, y2]]));
          continue;
        }
        const corridors = [bounds.width / 2, (x1 + x2) / 2, 5, bounds.width - 5];
        for (const rect of between) corridors.push(rect.left - bounds.left - 5, rect.right - bounds.left + 5);
        const near = (x) => Math.abs(x - x1) + Math.abs(x - x2);
        const lane = corridors.filter((x) => x >= 3 && x <= bounds.width - 3 &&
          between.every((rect) => x < rect.left - bounds.left - 2 || x > rect.right - bounds.left + 2))
          .sort((p, q) => near(p) - near(q))[0] ?? 5;
        // Let a nearby corridor meet the card directly, without a tiny lateral jog.
        const startX = Math.abs(lane - x1) <= 14 ? lane : x1;
        const endX = Math.abs(lane - x2) <= 14 ? lane : x2;
        path.setAttribute("d", roundedRoute([[startX, y1], [startX, y1 + gap], [lane, y1 + gap],
          [lane, y2 - gap], [endX, y2 - gap], [endX, y2]]));
      }
    }
  }

  function relation(title, ids) {
    const row = element("div", "route-relation");
    row.append(element("span", "route-relation-label", title));
    const chips = element("div", "dependency-chips");
    for (const id of ids) {
      const link = element("a", "dependency-chip", id);
      link.href = "#route-" + id;
      link.title = LOOKUP.get(id).title;
      link.addEventListener("click", (event) => {
        event.preventDefault();
        focus(id, true);
      });
      chips.append(link);
    }
    if (!ids.length) chips.append(element("span", "route-no-relation", "无"));
    row.append(chips);
    return row;
  }

  function focus(key, jump = false) {
    if (key && !nodes.has(key)) return;
    if (current) {
      const previous = nodes.get(current);
      previous.detail.hidden = true;
      previous.button.setAttribute("aria-expanded", "false");
    }
    current = key;
    if (key) {
      const task = LOOKUP.get(key);
      const { button, detail } = nodes.get(key);
      const users = TASKS.filter((entry) => entry.deps.includes(key)).map((entry) => entry.id);
      const links = element("div", "route-detail-links");
      links.append(projectLink(task.card, "打开任务卡", "text-link"),
        projectLink(leanPath(task), "打开 Lean 题面", "text-link"));
      if (task.issueUrl) links.append(issueLink(task));
      if (task.claimUrl) links.append(claimLink(task));
      detail.replaceChildren(relation("直接前置", task.deps), relation("直接使用", users), links);
      detail.hidden = false;
      button.setAttribute("aria-expanded", "true");
      if (jump) {
        button.scrollIntoView({ block: "center" });
        button.focus({ preventScroll: true });
      }
    }
    for (const { path, from, to, key: groupKey, arrows } of internalPaths) {
      const active = from === key || to === key;
      path.classList.toggle("active", active);
      path.setAttribute("marker-end", `url(#route-tip-${groupKey}-${active ? "active" : "base"})`);
      if (active) arrows.append(path);
    }
    drawEdges();
  }

  if ("ResizeObserver" in window) {
    const observer = new ResizeObserver(drawEdges);
    for (const { plane } of groups) observer.observe(plane);
  }
  drawEdges();
  return focus;
}

function renderContributors() {
  const rows = get("leaderboard-rows");
  rows.replaceChildren();
  const contributors = [...(DATA.contributors ?? [])]
    .sort((a, b) => b.leanLines - a.leanLines || a.login.localeCompare(b.login));
  if (!contributors.length) {
    const row = element("tr");
    const cell = element("td", "empty", "暂无贡献人员记录。");
    cell.colSpan = 3;
    row.append(cell);
    rows.append(row);
    return;
  }
  let rank = 0;
  for (const [index, person] of contributors.entries()) {
    if (person.leanLines !== contributors[index - 1]?.leanLines) rank = index + 1;
    const row = element("tr");
    const place = element("td");
    const badge = element("span", "rank-badge");
    badge.append(element("strong", "rank-number", rank));
    const art = numberMonster(rank, "rank-monster");
    if (art) badge.append(art);
    place.append(badge);
    const name = element("th");
    name.scope = "row";
    const profile = element("a", "contributor-profile");
    profile.href = person.profileUrl?.startsWith("https://") ? person.profileUrl : "https://github.com/" + encodeURIComponent(person.login);
    const avatar = element("span", "contributor-avatar", person.login.slice(0, 2).toUpperCase());
    avatar.setAttribute("aria-hidden", "true");
    if (person.avatarUrl?.startsWith("https://")) {
      const image = document.createElement("img");
      image.alt = "";
      image.loading = "lazy";
      image.addEventListener("error", () => image.remove(), { once: true });
      image.src = person.avatarUrl;
      avatar.append(image);
    }
    const label = element("span", "contributor-label");
    label.append(element("span", "contributor-name", person.login));
    if (person.isHost) label.append(element("span", "contributor-host", "主持人"));
    profile.append(avatar, label);
    name.append(profile);
    row.append(place, name, element("td", "lean-line-count", person.leanLines));
    rows.append(row);
  }
}

function navigation() {
  const links = document.querySelectorAll(".section-nav a");
  function sync() {
    const hash = window.location.hash;
    const active = hash.startsWith("#roadmap-group-") || hash.startsWith("#route-") ? "#dependencies" : hash || "#overview";
    for (const link of links) {
      const current = link.hash === active;
      link.classList.toggle("current", current);
      if (current) link.setAttribute("aria-current", "location");
      else link.removeAttribute("aria-current");
    }
  }
  window.addEventListener("hashchange", sync);
  sync();
}

const stamp = DATA.stamp ? new Date(DATA.stamp) : null;
get("snapshot-date").textContent = stamp && !Number.isNaN(stamp.valueOf()) ? dateFormat.format(stamp) + " · 北京时间" : "";
if (Number.isFinite(DATA.sourceCount)) {
  get("task-index-note").textContent = fmt(TASKS.length) + " 张任务卡覆盖自包含说明中的 " +
    fmt(DATA.sourceCount) + " 个证明节。";
}
setupTheme();
drawConfigurations();
renderStats();
const focusDependency = setupDependencies();
const filterToGroup = setupTasks(focusDependency);
renderGroups(filterToGroup);
renderContributors();
navigation();


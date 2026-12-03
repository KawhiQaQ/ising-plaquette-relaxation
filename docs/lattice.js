"use strict";

const canvas = document.querySelector("#lattice");
const caption = document.querySelector("#configuration");
const buttons = document.querySelectorAll("[data-exchanged]");
const columns = 4;
const rows = 3;
const side = 62;
const position = (column, row) => [94 + 165 * column, 43 + 122 * row];

function render(exchanged) {
  const context = canvas.getContext("2d");
  if (!context) return;
  const scale = Math.max(1, window.devicePixelRatio || 1);
  canvas.width = 760 * scale;
  canvas.height = 400 * scale;
  context.scale(scale, scale);
  const group = document.querySelector(".switch");
  group.hidden = false;

  function bond(x, y, x2, y2, kind) {
    context.strokeStyle = {positive: "#245752", negative: "#ac4429", weak: "#798b86"}[kind];
    context.lineWidth = kind === "weak" ? 2.4 : 5;
    context.setLineDash({positive: [], negative: [11, 7], weak: [3, 7]}[kind]);
    context.beginPath();
    context.moveTo(x, y);
    context.lineTo(x2, y2);
    context.stroke();
  }

  for (let row = 0; row < rows; row++) {
    for (let col = 0; col < columns; col++) {
      const [x,y] = position(col,row);
      if (col + 1 < columns) {
        const [nextX] = position(col + 1, row);
        for (const dy of [0, side]) bond(x + side, y + dy, nextX, y + dy, "weak");
      }
      if (row + 1 < rows) {
        const [,nextY] = position(col, row + 1);
        for (const dx of [0, side]) bond(x + dx, y + side, x + dx, nextY, "weak");
      }
    }
  }

  for (let row = 0; row < rows; row++) {
    for (let col = 0; col < columns; col++) {
      const [x,y] = position(col,row);
      const first = exchanged && row === 1 && col === 1;
      const second = exchanged && row === 1 && col === 2;
      if (first || second) {
        context.fillStyle = "#f5d9ad";
        context.fillRect(x - 10, y - 10, side + 20, side + 20);
      }
      bond(x, y, x + side, y, first ? "positive" : "negative");
      bond(x, y + side, x + side, y + side, second ? "negative" : "positive");
      for (const dx of [0,side]) bond(x + dx, y, x + dx, y + side, "positive");
      for (const dx of [0,side]) {
        for (const dy of [0,side]) {
          context.beginPath();
          context.arc(x + dx, y + dy, 5.2, 0, 2 * Math.PI);
          context.fillStyle = "#172d37";
          context.fill();
        }
      }
    }
  }
  caption.textContent = exchanged
    ? "The two highlighted squares have zero and two negative bonds. The exchange preserves the total count of each sign."
    : "Each square has one negative bond. All twelve squares in this patch are frustrated.";
  canvas.setAttribute("aria-label", caption.textContent);
  for (const button of buttons) {
    button.setAttribute("aria-pressed", String((button.dataset.exchanged === "true") === exchanged));
  }
}
for (const button of buttons) {
  button.addEventListener("click", () => render(button.dataset.exchanged === "true"));
}
render(true);

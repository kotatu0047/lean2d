#!/usr/bin/env node
// gearcad serve のブリッジ。
//
//   node web/gearcad-server.mjs [--port 8787] [--cmd "lake env gearcad serve"]
//
// ブラウザはプロセスを起動できないので、このスクリプトが `gearcad serve` を
// 常駐させ、HTTP の POST /check で仲介する。依存パッケージはなし（Node 標準のみ）。
import { createServer } from "node:http";
import { spawn } from "node:child_process";
import { readFile } from "node:fs/promises";
import { fileURLToPath } from "node:url";
import { dirname, join } from "node:path";

const here = dirname(fileURLToPath(import.meta.url));
const repo = join(here, "..");

function arg(name, dflt) {
  const i = process.argv.indexOf("--" + name);
  return i >= 0 && i + 1 < process.argv.length ? process.argv[i + 1] : dflt;
}

const port = Number(arg("port", 8787));
const cmd = arg("cmd", "lake env gearcad serve").split(/\s+/);

// ---- gearcad serve を常駐させる ----------------------------------------
const child = spawn(cmd[0], cmd.slice(1), { cwd: repo, stdio: ["pipe", "pipe", "inherit"] });
child.on("exit", (code) => {
  console.error(`gearcad serve が終了しました (code ${code})`);
  process.exit(code ?? 1);
});

let buffer = "";
const waiting = [];
let ready = null;
const readyPromise = new Promise((res) => (ready = res));

child.stdout.setEncoding("utf8");
child.stdout.on("data", (chunk) => {
  buffer += chunk;
  let nl;
  while ((nl = buffer.indexOf("\n")) >= 0) {
    const line = buffer.slice(0, nl);
    buffer = buffer.slice(nl + 1);
    if (!line.trim()) continue;
    let msg;
    try {
      msg = JSON.parse(line);
    } catch {
      console.error("JSON を読めません:", line.slice(0, 200));
      continue;
    }
    if (msg.ready !== undefined) {
      ready(msg);
      continue;
    }
    const w = waiting.shift();
    if (w) w(msg);
  }
});

let nextId = 1;
function request(body) {
  return new Promise((res) => {
    waiting.push(res);
    child.stdin.write(JSON.stringify({ id: nextId++, ...body }) + "\n");
  });
}

// 要求は 1 本ずつ（stdio は順番でしか対応づけられない）
let chain = Promise.resolve();
function send(body) {
  const run = chain.then(() => request(body));
  chain = run.catch(() => {});
  return run;
}

// ---- HTTP ---------------------------------------------------------------
const server = createServer(async (req, res) => {
  const send_ = (code, type, body) => {
    res.writeHead(code, { "content-type": type, "cache-control": "no-store" });
    res.end(body);
  };
  if (req.method === "GET" && (req.url === "/" || req.url.startsWith("/?"))) {
    try {
      send_(200, "text/html; charset=utf-8", await readFile(join(here, "gearpad.html")));
    } catch (e) {
      send_(500, "text/plain; charset=utf-8", String(e));
    }
    return;
  }
  if (req.method === "POST" && req.url === "/check") {
    let data = "";
    for await (const c of req) data += c;
    let source = "";
    try {
      source = JSON.parse(data).source ?? "";
    } catch {}
    try {
      const out = await send({ cmd: "check", source });
      send_(200, "application/json; charset=utf-8", JSON.stringify(out));
    } catch (e) {
      send_(500, "application/json; charset=utf-8", JSON.stringify({ ok: false, error: String(e) }));
    }
    return;
  }
  send_(404, "text/plain; charset=utf-8", "not found");
});

const hello = await readyPromise;
if (hello.ok === false) {
  console.error(hello.error);
  process.exit(1);
}
server.listen(port, () => {
  console.log(`gearpad: http://localhost:${port}/`);
});

for (const sig of ["SIGINT", "SIGTERM"]) {
  process.on(sig, () => {
    try {
      child.stdin.write(JSON.stringify({ id: 0, cmd: "shutdown" }) + "\n");
    } catch {}
    process.exit(0);
  });
}

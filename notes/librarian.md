# How to use the Librarian

The Librarian searches the text of William's mathematics books page by page
and returns the book, section, printed page, PDF page and line numbers for
each hit. As of the index built on 14 December 2026 it holds 1,028 books and
356,180 pages. Every tool was run once on 15 December 2026 before this was
written, so the examples are real results.

The Librarian is a server that Claude calls. You ask Claude, and Claude runs
the searches.

## Where it runs

Everything runs on hal5000. The books are the PDFs under
`D:\Readings\Sources`, and the search models run on the RTX 4080. There are
two separate servers over the same index (checked 15 December 2026).

**The one Claude on hal5000 uses.** It has no open socket. The Claude desktop
app starts it and talks to it over the process's standard input and output,
so no other program can connect to it.

- **Started by:** the `librarian` entry in
  `C:\Users\wsoll\AppData\Roaming\Claude\claude_desktop_config.json`.
- **Command:** `F:\repos\librarian\.venv\Scripts\python.exe -m librarian mcp`
- **Start and stop:** with the desktop app. There is no start step.
- **Copies:** two were running, both started by the desktop app. Why there
  are two was not established.
- **Loopback connections:** each copy holds one connection from itself to
  itself on `127.0.0.1`. That is Python's event-loop plumbing, not a
  listener.

**The network service, for other machines.** It does have an open socket.

- **Address:** `https://hal5000.fios-router.home`, with the MCP endpoint at
  `/mcp` and a REST API under `/v1/`.
- **Listener:** Caddy on `192.168.1.243`, port 443. Caddy passes requests to
  a Python backend on `127.0.0.1:8765`.
- **Who can reach it:** the firewall rule `Librarian-LAN-HTTPS` allows only
  clients on `192.168.1.0/24`. There is no router forwarding or public tunnel.
  Programs on hal5000 itself can also reach the backend directly at
  `127.0.0.1:8765`.
- **Tokens:** `docs\windows-services.md` says the service is in LAN-trust
  mode: any device on that subnet may use it without a token, and it is
  read-only. This was not confirmed from another machine. The only check was
  a status request sent from hal5000, which the backend answered.
- **Windows services:** `LibrarianApi` and `LibrarianHttps`, both set to
  start automatically.
- **Setup and client instructions:** `docs\windows-services.md` and
  `docs\network.md` in `F:\repos\librarian`.

## Two ways to ask

**Plain question.** Ask in ordinary words:

```text
Where does Enderton define a function?
Which of my books cover stochastic differential equations on manifolds?
```

**Slash command.** Use these when you want one specific action:

| Command | What it does |
|---|---|
| `/librarian status` | Says whether the server is ready, and how many books and pages are indexed |
| `/librarian search <terms or question>` | Searches the page text |
| `/librarian contents <book>` | Shows a book's chapters and sections with printed pages |
| `/librarian books <subject or author>` | Lists the books under a subject or by an author |
| `/librarian read <book> p. <printed page>` | Shows one page with numbered lines (`PDF <n>` for a PDF page) |

Three more actions have no slash command, so ask for them in words:

- **Books on a topic:** "which books are about Fourier series?" This judges
  each book by its title, contents and preface, not by page text.
- **One book's preface and chapter list:** "show me the profile of Kaplansky."
- **The subject folders:** "list the librarian subjects."

## Narrowing a search

Put filters before the search terms:

```text
/librarian search author:Enderton definition of a function
/librarian search book:Kaplansky chapter:4 open set
/librarian search section:5.3 compactness
```

- **`author:` and `book:`** take part of a name or title.
- **`chapter:` and `section:`** take a number (`5`, `5.4`) or title words
  (`Compactness`). Without a book or author, they match that chapter title in
  every book.
- **Subject:** name a folder in words, for example "in Real Analysis". A name
  includes its subfolders, so "Analysis" covers real, complex, functional and
  metric spaces, but not Numerical Analysis.
- **Exact phrase:** put it in double quotes and say "exact phrase".
  `"totally bounded"` in Metric Spaces returned only pages containing those
  two words together.

## Reading a hit

Each hit gives the title, author, chapter › section, printed page, PDF page,
a line span, a short snippet and a link that opens the PDF at that page.

The snippet is cut short and can be wrong, so Claude reads the page before
saying what a book says. For example, Enderton's text layer shows `xFy` as
`x~ y` on p. 42. If a page came from OCR, Claude says so, because formulas
may contain errors. Kaplansky is an OCR book.

## Citations

Each source is cited on one line:

> *Elements of Set Theory* — Enderton, Functions, p. 42 (PDF 52), lines 54–55 — [open](file:///D:/Readings/Sources/Foundations/Set%20Theory/Elements%20of%20Set%20Theory%20-%20Enderton.pdf#page=52)

## Proofs

If the result you ask about is a theorem you are proving, Claude points to
the page with the proof and gives structural hints only. Ask for the proof if
you want it.

## When something goes wrong

- **"Loading".** After the desktop app starts, the models take a while to
  load. Run `/librarian status` until it says ready, then repeat the search.
- **No hits, and the reply says nothing matched the filters.** The book or
  author name did not match anything. Coddington, for example, is not in the
  index. Check the name with `/librarian books`.
- **"Several books match".** The title fragment was too loose. "Set Theory"
  matches at least fifteen books. Add the author or use a longer piece of the
  title.
- **Misspellings.** The server corrects some and reports which. It fixed
  "continuty" but left "Lipshitz" alone, so check the spelling of names if
  results look thin.
- **Thin results.** Search again with the textbook term: "Lipschitz
  continuity" works better than a description of it.
- **Tools missing altogether.** The server is not connected. Run
  `scripts\install-mcp.ps1` in `F:\repos\librarian`, then restart the Claude
  desktop app.

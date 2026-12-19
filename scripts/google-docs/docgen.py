# -*- coding: utf-8 -*-
"""Appends blocks to the Google Doc "Set Theory Notes" through Docs
batchUpdate requests. The document's named styles already carry the
style guide, so text needs only a named style; tables, code and inline
code are formatted here.

Use:  b = Builder(pos)   pos = index of the final newline of the body,
                         whose paragraph must be empty
      b.h(1, "...")  b.p("...")  b.code("...")  b.table(head, rows, widths)
      b.requests()   -> list of requests: every insert first, then styles
Markup in text: `code`, **bold**, __italic__, ~~bold italic~~.
"""
import json, re

GRID = {"red": 0.604, "green": 0.647, "blue": 0.694}      # 9AA5B1
HEAD_FILL = {"red": 0.82, "green": 0.902, "blue": 0.969}  # D1E6F7
HEAD_TEXT = {"red": 0.122, "green": 0.18, "blue": 0.278}  # 1F2E47
CODE_FILL = {"red": 0.961, "green": 0.965, "blue": 0.973} # F5F6F8
NOTE_FILL = {"red": 0.933, "green": 0.961, "blue": 0.953} # EEF5F3
NOTE_RULE = {"red": 0.231, "green": 0.478, "blue": 0.459} # 3B7A75
AXIOM_FILL = {"red": 0.969, "green": 0.933, "blue": 0.933} # F7EEEE
AXIOM_RULE = {"red": 0.541, "green": 0.294, "blue": 0.294} # 8A4B4B
# formal boxes of the style guide (section 6): role -> fill, rule, label mark
DEF_FILL = {"red": 0.933, "green": 0.957, "blue": 0.984}   # EEF4FB
DEF_RULE = {"red": 0.169, "green": 0.424, "blue": 0.690}   # 2B6CB0
BOXES = {"Axiom": (AXIOM_FILL, AXIOM_RULE, "axiom"),
         "Definition": (DEF_FILL, DEF_RULE, "definition")}
MONO = {"fontFamily": "Roboto Mono", "weight": 400}
TOKEN = re.compile(r"`([^`]+)`|\*\*([^*]+)\*\*|__([^_]+)__|~~([^~]+)~~")


def u16(s):
    return len(s.encode("utf-16-le")) // 2


def parse(s):
    """-> plain text, [(start, end, kind)] in UTF-16 units."""
    out, marks, last = "", [], 0
    for m in TOKEN.finditer(s):
        out += s[last:m.start()]
        kind = ["code", "bold", "italic", "bolditalic"][[i for i in range(4) if m.group(i + 1) is not None][0]]
        inner = m.group(m.lastindex)
        marks.append((u16(out), u16(out) + u16(inner), kind))
        out += inner
        last = m.end()
    return out + s[last:], marks


def pt(x):
    return {"magnitude": x, "unit": "PT"}


class Builder:
    def __init__(self, pos, fresh=True):
        """fresh=False: the last paragraph has text; pos is its newline."""
        self.pos, self.blocks, self.fresh = pos, [], fresh

    def h(self, level, text): self.blocks.append(("h", level, text))
    def p(self, text): self.blocks.append(("p", 0, text))
    def code(self, src): self.blocks.append(("code", src.strip("\n")))
    def table(self, head, rows, widths): self.blocks.append(("table", head, rows, widths))
    def note(self, topic, text): self.blocks.append(("note", topic, text))
    def box(self, role, title, text):
        """A formal box: bold label line "Role — Title", then the statement (lines split by \\n)."""
        self.blocks.append(("box", role, title, text))

    def requests(self):
        ins, sty, space = [], [], []
        pos, blocks = self.pos, self.blocks
        after_table = False
        if not self.fresh:
            ins.append({"insertText": {"location": {"index": pos}, "text": "\n"}})
            ins.append({"updateParagraphStyle": {"range": {"startIndex": pos + 1, "endIndex": pos + 2},
                        "paragraphStyle": {}, "fields": "spaceAbove,spaceBelow"}})
            pos += 1
        for k, blk in enumerate(blocks):
            nxt = blocks[k + 1][0] if k + 1 < len(blocks) else None
            if blk[0] in ("h", "p"):
                plain, marks = parse(blk[2])
                n = u16(plain)
                bare = nxt in ("code", "table", "note", "box", None)
                ins.append({"insertText": {"location": {"index": pos}, "text": plain + ("" if bare else "\n")}})
                rng = {"startIndex": pos, "endIndex": pos + n + 1}
                if blk[0] == "h":
                    sty.append({"updateParagraphStyle": {"range": rng, "paragraphStyle":
                                {"namedStyleType": "HEADING_%d" % blk[1]}, "fields": "namedStyleType"}})
                else:
                    ps, f = {}, []
                    if after_table: ps["spaceAbove"] = pt(6); f.append("spaceAbove")
                    if nxt in ("code", "table", "note", "box"): ps["spaceBelow"] = pt(4); f.append("spaceBelow")
                    if f:
                        space.append({"updateParagraphStyle": {"range": rng, "paragraphStyle": ps, "fields": ",".join(f)}})
                self._marks(sty, pos, marks)
                pos += n + (0 if bare else 1)
                after_table = False
                continue
            assert k > 0, "a table needs something before it"
            is_box = blk[0] == "box"
            is_note = blk[0] == "note" or is_box
            fill, rule, lmark = BOXES[blk[1]] if is_box else (NOTE_FILL, NOTE_RULE, "label")
            if blocks[k - 1][0] not in ("h", "p"):
                # table after table: Docs puts an empty paragraph between; make it a thin spacer
                sp = {"startIndex": pos, "endIndex": pos + 1}
                sty.append({"updateTextStyle": {"range": sp, "textStyle": {"fontSize": pt(4)}, "fields": "fontSize"}})
                space.append({"updateParagraphStyle": {"range": sp, "paragraphStyle":
                              {"spaceAbove": pt(0), "spaceBelow": pt(0), "lineSpacing": 100},
                              "fields": "spaceAbove,spaceBelow,lineSpacing"}})
            if is_note:
                label = "%s %s" % (blk[1], blk[2]) if is_box else "Lean note — %s." % blk[1]
                plain, marks = parse(blk[3] if is_box else blk[2])
                off = u16(label) + 1
                marks = [(0, u16(label), lmark)] + [(a + off, b + off, kd) for a, b, kd in marks]
                cells, R, C, is_code = [[(label + ("\n" if is_box else " ") + plain, marks)]], 1, 1, False
            elif blk[0] == "code":
                for ln in blk[1].split("\n"):
                    assert len(ln) <= 74, "code line too long: " + ln
                cells, R, C, is_code = [[(blk[1], [])]], 1, 1, True
            else:
                cells = [[parse(c) for c in row] for row in [blk[1]] + blk[2]]
                R, C, is_code = len(cells), len(blk[1]), False
            i = pos
            ins.append({"insertTable": {"rows": R, "columns": C, "location": {"index": i}}})
            flat = [(r, c) for r in range(R) for c in range(C)]
            for r, c in reversed(flat):
                if cells[r][c][0]:
                    ins.append({"insertText": {"location": {"index": i + 4 + r * (2 * C + 1) + 2 * c},
                                               "text": cells[r][c][0]}})
            ts, shift, start = i + 1, 0, {}
            for r, c in flat:
                start[(r, c)] = i + 4 + r * (2 * C + 1) + 2 * c + shift
                shift += u16(cells[r][c][0])
            first = start[(0, 0)]
            last = start[flat[-1]] + u16(cells[-1][-1][0]) + 1
            loc = {"index": ts}
            border = {"color": {"color": {"rgbColor": GRID}}, "width": pt(0.75), "dashStyle": "SOLID"}
            cs = {"borderTop": border, "borderBottom": border, "borderLeft": border, "borderRight": border,
                  "paddingTop": pt(4 if is_code else 3), "paddingBottom": pt(4 if is_code else 3),
                  "paddingLeft": pt(6 if is_code else 5), "paddingRight": pt(6 if is_code else 5)}
            if is_code:
                cs["backgroundColor"] = {"color": {"rgbColor": CODE_FILL}}
            if is_note:
                hide = {"color": {"color": {"rgbColor": fill}}, "width": pt(0), "dashStyle": "SOLID"}
                cs = {"borderTop": hide, "borderBottom": hide, "borderRight": hide,
                      "borderLeft": {"color": {"color": {"rgbColor": rule}}, "width": pt(2.25), "dashStyle": "SOLID"},
                      "paddingTop": pt(5), "paddingBottom": pt(5), "paddingLeft": pt(8), "paddingRight": pt(8),
                      "backgroundColor": {"color": {"rgbColor": fill}}}
            sty.append({"updateTableCellStyle": {"tableStartLocation": loc, "tableCellStyle": cs,
                                                 "fields": ",".join(cs)}})
            sty.append({"updateTableRowStyle": {"tableStartLocation": loc, "tableRowStyle": {"preventOverflow": True},
                                                "fields": "preventOverflow"}})
            body = {"startIndex": first, "endIndex": last}
            if is_note:
                sty.append({"updateParagraphStyle": {"range": body, "paragraphStyle":
                            {"spaceBelow": pt(3 if is_box else 0)}, "fields": "spaceBelow"}})
                if is_box:
                    tail = first + u16(cells[0][0][0].rsplit("\n", 1)[0]) + 1
                    sty.append({"updateParagraphStyle": {"range": {"startIndex": tail, "endIndex": last},
                                "paragraphStyle": {"spaceBelow": pt(0)}, "fields": "spaceBelow"}})
                self._marks(sty, first, cells[0][0][1])
            elif is_code:
                sty.append({"updateTextStyle": {"range": body, "textStyle": {"weightedFontFamily": MONO},
                                                "fields": "weightedFontFamily"}})
                sty.append({"updateParagraphStyle": {"range": body, "paragraphStyle":
                            {"spaceBelow": pt(0), "lineSpacing": 100}, "fields": "spaceBelow,lineSpacing"}})
            else:
                sty.append({"updateTableCellStyle": {"tableRange": {"tableCellLocation":
                            {"tableStartLocation": loc, "rowIndex": 0, "columnIndex": 0}, "rowSpan": 1, "columnSpan": C},
                            "tableCellStyle": {"backgroundColor": {"color": {"rgbColor": HEAD_FILL}}},
                            "fields": "backgroundColor"}})
                sty.append({"updateTextStyle": {"range": body, "textStyle": {"fontSize": pt(9.5)}, "fields": "fontSize"}})
                hend = start[(0, C - 1)] + u16(cells[0][C - 1][0])
                sty.append({"updateTextStyle": {"range": {"startIndex": first, "endIndex": hend}, "textStyle":
                            {"bold": True, "foregroundColor": {"color": {"rgbColor": HEAD_TEXT}}},
                            "fields": "bold,foregroundColor"}})
                sty.append({"updateParagraphStyle": {"range": body, "paragraphStyle": {"spaceBelow": pt(0)},
                                                     "fields": "spaceBelow"}})
                for c, w in enumerate(blk[3]):
                    sty.append({"updateTableColumnProperties": {"tableStartLocation": loc, "columnIndices": [c],
                                "tableColumnProperties": {"widthType": "FIXED_WIDTH", "width": pt(w)},
                                "fields": "width,widthType"}})
                sty.append({"pinTableHeaderRows": {"tableStartLocation": loc, "pinnedHeaderRowsCount": 1}})
                for r, c in flat:
                    self._marks(sty, start[(r, c)], cells[r][c][1])
            pos = i + 3 + R * (2 * C + 1) + shift
            after_table = True
        # merge neighbouring text inserts
        merged = []
        for rq in ins:
            a = merged[-1].get("insertText") if merged else None
            b = rq.get("insertText")
            if a and b and b["location"]["index"] == a["location"]["index"] + u16(a["text"]):
                a["text"] += b["text"]
            else:
                merged.append(rq)
        self.end = pos
        return merged, sty + space

    @staticmethod
    def _marks(sty, base, marks):
        for s, e, kind in marks:
            ts, f = {
                "code": ({"weightedFontFamily": MONO}, "weightedFontFamily"),
                "bold": ({"bold": True}, "bold"),
                "italic": ({"italic": True}, "italic"),
                "bolditalic": ({"bold": True, "italic": True}, "bold,italic"),
                "label": ({"bold": True, "foregroundColor": {"color": {"rgbColor": NOTE_RULE}}}, "bold,foregroundColor"),
                "axiom": ({"bold": True, "foregroundColor": {"color": {"rgbColor": AXIOM_RULE}}}, "bold,foregroundColor"),
                "definition": ({"bold": True, "foregroundColor": {"color": {"rgbColor": DEF_RULE}}}, "bold,foregroundColor"),
            }[kind]
            sty.append({"updateTextStyle": {"range": {"startIndex": base + s, "endIndex": base + e},
                                            "textStyle": ts, "fields": f}})


def dump(reqs):
    return json.dumps(reqs, ensure_ascii=False, separators=(",", ":"))

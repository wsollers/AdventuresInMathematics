"""Draw the algebra ladder of architecture/algebra-laws-rungs-certificates.md.

The positions and the edge routes come from the compound Sugiyama layout of
the sibling repository `appsec-review`
(`appsec_review.threat_model.layout.layout_dfd`), so this script is run with
that repository's Python:

    F:\\repos\\appsec-review\\.venv\\Scripts\\python.exe scripts/render_algebra_ladder.py

It writes `architecture/assets/algebra-ladder.svg`. The SVG is generated;
change this file and run it again, do not edit the SVG.

`layout_dfd` places a node in one of four columns by its data-flow kind, so
the kind below chooses the column and means nothing else.
"""

from pathlib import Path
from xml.etree import ElementTree as ET

from appsec_review.threat_model.layout import layout_dfd

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "architecture" / "assets" / "algebra-ladder.svg"

ALGEBRA, ORDER, MIXIN = "#225687", "#146450", "#8a4b08"

# id: (column kind, second line, third line, colour)
NODES = {
    "AddCommMonoid": ("external_entity", "+  0", "", ALGEBRA),
    "AddCancelCommMonoid": ("external_entity", "and cancellation", "", ALGEBRA),
    "LinearOrder": ("external_entity", "≤  <  total, decidable", "TotalOrder today", ORDER),
    "AddCommGroup": ("process", "and −a,  a − b", "", ALGEBRA),
    "CommSemiring": ("process", "+  *  0  1", "ℕ", ALGEBRA),
    "IsOrderedAddMonoid": ("process", "a ≤ b → a + c ≤ b + c", "", MIXIN),
    "CommRing": ("process", "and −a", "ℤ", ALGEBRA),
    "IsOrderedCancelAddMonoid": ("process", "a + b ≤ a + c → b ≤ c", "", MIXIN),
    "Field": ("data_store", "and a⁻¹,  a / b", "ℚ  ℝ", ALGEBRA),
    "IsStrictOrderedRing": ("data_store", "b < c → 0 < a → a·b < a·c", "ℕ  ℤ  ℚ  ℝ", MIXIN),
}

# (needed, built on it)
EDGES = [
    ("AddCommMonoid", "AddCancelCommMonoid"),
    ("AddCancelCommMonoid", "AddCommGroup"),
    ("AddCommMonoid", "CommSemiring"),
    ("AddCommGroup", "CommRing"),
    ("CommSemiring", "CommRing"),
    ("CommRing", "Field"),
    ("AddCommMonoid", "IsOrderedAddMonoid"),
    ("LinearOrder", "IsOrderedAddMonoid"),
    ("IsOrderedAddMonoid", "IsOrderedCancelAddMonoid"),
    ("IsOrderedCancelAddMonoid", "IsStrictOrderedRing"),
    ("CommSemiring", "IsStrictOrderedRing"),
]


def text(parent, x, y, value, **attrs):
    ET.SubElement(parent, "text", x=f"{x:g}", y=f"{y:g}", **attrs).text = value


def render():
    elements = [{"id": key, "name": key, "kind": kind} for key, (kind, *_rest) in NODES.items()]
    flows = [{"id": f"{a}:{b}", "source": a, "target": b} for a, b in sorted(EDGES)]
    graph = layout_dfd({"elements": elements, "flows": flows})
    boxes = {n.id: n for n in graph.nodes}
    missing = set(NODES) - set(boxes)
    if missing or len(graph.edges) != len(EDGES):
        raise ValueError(f"layout dropped nodes {sorted(missing)} or edges")

    top = 96
    shift = top - min(n.y for n in graph.nodes)
    height = shift + max(n.y + n.height for n in graph.nodes) + 92

    svg = ET.Element("svg", xmlns="http://www.w3.org/2000/svg", role="img",
                     viewBox=f"0 0 {graph.width} {height:g}",
                     **{"aria-labelledby": "title desc", "font-family": "sans-serif", "fill": "#17283c"})
    ET.SubElement(svg, "title", id="title").text = "The algebra ladder, with Mathlib's names"
    ET.SubElement(svg, "desc", id="desc").text = (
        "Six algebra rungs from AddCommMonoid to Field, the order LinearOrder, and three "
        "mixins that join an order to the operations. An arrow runs from what is needed to "
        "what is built on it.")
    marker = ET.SubElement(ET.SubElement(svg, "defs"), "marker", id="arrow", viewBox="0 0 10 10",
                           refX="10", refY="5", markerWidth="6", markerHeight="6", orient="auto")
    ET.SubElement(marker, "path", d="M0 0 L10 5 L0 10 z", fill="#334155")
    ET.SubElement(svg, "rect", width="100%", height="100%", fill="#ffffff")

    text(svg, 32, 34, "The algebra ladder, with Mathlib's names",
         **{"font-size": "24", "font-weight": "bold"})
    text(svg, 32, 60, "An arrow runs from what is needed to what is built on it. "
                      "ℕ ℤ ℚ ℝ mark the highest box each number system reaches.",
         **{"font-size": "16"})

    body = ET.SubElement(svg, "g", transform=f"translate(0 {shift:g})")
    for edge in graph.edges:
        ET.SubElement(body, "polyline", points=" ".join(f"{x:g},{y:g}" for x, y in edge.points),
                      fill="none", stroke="#334155", **{"stroke-width": "2", "marker-end": "url(#arrow)"})
    for key, (_kind, second, third, colour) in NODES.items():
        n = boxes[key]
        cx, cy = n.x + n.width / 2, n.y + n.height / 2
        ET.SubElement(body, "rect", x=f"{n.x:g}", y=f"{n.y:g}", width=f"{n.width:g}",
                      height=f"{n.height:g}", rx="8", fill="#f8fafc", stroke=colour,
                      **{"stroke-width": "2.5"})
        lines = [(key, "16", "bold", colour), (second, "14", "normal", "#17283c")]
        if third:
            lines.append((third, "15", "bold", "#17283c"))
        y = cy - 10 * (len(lines) - 1) + 5
        for value, size, weight, fill in lines:
            text(body, cx, y, value, **{"text-anchor": "middle", "font-size": size,
                                         "font-weight": weight, "fill": fill})
            y += 20

    y = height - 58
    x = 32
    for label, colour in (("algebra rung (a bundle of laws)", ALGEBRA),
                          ("order", ORDER),
                          ("mixin: one law joining the order to + or *", MIXIN)):
        ET.SubElement(svg, "rect", x=f"{x:g}", y=f"{y - 13:g}", width="18", height="18", rx="4",
                      fill="#f8fafc", stroke=colour, **{"stroke-width": "2.5"})
        text(svg, x + 26, y + 1, label, **{"font-size": "14"})
        x += 44 + 8 * len(label)
    text(svg, 32, height - 22,
         "An ordered lemma asks for one of each colour:  "
         "[AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X]",
         **{"font-size": "15", "font-family": "monospace"})

    ET.indent(svg)
    return ET.tostring(svg, encoding="unicode") + "\n"


if __name__ == "__main__":
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(render(), encoding="utf-8", newline="\n")
    print(OUT)

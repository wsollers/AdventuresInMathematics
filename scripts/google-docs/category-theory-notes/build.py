# -*- coding: utf-8 -*-
"""Builds category-theory-notes.docx, the empty shell of the Google Doc
"Category Theory Notes" in the Drive folder AdvancedMath.

A .docx is used, not HTML, so that the document's own named styles
(Normal text, Title, Subtitle, Heading 1 to 3) carry the look of the
"LRA Google Docs Style Guide". Text typed by hand then takes the style.
Run:  python build.py
"""
import hashlib, os, zipfile

import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from paths import OUT
W = 'xmlns:w="http://schemas.openxmlformats.org/wordprocessingml/2006/main"'


def style(sid, name, size, color, before, after, bold=False, italic=False, keep=True, outline=None, base="Normal"):
    return (
        '<w:style w:type="paragraph" w:styleId="%s"><w:name w:val="%s"/>'
        '<w:basedOn w:val="%s"/><w:next w:val="Normal"/><w:qFormat/>'
        '<w:pPr>%s<w:spacing w:before="%d" w:after="%d" w:line="240" w:lineRule="auto"/>%s</w:pPr>'
        '<w:rPr><w:rFonts w:ascii="Arial" w:hAnsi="Arial" w:cs="Arial"/>%s%s'
        '<w:color w:val="%s"/><w:sz w:val="%d"/><w:szCs w:val="%d"/></w:rPr></w:style>'
        % (sid, name, base, "<w:keepNext/>" if keep else "", before * 20, after * 20,
           "" if outline is None else '<w:outlineLvl w:val="%d"/>' % outline,
           "<w:b/>" if bold else "", "<w:i/>" if italic else "", color, size * 2, size * 2))


styles = (
    '<?xml version="1.0" encoding="UTF-8" standalone="yes"?><w:styles %s>'
    '<w:docDefaults><w:rPrDefault><w:rPr><w:rFonts w:ascii="Arial" w:hAnsi="Arial" w:cs="Arial"/>'
    '<w:sz w:val="20"/><w:szCs w:val="20"/></w:rPr></w:rPrDefault>'
    '<w:pPrDefault><w:pPr><w:spacing w:after="60" w:line="276" w:lineRule="auto"/></w:pPr></w:pPrDefault></w:docDefaults>'
    '<w:style w:type="paragraph" w:default="1" w:styleId="Normal"><w:name w:val="Normal"/><w:qFormat/>'
    '<w:pPr><w:spacing w:before="0" w:after="60" w:line="276" w:lineRule="auto"/></w:pPr>'
    '<w:rPr><w:rFonts w:ascii="Arial" w:hAnsi="Arial" w:cs="Arial"/><w:color w:val="000000"/>'
    '<w:sz w:val="20"/><w:szCs w:val="20"/></w:rPr></w:style>' % W
    + style("Title", "Title", 36, "000000", 0, 3, bold=True)
    + style("Subtitle", "Subtitle", 24, "666666", 0, 12, italic=True)
    + style("Heading1", "heading 1", 20, "1A365D", 18, 8, bold=True, outline=0)
    + style("Heading2", "heading 2", 15, "2B6CB0", 16, 6, bold=True, outline=1)
    + style("Heading3", "heading 3", 12, "2D3748", 12, 4, bold=True, outline=2)
    + "</w:styles>")


def par(sid, text):
    return '<w:p><w:pPr><w:pStyle w:val="%s"/></w:pPr><w:r><w:t>%s</w:t></w:r></w:p>' % (sid, text)


document = (
    '<?xml version="1.0" encoding="UTF-8" standalone="yes"?><w:document %s><w:body>' % W
    + par("Title", "Category Theory Notes")
    + par("Subtitle", "Working notes on Mac Lane, Categories for the Working Mathematician")
    # Samples, so that the import defines every named style. Deleted after upload.
    + par("Heading1", "SAMPLE-H1") + par("Heading2", "SAMPLE-H2") + par("Heading3", "SAMPLE-H3")
    + par("Normal", "SAMPLE-BODY")
    + '<w:sectPr><w:pgSz w:w="12240" w:h="15840"/>'
      '<w:pgMar w:top="1440" w:right="1440" w:bottom="1440" w:left="1440" w:header="720" w:footer="720" w:gutter="0"/>'
      '</w:sectPr></w:body></w:document>')

parts = {
    "[Content_Types].xml":
        '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
        '<Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types">'
        '<Default Extension="rels" ContentType="application/vnd.openxmlformats-package.relationships+xml"/>'
        '<Default Extension="xml" ContentType="application/xml"/>'
        '<Override PartName="/word/document.xml" ContentType="application/vnd.openxmlformats-officedocument.wordprocessingml.document.main+xml"/>'
        '<Override PartName="/word/styles.xml" ContentType="application/vnd.openxmlformats-officedocument.wordprocessingml.styles+xml"/>'
        '</Types>',
    "_rels/.rels":
        '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
        '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
        '<Relationship Id="rId1" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/officeDocument" Target="word/document.xml"/>'
        '</Relationships>',
    "word/_rels/document.xml.rels":
        '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
        '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
        '<Relationship Id="rId1" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/styles" Target="styles.xml"/>'
        '</Relationships>',
    "word/document.xml": document,
    "word/styles.xml": styles,
}
out = os.path.join(OUT, "category-theory-notes.docx")
with zipfile.ZipFile(out, "w", zipfile.ZIP_DEFLATED) as z:
    for name, data in parts.items():
        z.writestr(name, data)
h = hashlib.sha256(open(out, "rb").read()).hexdigest()
print("sha256:%s:%s" % (h, out.replace("\\", "/")), os.path.getsize(out))

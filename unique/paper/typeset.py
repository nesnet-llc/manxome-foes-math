"""Typeset manuscript.md with ReportLab and the Windows Cambria/Calibri fonts."""
from pathlib import Path
import os
import re
import html
from reportlab.lib import colors
from reportlab.lib.enums import TA_LEFT, TA_CENTER
from reportlab.lib.pagesizes import A4
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas
from reportlab.platypus import Flowable, Paragraph, Table, TableStyle

HERE = Path(__file__).resolve().parent
OUTPUT = HERE.parent / "output" / "pdf" / "UniqueReadouts.pdf"
OUTPUT.parent.mkdir(parents=True, exist_ok=True)
FONT = Path(os.environ.get("PAPER_FONTS", "C:/Windows/Fonts"))
for alias, file in {
    "Text": "cambria.ttc", "Bold": "cambriab.ttf", "Italic": "cambriai.ttf",
    "BI": "cambriaz.ttf", "Sans": "calibri.ttf", "Strong": "calibrib.ttf",
    "Code": "consola.ttf",
}.items():
    pdfmetrics.registerFont(TTFont(alias, str(FONT / file)))
pdfmetrics.registerFontFamily("Text", normal="Text", bold="Bold", italic="Italic", boldItalic="BI")
ink, dark, teal, muted, rule, pale = map(colors.HexColor, (
    "#212733", "#142F42", "#036771", "#45596B", "#BBCBD0", "#E7F3F4"))
W, H = A4
left, top, base = 63, H - 73, 93
width = W - 2 * left
sections = ("The theorem", "Proof system", "Two graphs", "Finite counting", "Strict encoding",
            "Worked example", "Local coverage", "Projection", "Deduction invariant",
            "Kernel transfer", "Counting words", "Signal dimension", "Compression", "Consequences",
            "Related work", "Verification")


class Fork(Flowable):
    """Two tests of the same binary support."""
    def __init__(self):
        super().__init__()
        self.width, self.height = width, 115

    def draw(self):
        c = self.canv
        c.setLineWidth(1.05)
        c.setStrokeColor(teal)
        for y in (29, 86):
            c.line(111, 57.5, 129, y)
            for start, end in [(129, 143), (307, 334)]:
                c.line(start, y, end-3, y)
                c.line(end-8, y-3, end-3, y)
                c.line(end-8, y+3, end-3, y)
        for x, y, w, tag, value, strong in [
                (0, 57.5, 111, "SHARED WORD", "Support S", True),
                (143, 86, 164, "A    /    PARITY", "Even at each check", False),
                (143, 29, 164, "G    /    OCCUPANCY", "Distinct holes for S", False),
                (334, 86, width-334, "IF NONEMPTY", "|S| > |H|", True),
                (334, 29, width-334, "ALWAYS", "|S| ≤ |H|", True)]:
            c.setFillColor(dark if strong else pale)
            c.roundRect(x, y-22, w, 44, 5, stroke=0, fill=1)
            c.setFillColor(colors.white if strong else teal)
            c.setFont("Strong", 9.6)
            c.drawCentredString(x+w/2, y+5, tag)
            c.setFont("Bold", 12)
            c.drawCentredString(x+w/2, y-10, value)


def markup(s):
    s = html.escape(s, quote=False)
    s = re.sub(r"&lt;(/?(?:sub|super))&gt;", r"<\1>", s)
    s = re.sub(r"\*\*([^*]+)\*\*", r"<b>\1</b>", s)
    s = re.sub(r"\*([^*]+)\*", r"<i>\1</i>", s)
    s = re.sub(r"\[([^\]]+)\]\((https:[^)]+)\)",
               r'<link href="\2" color="#036771">\1</link>', s)
    s = re.sub(r" {2,}", lambda m: "&#160;" * len(m[0]), s)
    return s


def para(s, font, size, lead, color=ink, align=TA_LEFT):
    return Paragraph(markup(s), ParagraphStyle(
        "p", fontName=font, fontSize=size, leading=lead, textColor=color,
        alignment=align, splitLongWords=False, allowWidows=0, allowOrphans=0,
    ))


def table(rows):
    matrix = [[s.strip() for s in row.strip("|").split("|")] for row in rows]
    n = len(matrix[0])
    frac = {2: [.50, .50], 3: [.25, .27, .48], 4: [.16, .30, .26, .28]}[n]
    cells = []
    for i, row in enumerate(matrix):
        cells.append([para(s, "Strong" if i == 0 else ("Code" if n == 2 and j else "Text"),
                           10 if i == 0 or n != 2 or j == 0 else 9.3, 12.5,
                           teal if i == 0 else ink) for j, s in enumerate(row)])
    return Table(cells, colWidths=[x*width for x in frac], style=TableStyle([
        ("BACKGROUND", (0, 0), (-1, 0), pale),
        ("LINEABOVE", (0, 0), (-1, 0), .85, teal),
        ("LINEBELOW", (0, 0), (-1, -1), .38, rule),
        ("LINEBELOW", (0, -1), (-1, -1), .7, teal),
        ("VALIGN", (0, 0), (-1, -1), "MIDDLE"),
        ("TOPPADDING", (0, 0), (-1, -1), 4.3),
        ("BOTTOMPADDING", (0, 0), (-1, -1), 4.7),
        ("LEFTPADDING", (0, 0), (-1, -1), 7),
        ("RIGHTPADDING", (0, 0), (-1, -1), 5),
    ]))


def layout(lines, page, size):
    blocks = []
    step = size * 1.335
    def add(obj, before=0, after=0):
        h = obj.wrap(width, H)[1]
        blocks.append((obj, h, before, after))
    while lines:
        s = lines.pop(0)
        if s.startswith("# "):
            big = page == 1
            add(para(s[2:], "Bold", 26 if big else 20, 29.5 if big else 24, dark), 0, 9)
        elif s.startswith("**Chris Christensen**"):
            add(para(s, "Text", 10.8, 14, teal), 0, 6)
        elif s.startswith("## "):
            add(para(s[3:], "Strong", 14.2, 17.3, teal), 4.5, 5)
        elif s.startswith("> "):
            formula = s[2:]
            num = re.search(r"  +(\(\d+\))$", formula)
            if num:
                formula = formula[:num.start()]
            code = formula.startswith("python ")
            eq = para(formula, "Code" if code else "Text", 10.7 if code else size+.6,
                      step+3, dark, TA_CENTER)
            if num:
                eq = Table([[None, eq, para(num[1], "Sans", 10, step+3, muted, TA_CENTER)]],
                           colWidths=[25, width-50, 25], style=TableStyle([
                               (direction + "PADDING", (0, 0), (-1, -1), 0)
                               for direction in ("TOP", "BOTTOM", "LEFT", "RIGHT")]))
            add(eq, 1.3, 5.2)
        elif s == "<!-- graph -->":
            add(Fork(), 1, 4)
        elif s.startswith("|"):
            group = [s]
            while lines and lines[0].startswith("|"):
                row = lines.pop(0)
                if set(row) - set("|- :"):
                    group.append(row)
            add(table(group), 3, 10)
        elif s.startswith("["):
            add(para(s, "Text", 10.3, 12.6), 0, 5.4)
        else:
            add(para(s, "Text", size, step), 0, 6.6)
    return blocks, sum(h + a + b for _, h, a, b in blocks)


def page_format(c, idx, footer, pages):
    c.setFillColor(teal)
    c.setFont("Strong", 9.5)
    c.drawString(left, H-42, "MANXOME FOES MATH     /     PAPER 04")
    c.setFillColor(muted)
    c.setFont("Sans", 9.5)
    c.drawRightString(W-left, H-42, f"{sections[idx-1].upper()}     /     13 DEC 2026")
    c.setLineWidth(.55)
    c.setStrokeColor(rule)
    for y in (H-53, 72):
        c.line(left, y, W-left, y)
    c.setFont("Sans", 9.2)
    c.drawString(left, 53, footer.replace("§", "›"))
    c.setFillColor(dark)
    c.setFont("Strong", 10)
    c.drawRightString(W-left, 53, f"{idx}   /   {pages}")


def main():
    document = (HERE / "manuscript.md").read_text(encoding="utf-8")
    pages = document.strip().split("\n---\n")
    assert len(pages) == len(sections)
    pdf = Canvas(str(OUTPUT), pagesize=A4, invariant=1)
    pdf.setTitle(pages[0].splitlines()[0][2:])
    pdf.setAuthor("Chris Christensen")
    pdf.setKeywords("Lean 4, proof complexity, 3-SAT, CC BY 4.0, AI-assisted research")
    pdf.setSubject("Matrix readouts, parity checks and graph pigeonhole constraints in Lean 4")
    for page, section in enumerate(pages, 1):
        lines = [s.strip() for s in section.splitlines() if s.strip()]
        footer = lines.pop()
        assert footer.startswith("~ ")
        page_format(pdf, page, footer[2:], len(pages))
        pdf.bookmarkPage(str(page))
        pdf.addOutlineEntry(lines[0][2:], str(page))
        for fs in (12.45, 12.3, 12.15, 12, 11.8, 11.6, 11.45, 11.3, 11.15, 11, 10.85, 10.7, 10.55, 10.4, 10.25):
            blocks, total = layout(lines[:], page, fs)
            if total <= top - base:
                break
        else:
            raise ValueError(f"Page {page} needs {total:.0f} points")
        gap = min(3.3, (top - base - total) / (len(blocks)-1))
        y = top
        for obj, h, before, after in blocks:
            y -= before + h
            obj.drawOn(pdf, left, y)
            y -= after + gap
        print(f"{page:2d}   body {fs:5.2f} pt   bottom {y+gap:.0f} pt")
        pdf.showPage()
    pdf.save()


if __name__ == "__main__":
    main()

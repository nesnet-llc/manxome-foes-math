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
OUTPUT = HERE.parent / "output" / "pdf" / "ModularReuse.pdf"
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
    "#212733", "#142F42", "#00645F", "#45596B", "#BBCBD0", "#EAF3F2"))
W, H = A4
left, top, base = 63, H - 73, 93
width = W - 2 * left
sections = ("Main theorem", "Proof rules", "Simulation", "Worked proof", "Pigeonhole clauses",
            "Local assignments", "Private values", "Restoring entries", "Projection",
            "Learning a clause", "Counting", "Polynomial bounds", "Related work", "Proof artifact")


class Fork(Flowable):
    """A shared implication with two consumers and one final resolution."""
    def __init__(self):
        super().__init__()
        self.width, self.height = width, 113

    def draw(self):
        c = self.canv
        c.setLineWidth(1.05)
        c.setStrokeColor(teal)
        for y in (31, 83):
            for start, end, a, b in [(117, 170, 57, y), (300, 353, y, 57)]:
                c.line(start, a, (start+end)/2, b)
                c.line((start+end)/2, b, end-3, b)
                c.line(end-8, b-3, end-3, b)
                c.line(end-8, b+3, end-3, b)
        for x, y, w, tag, value, strong in [
                (1, 57, 116, "A     mod 2", "x = 1", True),
                (170, 83, 130, "B     mod 3", "t = 1", False),
                (170, 31, 130, "C     mod 6", "t = 0", False),
                (353, 57, width-354, "D     resolve on t", "Empty clause", True)]:
            c.setFillColor(dark if strong else pale)
            c.roundRect(x, y-21, w, 42, 5, stroke=0, fill=1)
            c.setFillColor(colors.white if strong else teal)
            c.setFont("Strong", 10)
            c.drawCentredString(x+w/2, y+5, tag)
            c.setFont("Bold", 12)
            c.drawCentredString(x+w/2, y-10, value)


class Row(Flowable):
    """A single pigeon whose assigned hole is two."""
    def __init__(self):
        super().__init__()
        self.width, self.height = width, 91

    def draw(self):
        c = self.canv
        c.setFont("Strong", 10)
        c.setFillColor(dark)
        c.drawString(4, 57, "Boundary")
        c.drawString(4, 20, "Occupancy")
        c.setLineWidth(.95)
        for j in range(5):
            x = 110 + j*79
            if j < 4:
                c.setStrokeColor(teal if j == 2 else rule)
                c.line(x+18, 61, x+61, 61)
                c.line(x+39.5, 61, x+39.5, 36)
            for i, value in enumerate((int(j>2), int(j==2))):
                if i and j == 4:
                    continue
                y = 61-37*i
                a = x+39.5*i
                c.setFillColor(teal if value else pale)
                c.roundRect(a-17, y-11, 34, 22, 3, stroke=0, fill=1)
                c.setFillColor(colors.white if value else dark)
                c.setFont("Strong", 11)
                c.drawCentredString(a, y-4, str(value))
            c.setFillColor(muted)
            c.setFont("Sans", 9)
            c.drawCentredString(x, 76, str(j))


def markup(s):
    s = html.escape(s, quote=False)
    s = re.sub(r"&lt;(/?(?:sub|super))&gt;", r"<\1>", s)
    s = re.sub(r"\*\*([^*]+)\*\*", r"<b>\1</b>", s)
    s = re.sub(r"\*([^*]+)\*", r"<i>\1</i>", s)
    s = re.sub(r"\[([^\]]+)\]\((https:[^)]+)\)",
               r'<link href="\2" color="#00645F">\1</link>', s)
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
    frac = {2: [.50, .50], 3: [.29, .24, .47], 4: [.16, .30, .26, .28]}[n]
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
        elif s == "<!-- row -->":
            add(Row(), 3, 4)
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
    c.drawString(left, H-42, "MANXOME FOES MATH     /     PAPER 03")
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
    pdf.setSubject("Degree, clause reuse and strict pigeonhole formulas in Lean 4")
    for page, section in enumerate(pages, 1):
        lines = [s.strip() for s in section.splitlines() if s.strip()]
        footer = lines.pop()
        assert footer.startswith("~ ")
        page_format(pdf, page, footer[2:], len(pages))
        pdf.bookmarkPage(str(page))
        pdf.addOutlineEntry(lines[0][2:], str(page))
        for fs in (11.6, 11.45, 11.3, 11.15, 11, 10.85, 10.7, 10.55, 10.4, 10.25):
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

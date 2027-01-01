from pathlib import Path
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from pypdf import PdfReader,PdfWriter
from io import BytesIO
root=Path('tmp/pdfs/uniform')
doc=PdfReader(root/'uniform.pdf')
out=PdfWriter()
assert len(doc.pages)==16
label=['MAIN RESULTS','WEIGHT COMPARISON','TRANSFER GAP','THE FREE CUBE','PRESSURE EXCESS','BULK CORRELATIONS','THE VOLUME ESTIMATE','THE SHELL TEST','THE SIZE BOUND','TRANSFER AND PRESSURE','SCOPE AND REFERENCES','APPENDIX   /   STATUS','APPENDIX   /   DELETION','APPENDIX   /   OPENING','APPENDIX   /   RECURSION','APPENDIX   /   LIMITS']
for k,page in enumerate(doc.pages):
 buf=BytesIO()
 art=canvas.Canvas(buf,pagesize=(612,792))
 art.setStrokeColor(HexColor('#A9B8BF'))
 art.setLineWidth(.48)
 art.line(74,737,538,737)
 art.setFillColor(HexColor('#01615C'))
 art.setFont('Helvetica-Bold',8.5)
 art.drawString(74,746,'CUBIC ISING MODEL     /     PROOF NOTE')
 art.setFillColor(HexColor('#455966'))
 art.setFont('Helvetica',8.5)
 art.drawRightString(538,746,label[k])
 art.drawString(74,42,'Research draft   /   Finite-volume estimates and their bulk limit')
 art.setFillColor(HexColor('#142F41'))
 art.setFont('Helvetica-Bold',9)
 art.drawRightString(538,42,f'{k+1}   /   16')
 art.showPage()
 art.save()
 page.merge_page(PdfReader(buf).pages[0])
 out.add_page(page)
out.add_metadata({'/Title':'Pressure growth and the transfer gap in the cubic Ising model','/Author':"Mostafa 'Neo' Mohsenvand"})
with Path('output/pdf/ising-uniform-gap.pdf').open('wb') as f: out.write(f)

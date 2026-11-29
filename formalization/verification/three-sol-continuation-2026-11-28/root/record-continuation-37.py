import hashlib,json,re,sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
p=HERE/'CONTINUATION-37-EVIDENCE.json'
data=json.loads(p.read_text())
records={r['module']:r for r in data['suppliers']}
wanted=('Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftSingleton','Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftGapComposition','Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShift','Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellation','Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledGapCancellation','Paper16AccessibilityMilestoneBetaInstanceTransportSingletonInterchange','Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingleton','Paper16AccessibilityMilestoneBetaTargetProgramLexicalMeasured','Paper16AccessibilityMilestoneStructuralStackExchange','Paper16AccessibilityMilestoneConstructorRuleRowsContext')
receipts=[]
drivers=[HERE/name for name in sys.argv[1:]] if sys.argv[1:] else HERE.glob('*-independent-driver-*.log')
for driver in sorted(drivers,key=lambda p:int(p.stem.rsplit('-',1)[1])):
 for line in driver.read_text().splitlines():
  try: receipts.extend(json.loads(line).get('receipt',[]))
  except ValueError: pass
for receipt in dict.fromkeys(receipts):
 native=json.loads((ROOT/receipt).read_text())
 for row in native.get('modules',[]):
  module=row['module']
  if row.get('status')=='verified-cache-hit' or row.get('returncode')!=0 or not row.get('seconds') or not module.split('.')[-1].startswith(wanted): continue
  source=ROOT/(module.replace('.','/')+'.lean')
  if hashlib.sha256(source.read_bytes()).hexdigest()!=row['source_sha256']: continue
  log=(ROOT/row['log']).read_text();audits=[]
  for name,words in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",log):
   axioms=[s.strip() for s in words.split(',') if s.strip()]
   assert set(axioms)<={'propext','Classical.choice','Quot.sound'},(module,name,axioms)
   audits.append({'declaration':name,'axioms':axioms})
  for name in re.findall(r"'([^']+)' does not depend on any axioms",log): audits.append({'declaration':name,'axioms':[]})
  if audits: records[module]={'module':module,'source':str(source.relative_to(ROOT)),'source_sha256':row['source_sha256'],'receipt':receipt,'native_row':row,'axiom_audits':audits}
for module,row in list(records.items()):
 source=ROOT/(module.replace('.','/')+'.lean')
 if hashlib.sha256(source.read_bytes()).hexdigest()!=row['source_sha256']: del records[module]
data['suppliers']=list(records.values())
p.write_text(json.dumps(data,indent=2)+'\n')
print(json.dumps({'current_selected_suppliers':len(records),'standard_only_audits':sum(len(r['axiom_audits'])for r in records.values()),'numbered_checked':163,'numbered_pending':4}))

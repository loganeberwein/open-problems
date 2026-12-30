# makes one line 5% heavier; the checks must then fail
import json
d=json.load(open('measure.json'));d['bf'][0]=int(d['bf'][0]*1.05);json.dump(d,open('/tmp/bad.json','w'))

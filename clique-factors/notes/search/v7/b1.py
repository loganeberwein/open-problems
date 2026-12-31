from best import *
# controls
print('(3,5) sample',[Best(3,5,a,hp,(6,5)).run(60)[:4] for a,hp in ((2,(1,2)),(1,(1,1)),(1,(0,2)))],flush=True)
for a,hp in ((1,(2,2,2,3)),(2,(0,3,1,1)),(3,(1,3,2,2)),(1,(2,0,0,2)),(3,(3,1,2,3)),(1,(2,3,2,3)),(1,(1,1,1,1)),(2,(1,2,1,2))):
    print(a,hp,Best(4,5,a,hp,(6,5,4,4)).run(60),flush=True)

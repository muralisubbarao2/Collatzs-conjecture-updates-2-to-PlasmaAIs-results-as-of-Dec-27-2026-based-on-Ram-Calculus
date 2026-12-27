"""Independent standard-library checks. No writes. Run with Python 3.10+."""
from math import gcd
def require(test):
    if not test: raise ArithmeticError("mismatch")
def shortcut(n):
    return n//2 if n%2==0 else (3*n+1)//2
def odd(n):
    n=3*n+1
    return n//(n & -n)
def walk(f,x,n):
    v=[x]
    for _ in range(n): v.append(f(v[-1]))
    return v

def graph():
    # Search the induced functional graph, not the full orbit after exit.
    R=9464
    done=set()
    seen=set()
    latest=0
    for x in range(-R,R+1):
        y=x
        at={}
        while abs(y)<=R and y not in at and y not in done:
            at[y]=len(at)
            y=shortcut(y)
        if y in at:
            path=list(at)[at[y]:]
            c=path.index(min(path,key=abs))
            seen.add(tuple(path[c:]+path[:c]))
        done.update(at)
        if x not in {0,-1,1,-5,-17}:
            y=x
            for i in range(1,60):
                y=shortcut(y)
                if abs(y)>R or abs(y)<abs(x):
                    latest=max(latest,i)
                    break
            else: raise ArithmeticError(x)
    expected={(0,),(-1,),(1,2),(-5,-7,-10),(-17,-25,-37,-55,-82,-41,-61,-91,-136,-68,-34)}
    require(seen==expected and latest==59 and len(done)==2*R+1)
    print('signed box:',len(done),'starts; cycles',sorted(seen),'sharp time',latest)

def minimum(n):
    # Build the positive M residues by solving for each next octal digit.
    level=[(0,0)]
    for k in range(n):
        mod=8**k
        level=[(x+z*mod,(9*(y+z*9**k)-d)//8)
               for x,y in level for d in (0,1) for z in [(d-y)%8]]
    require(len(set(x for x,y in level))==2**n)
    return min(x if x>=2 else x+8**n for x,y in level)
def translation():
    for h in range(3,10003):
        x=2*h-5
        y=walk(shortcut,x,3)
        M=h+1
        legal=M%8<2
        require(legal==((y[1]%2+y[2]%2)==1 and y[3]%2==1))
        if legal:
            z=(y[3]+5)//2
            require(z+1==M+M//8 and 8*z==9*h+1-M%8)
    require(minimum(16)==891711489)
    print('10,000 coordinate checks; E(16)=891711489, minimum h=891711488')

def later():
    for a,r,k,x,j,q,peak in [
        (231872130919,3,3,213765551263,78,1320584245631,832857766091045),
        (267781664615,3,3,214019855599,51,1525100261759,231363358228325),
        (641257172839,3,5,584444299775,39,8217359982431,1662138592001837),
        (14128432524415,8,4,11895998569631,62,458278095044447,292967176826292353),
        (14128432524415,8,4,10574220950783,64,458278095044447,292967176826292353)]:
        require(gcd(a*x,6)==1 and x<a)
        left=walk(odd,a,r+k)
        right=walk(odd,x,j)
        u=left[r]
        require(u%3==1 and left[-1]==right[-1]==q and max(right)==peak)
        require((q+1)%3**k==0 and (q+1)%3**(k+1)!=0)
        require((q+1)*2**k==(u+1)*3**k and q not in right[:-1])
        require(not set(left[:-1]).intersection(right))
        print('rise',k,'prefix match',a,x,q,'odd times',r+k,j,'peak',peak)
    print('These trace checks do not quantify over other competing starts.')
if __name__=='__main__':
    for t in range(256):
        require(walk(shortcut,15+64*t,6)[-1]==shortcut(13+54*t)==20+81*t)
    graph()
    translation()
    later()
    print('PASS')

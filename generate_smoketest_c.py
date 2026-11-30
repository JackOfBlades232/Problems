import random

ver = set()

MIN = -(10 ** 9)
MAX = 10 ** 9

for i in range(1000000):
    act = random.randint(0, 6)
    if act < 2 or len(ver) == 0:
        v = random.randint(MIN, MAX)
        print(f'insert {v}')
        ver.add(v)
    elif act < 4:
        v = 0
        if random.randint(0, 3) < 3 and len(ver) > 32:
            v = random.sample(list(ver), 1)[0]
        else:
            v = random.randint(MIN, MAX)
        print(f'delete {v}')
        ver.discard(v)
    elif act < 5:
        v = random.randint(MIN, MAX)
        print(f'prev {v}')
    elif act < 6:
        v = random.randint(MIN, MAX)
        print(f'next {v}')
    elif act < 7:
        v = random.randint(1, int(len(ver) * 1.2))
        print(f'kth {v}')

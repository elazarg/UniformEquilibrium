"""Replay python3 math/experiments/FIN4_W1_FREE_OBSERVER_SIGNS.py."""
from FIN4_JOINING_TREE_CENSUS import cube, face_events, fan_events, masks, tree_events
from FIN4_SEVERAL_ADVERSE_CORNERS_CENSUS import pack_events


def main():
    edges = cube(4)
    patterns = [masks(event) for event in face_events(4, edges, True)]
    patterns.extend(masks(event) for event in fan_events(4, edges))
    patterns.extend((mask, value) for _, _, _, mask, value in tree_events(edges))
    patterns.extend(event for _, event in pack_events(edges, True))
    observer_mask = sum(1 << k for k, (a, b) in enumerate(edges) if a ^ b == 1)
    fixed = 77380327 & ~observer_mask
    assert (observer_mask, fixed) == (0x9212108, 0x49C9AE7)
    subset = observer_mask
    count = residual = 0
    while True:
        word = fixed | subset
        count += 1
        residual += not any(word & mask == value for mask, value in patterns)
        if subset == 0:
            break
        subset = (subset - 1) & observer_mask
    assert (count, residual) == (128, 64)
    print(f"{count} distinct observer words, {residual} outside the four whole-word tests.")


if __name__ == "__main__":
    main()

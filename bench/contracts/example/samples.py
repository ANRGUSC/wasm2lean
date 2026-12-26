"""Intended inputs, from which the search for counterexamples starts."""


def samples(rng):
    for _ in range(40):
        yield [rng.randrange(256)], [bytes(rng.randrange(256) for _ in range(4))]

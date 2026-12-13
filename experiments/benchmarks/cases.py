"""Public toy field instances. q is the exact order of the specified base."""

from typing import NamedTuple


class Case(NamedTuple):
    p: int
    g: int
    h: int
    q: int
    least: int | None

    @property
    def key(self):
        return f"{self.p}-{self.g}-{self.h}"

    def check(self):
        # Exhaustive reference, kept strictly outside all timed intervals.
        if not 2 <= self.p <= 47 or any(self.p % j == 0 for j in range(2, self.p)):
            raise ValueError(f"bad toy prime in {self}")
        if not (0 < self.g < self.p and 0 < self.h < self.p):
            raise ValueError(self)
        order = next(j for j in range(1, self.p) if pow(self.g, j, self.p) == 1)
        answer = next((j for j in range(self.p-1) if pow(self.g, j, self.p) == self.h), None)
        if (self.q, self.least) != (order, answer):
            raise ValueError(self)


CASES = (
    Case(5, 2, 4, 4, 2),
    Case(7, 2, 4, 3, 2),
    Case(7, 2, 3, 3, None),
    Case(11, 2, 7, 10, 7),
    Case(11, 3, 5, 5, 3),
    Case(13, 2, 7, 12, 11),
    Case(13, 3, 2, 3, None),
    Case(23, 2, 12, 11, 10),
    Case(23, 2, 9, 11, 5),
)
BY_KEY = {c.key: c for c in CASES}

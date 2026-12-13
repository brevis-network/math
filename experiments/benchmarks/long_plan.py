"""Count only the first tensor term of one window, with no giant allocation."""

import json
from math import prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from paired import PairSchedule, even_digits, sparse_indices
from dlog import Precision


def schedule():
    n = 58
    b = n+2
    d = even_digits(n)
    plan = PairSchedule.proof(b, d)
    orders = next(sparse_indices(d//2, plan.first_order, plan.sparse_budget))
    if orders != (plan.first_order,)*(d//2):
        raise ValueError("review the quadrature rule")
    terms = prod(8*plan.panels*degree for degree in orders)
    return dict(n=n, b=b, d=d, radix=2**((n+d-1)//d), cutoff=Precision(b,d).first,
                first_orders=orders, panels=plan.panels, products_in_first_index=terms,
                epsilon_nodes=plan.epsilon_degree+1, tau_nodes=plan.tau_degree+1,
                calls_to_real_ball_in_one_group_first_index=
                terms*(plan.epsilon_degree+1)*(plan.tau_degree+1))


if __name__ == "__main__":
    print(json.dumps(schedule(), indent=2))

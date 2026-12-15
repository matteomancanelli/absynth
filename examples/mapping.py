"""Demo: build the paper's travel-booking refinement mapping, apply it,
and compose two mappings."""

from sitkit.io.printing import pp
from sitkit.sitcalc.terms import Sort, Var, Const
from sitkit.sitcalc.formulas import SuppressedPredicateFluent, And
from sitkit.golog.programs import PrimAction, Seq, if_then
from sitkit.abstraction.mapping import RefinementMapping, compose

OBJ = Sort("Object")
c, r, h = Var("c", OBJ), Var("r", OBJ), Var("h", OBJ)


def supp(name, *args):
    return SuppressedPredicateFluent(name, tuple(args))


# m_ta01: bookHotelRoom is implemented by a deterministic program; BookedHotelRoom
# is defined as a state formula.
m = RefinementMapping()
m.map_action_to(
    "bookHotelRoom", (c, r, h),
    Seq(
        PrimAction("selectHotelRoom", (c, r, h)),
        Seq(
            if_then(supp("HasRewardPlan", c, h), PrimAction("applyHotelReward", (c, r, h))),
            PrimAction("payHotelRoom", (c, r, h)),
        ),
    ),
)
m.map_fluent_to(
    "BookedHotelRoom", (c, r, h),
    And((supp("SelectedHotelRoom", c, r, h), supp("PaidHotelRoom", c, r, h))),
)

C, R, H = Const("mary", OBJ), Const("r1", OBJ), Const("hotel1", OBJ)

print("m(bookHotelRoom(mary, r1, hotel1)) =")
pp(m.map_action(PrimAction("bookHotelRoom", (C, R, H))))

print("\nm(BookedHotelRoom(mary, r1, hotel1)) =")
pp(m.map_formula(supp("BookedHotelRoom", C, R, H)))

# Compose with a second step that abstracts reward bookkeeping away.
m2 = RefinementMapping()
m2.map_fluent_to(
    "HasRewardBenefit", (c, h),
    And((supp("HasRewardPlan", c, h), supp("AppliedHotelReward", c, h))),
)

composed = compose(m, m2)
print("\ncompose(m, m2) keeps", len(composed.actions), "action and",
      len(composed.fluents), "fluent mappings")

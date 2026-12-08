import Bowditch

#print axioms Bowditch.mainClaim
#print axioms Bowditch.sinkClaim
#print axioms Bowditch.star
#print axioms Bowditch.propagation
#print axioms Bowditch.modularTorus

/-! The proved theorems have exactly the frozen statements. -/
example : Bowditch.MainClaim := Bowditch.mainClaim
example : Bowditch.SinkClaim := Bowditch.sinkClaim
example : Bowditch.StarClaim := Bowditch.star
example : Bowditch.PropagationClaim := Bowditch.propagation
example : Bowditch.ModularTorusClaim := Bowditch.modularTorus

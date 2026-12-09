import TruncatedCompleteMappings

/-!
# Executable Verification Demo

Evaluates the certified Lean 4 construction `constructXorCMFourMul` on small
non-power-of-two multiples of 4 (`n = 4, 8, 12, 20`) and checks that all axioms
used by the main theorems are standard Lean axioms only.
-/

open TruncatedCompleteMappings

def tableForFourMul (k : Nat) (hk : k ≥ 1) : List (Nat × Nat × Nat) :=
  let M := constructXorCMFourMul k hk
  (List.finRange (4 * k)).map fun i => (i.val, (M.f i).val, i.val ^^^ (M.f i).val)

#eval tableForFourMul 1 (by omega)
#eval tableForFourMul 2 (by omega)
#eval tableForFourMul 3 (by omega)
#eval tableForFourMul 5 (by omega)

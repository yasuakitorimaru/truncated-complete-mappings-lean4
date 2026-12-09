import TruncatedCompleteMappings.Basic
import TruncatedCompleteMappings.XorNecessity
import TruncatedCompleteMappings.MatchedCover
import TruncatedCompleteMappings.Lifting
import TruncatedCompleteMappings.Base3Obstruction

/-!
# Truncated Complete Mappings in Carryless Arithmetic (Base 2 and Base 3)

Main machine-verified theorems (zero `sorry`, pure Lean 4 without external dependencies):

1. **`xor_complete_mapping_iff`**:
   For every natural number `n`, there exists a bijection `f : Fin n → Fin n`
   such that `i ↦ i ^^^ f i` stays below `n` and is also a bijection `Fin n → Fin n`
   **if and only if** `n = 0 ∨ n = 1 ∨ 4 ∣ n`.

2. **`buildMatchedPairs_spec`** (Standalone Combinatorial Theorem):
   For every `m ≥ 1`, there exists an explicit multiset of `2m` XOR-triples
   `(a, b, c)` (`a ^^^ b = c`) in `{1, ..., 3m}` covering every element of
   `{1, ..., 3m}` **exactly twice**.

3. **`base3_divisible_by_three` & `base3_phase_transition_bound`**:
   In sharp contrast to base 2, carryless base-3 addition `base3Add` requires
   `3 ∣ n` (for `n ≥ 2`) AND exhibits a sharp phase-transition gap: whenever
   `3^k < n < 3^(k+1)`, any truncated base-3 complete mapping must satisfy
   `4 * n ≥ 9 * 3^k` (forbidding over 62.5% of every base-3 decade!).
-/

#print axioms TruncatedCompleteMappings.xor_complete_mapping_iff
#print axioms TruncatedCompleteMappings.buildMatchedPairs_spec
#print axioms TruncatedCompleteMappings.base3_divisible_by_three
#print axioms TruncatedCompleteMappings.base3_phase_transition_bound

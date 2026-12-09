import TruncatedCompleteMappings.XorNecessity

/-!
# Matched 2-Regular XOR-Triple Covers of `{1, ..., 3m}`

We prove that for every `m ≥ 1`, there exists a multiset of `2m` triples
`(a, b, c)` in `{1, ..., 3m}` with `a ^^^ b = c` such that every integer in
`{1, ..., 3m}` appears **exactly twice** across the `2m` triples.

The proof proceeds by binary recursion (`m → 2m` and `m → 2m + 1`), pairing the
triples into `m` matched pairs `((a, b₁, c₁), (a, b₂, c₂))` sharing a designated
element `a`, while maintaining the invariant that the top element `3m` is the
designated shared element of the head pair.
-/

namespace TruncatedCompleteMappings

/-- A matched pair of XOR-triples `(a, b₁, c₁)` and `(a, b₂, c₂)` sharing `a`. -/
structure MatchedPair where
  a : Nat
  b1 : Nat
  c1 : Nat
  b2 : Nat
  c2 : Nat
  deriving Repr, DecidableEq

/-- Validity of a matched pair: both triples satisfy `a ^^^ b = c`. -/
def MatchedPair.Valid (p : MatchedPair) : Prop :=
  p.a ^^^ p.b1 = p.c1 ∧ p.a ^^^ p.b2 = p.c2

/-- Multiplicity of `x` in an unordered triple `(a, b, c)`. -/
def countInTriple (x a b c : Nat) : Nat :=
  (if x = a then 1 else 0) + (if x = b then 1 else 0) + (if x = c then 1 else 0)

/-- Multiplicity of `x` in a matched pair (across both of its triples). -/
def countInPair (x : Nat) (p : MatchedPair) : Nat :=
  countInTriple x p.a p.b1 p.c1 + countInTriple x p.a p.b2 p.c2

/-- Total multiplicity of `x` across a list of matched pairs. -/
def countInPairs (x : Nat) (ps : List MatchedPair) : Nat :=
  (ps.map (countInPair x)).sum

theorem countInPairs_nil (x : Nat) : countInPairs x [] = 0 := rfl

theorem countInPairs_cons (x : Nat) (p : MatchedPair) (ps : List MatchedPair) :
    countInPairs x (p :: ps) = countInPair x p + countInPairs x ps := rfl

theorem countInPairs_append (x : Nat) (ps₁ ps₂ : List MatchedPair) :
    countInPairs x (ps₁ ++ ps₂) = countInPairs x ps₁ + countInPairs x ps₂ := by
  simp [countInPairs, List.map_append, List.sum_append]

/-- Standard doubling lift of a matched pair `(a, b₁, c₁), (a, b₂, c₂)`. -/
def liftPair (p : MatchedPair) : List MatchedPair :=
  [ ⟨2 * p.a,     2 * p.b1,     2 * p.c1,     2 * p.b1 + 1, 2 * p.c1 + 1⟩,
    ⟨2 * p.a + 1, 2 * p.b2,     2 * p.c2 + 1, 2 * p.b2 + 1, 2 * p.c2⟩ ]

/-- Modified doubling lift for the top pair (`p.a = N`), replacing `2N + 1` with `1`. -/
def liftTopPair (p : MatchedPair) : List MatchedPair :=
  [ ⟨2 * p.a, 2 * p.b1, 2 * p.c1,     2 * p.b1 + 1, 2 * p.c1 + 1⟩,
    ⟨1,       2 * p.b2, 2 * p.b2 + 1, 2 * p.c2,     2 * p.c2 + 1⟩ ]

theorem liftPair_valid {p : MatchedPair} (hp : p.Valid) :
    ∀ q ∈ liftPair p, q.Valid := by
  obtain ⟨h1, h2⟩ := hp
  intro q hq
  simp only [liftPair, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · constructor
    · have := two_mul_xor_two_mul_add_one p.a p.b1 0 0 (by omega) (by omega)
      simpa [h1] using this
    · have := two_mul_xor_two_mul_add_one p.a p.b1 0 1 (by omega) (by omega)
      simpa [h1] using this
  · constructor
    · have := two_mul_xor_two_mul_add_one p.a p.b2 1 0 (by omega) (by omega)
      simpa [h2] using this
    · have := two_mul_xor_two_mul_add_one p.a p.b2 1 1 (by omega) (by omega)
      simpa [h2] using this

theorem liftTopPair_valid {p : MatchedPair} (hp : p.Valid) :
    ∀ q ∈ liftTopPair p, q.Valid := by
  obtain ⟨h1, _⟩ := hp
  intro q hq
  simp only [liftTopPair, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · constructor
    · have := two_mul_xor_two_mul_add_one p.a p.b1 0 0 (by omega) (by omega)
      simpa [h1] using this
    · have := two_mul_xor_two_mul_add_one p.a p.b1 0 1 (by omega) (by omega)
      simpa [h1] using this
  · constructor
    · exact xor_one_even p.b2
    · exact xor_one_even p.c2

theorem ind_two_mul_pair (x y : Nat) :
    (if x = 2 * y then 1 else 0) + (if x = 2 * y + 1 then 1 else 0) =
    if x / 2 = y then 1 else 0 := by
  split <;> split <;> split <;> omega

theorem countInPairs_liftPair (x : Nat) (p : MatchedPair) :
    countInPairs x (liftPair p) = countInPair (x / 2) p := by
  have ha := ind_two_mul_pair x p.a
  have hb1 := ind_two_mul_pair x p.b1
  have hc1 := ind_two_mul_pair x p.c1
  have hb2 := ind_two_mul_pair x p.b2
  have hc2 := ind_two_mul_pair x p.c2
  simp only [countInPairs, liftPair, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero, countInPair, countInTriple]
  omega

/-- Key multiplicity identity for `liftTopPair`: compared to `liftPair`, it removes
two copies of `2 * p.a + 1` and adds two copies of `1`. -/
theorem countInPairs_liftTopPair (x : Nat) (p : MatchedPair) :
    countInPairs x (liftTopPair p) + (if x = 2 * p.a + 1 then 2 else 0) =
    countInPair (x / 2) p + (if x = 1 then 2 else 0) := by
  have h1 : countInPairs x (liftPair p) = countInPair (x / 2) p := countInPairs_liftPair x p
  rw [← h1]
  simp only [countInPairs, liftTopPair, liftPair, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero, countInPair, countInTriple]
  have h_top : (if x = 2 * p.a + 1 then 1 else 0) + (if x = 2 * p.a + 1 then 1 else 0) =
      if x = 2 * p.a + 1 then 2 else 0 := by split <;> omega
  have h_one : (if x = 1 then 1 else 0) + (if x = 1 then 1 else 0) =
      if x = 1 then 2 else 0 := by split <;> omega
  omega

theorem countInPairs_flatMap_liftPair (x : Nat) (ps : List MatchedPair) :
    countInPairs x (ps.flatMap liftPair) = countInPairs (x / 2) ps := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    rw [List.flatMap_cons, countInPairs_append, countInPairs_liftPair, ih, countInPairs_cons]

/-- Binary recursive construction of a matched 2-regular XOR-triple cover of `{1, ..., 3m}`. -/
def buildMatchedPairs (m : Nat) : List MatchedPair :=
  if h0 : m = 0 then []
  else if h1 : m = 1 then [⟨3, 1, 2, 1, 2⟩]
  else if m % 2 = 0 then
    match buildMatchedPairs (m / 2) with
    | [] => []
    | p1 :: rest => liftTopPair p1 ++ rest.flatMap liftPair
  else
    let N := 3 * (m / 2)
    ⟨2 * N + 3, 1, 2 * N + 2, 1, 2 * N + 2⟩ :: (buildMatchedPairs (m / 2)).flatMap liftPair
termination_by m
decreasing_by
  all_goals omega

/-- **Standalone Theorem (Matched 2-Regular XOR-Triple Cover of `{1, ..., 3m}`)**:
For every `m ≥ 1`, `buildMatchedPairs m` consists of valid XOR-triples covering
every integer in `{1, ..., 3m}` exactly twice, with head shared element `3m`. -/
theorem buildMatchedPairs_spec (m : Nat) (hm : m ≥ 1) :
    (∀ p ∈ buildMatchedPairs m, p.Valid) ∧
    (∀ x : Nat, countInPairs x (buildMatchedPairs m) = if 1 ≤ x ∧ x ≤ 3 * m then 2 else 0) ∧
    (∃ p rest, buildMatchedPairs m = p :: rest ∧ p.a = 3 * m) := by
  -- Strong induction on m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h1 : m = 1
    · subst h1
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        simp only [buildMatchedPairs, show (1 : Nat) ≠ 0 by omega, ↓reduceDIte,
          List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        exact ⟨by decide, by decide⟩
      · intro x
        simp only [buildMatchedPairs, show (1 : Nat) ≠ 0 by omega, ↓reduceDIte,
          countInPairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          Nat.add_zero, countInPair, countInTriple]
        split <;> split <;> split <;> split <;> omega
      · refine ⟨⟨3, 1, 2, 1, 2⟩, [], ?_, rfl⟩
        simp [buildMatchedPairs]
    · have hm2 : m ≥ 2 := by omega
      have hhalf_lt : m / 2 < m := by omega
      have hhalf_ge : m / 2 ≥ 1 := by omega
      obtain ⟨hvalid_h, hcnt_h, p1, rest, heq_h, ha1⟩ := ih (m / 2) hhalf_lt hhalf_ge
      have hne0 : m ≠ 0 := by omega
      by_cases heven : m % 2 = 0
      · have hdef : buildMatchedPairs m = liftTopPair p1 ++ rest.flatMap liftPair := by
          rw [buildMatchedPairs]
          simp [hne0, h1, heven, heq_h]
        have h3m : 3 * m = 2 * (3 * (m / 2)) := by omega
        refine ⟨?_, ?_, ?_⟩
        · rw [hdef]
          intro q hq
          rw [List.mem_append] at hq
          rcases hq with hq | hq
          · exact liftTopPair_valid (hvalid_h p1 (by rw [heq_h]; exact List.mem_cons_self ..)) q hq
          · obtain ⟨p, hp, hqp⟩ := List.mem_flatMap.mp hq
            exact liftPair_valid (hvalid_h p (by rw [heq_h]; exact List.mem_cons_of_mem _ hp)) q hqp
        · intro x
          rw [hdef, countInPairs_append, countInPairs_flatMap_liftPair]
          have htop := countInPairs_liftTopPair x p1
          have hsum_h : countInPair (x / 2) p1 + countInPairs (x / 2) rest =
              if 1 ≤ x / 2 ∧ x / 2 ≤ 3 * (m / 2) then 2 else 0 := by
            have := hcnt_h (x / 2)
            rw [heq_h, countInPairs_cons] at this
            exact this
          rw [ha1] at htop
          have hgoal : (if 1 ≤ x / 2 ∧ x / 2 ≤ 3 * (m / 2) then 2 else 0) +
              (if x = 1 then 2 else 0) =
              (if 1 ≤ x ∧ x ≤ 3 * m then 2 else 0) +
              (if x = 2 * (3 * (m / 2)) + 1 then 2 else 0) := by
            split <;> split <;> split <;> split <;> omega
          omega
        · refine ⟨⟨2 * p1.a, 2 * p1.b1, 2 * p1.c1, 2 * p1.b1 + 1, 2 * p1.c1 + 1⟩,
            ⟨1, 2 * p1.b2, 2 * p1.b2 + 1, 2 * p1.c2, 2 * p1.c2 + 1⟩ :: rest.flatMap liftPair,
            ?_, ?_⟩
          · rw [hdef]; rfl
          · dsimp; omega
      · -- Odd case: m = 2 * (m / 2) + 1
        have hdef : buildMatchedPairs m =
            ⟨2 * (3 * (m / 2)) + 3, 1, 2 * (3 * (m / 2)) + 2, 1, 2 * (3 * (m / 2)) + 2⟩ ::
            (buildMatchedPairs (m / 2)).flatMap liftPair := by
          rw [buildMatchedPairs]
          simp [hne0, h1, heven]
        have h3m : 3 * m = 2 * (3 * (m / 2)) + 3 := by omega
        refine ⟨?_, ?_, ?_⟩
        · rw [hdef]
          intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · have hmain : (2 * (3 * (m / 2)) + 3) ^^^ 1 = 2 * (3 * (m / 2)) + 2 := by
              have hxor := xor_one_even (3 * (m / 2) + 1)
              have hA : 2 * (3 * (m / 2) + 1) = 2 * (3 * (m / 2)) + 2 := by omega
              rw [hA] at hxor
              have hB : 2 * (3 * (m / 2)) + 2 + 1 = 2 * (3 * (m / 2)) + 3 := by omega
              rw [hB] at hxor
              calc (2 * (3 * (m / 2)) + 3) ^^^ 1
                  = (1 ^^^ (2 * (3 * (m / 2)) + 2)) ^^^ 1 := by rw [hxor]
                _ = ((2 * (3 * (m / 2)) + 2) ^^^ 1) ^^^ 1 := by rw [Nat.xor_comm 1]
                _ = (2 * (3 * (m / 2)) + 2) ^^^ (1 ^^^ 1) := Nat.xor_assoc ..
                _ = 2 * (3 * (m / 2)) + 2 := by rw [Nat.xor_self, Nat.xor_zero]
            exact ⟨hmain, hmain⟩
          · obtain ⟨p, hp, hqp⟩ := List.mem_flatMap.mp hq
            exact liftPair_valid (hvalid_h p hp) q hqp
        · intro x
          rw [hdef, countInPairs_cons, countInPairs_flatMap_liftPair, hcnt_h (x / 2)]
          simp only [countInPair, countInTriple]
          have hI1 : (if x = 2 * (3 * (m / 2)) + 3 then 1 else 0) + (if x = 2 * (3 * (m / 2)) + 3 then 1 else 0) =
              if x = 2 * (3 * (m / 2)) + 3 then 2 else 0 := by split <;> omega
          have hI2 : (if x = 1 then 1 else 0) + (if x = 1 then 1 else 0) =
              if x = 1 then 2 else 0 := by split <;> omega
          have hI3 : (if x = 2 * (3 * (m / 2)) + 2 then 1 else 0) + (if x = 2 * (3 * (m / 2)) + 2 then 1 else 0) =
              if x = 2 * (3 * (m / 2)) + 2 then 2 else 0 := by split <;> omega
          have hsum_eq : (if x = 2 * (3 * (m / 2)) + 3 then 2 else 0) +
              (if x = 1 then 2 else 0) + (if x = 2 * (3 * (m / 2)) + 2 then 2 else 0) +
              (if 1 ≤ x / 2 ∧ x / 2 ≤ 3 * (m / 2) then 2 else 0) =
              if 1 ≤ x ∧ x ≤ 3 * m then 2 else 0 := by
            split <;> split <;> split <;> split <;> split <;> omega
          omega
        · refine ⟨⟨2 * (3 * (m / 2)) + 3, 1, 2 * (3 * (m / 2)) + 2, 1, 2 * (3 * (m / 2)) + 2⟩,
            (buildMatchedPairs (m / 2)).flatMap liftPair, hdef, by dsimp; omega⟩

end TruncatedCompleteMappings

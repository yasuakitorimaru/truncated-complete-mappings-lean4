import TruncatedCompleteMappings.Basic

/-!
# Base-3 Carryless Phase-Transition Obstruction Theorem

In sharp contrast to binary XOR (where 100% of multiples of 4 admit a truncated
complete mapping), carryless base-3 addition `base3Add` exhibits a dramatic
**phase-transition gap**:

1. **Divisibility Obstruction**: For `n ≥ 2`, a truncated base-3 complete mapping
   requires `3 ∣ n`.
2. **Sharp `9/4 · 3^k` Phase-Transition Bound**: Whenever `3^k < n < 3^(k+1)`,
   any truncated base-3 complete mapping requires `4 * n ≥ 9 * 3^k`
   (forbidding the entire open interval `(3^k, (9/4) * 3^k)`, i.e. > 62.5% of every
   base-3 decade!).
-/

namespace TruncatedCompleteMappings

/-- The `k`-th base-3 digit of `x`: `(x / 3^k) % 3`. -/
def digit3 (k x : Nat) : Nat := (x / 3 ^ k) % 3

theorem base3Add_mod_three (x y : Nat) :
    base3Add x y % 3 = (x % 3 + y % 3) % 3 := by
  unfold base3Add
  split
  · rename_i h; obtain ⟨rfl, rfl⟩ := h; rfl
  · omega

theorem base3Add_div_three (x y : Nat) :
    base3Add x y / 3 = base3Add (x / 3) (y / 3) := by
  have hdef : base3Add x y =
      if h : x = 0 ∧ y = 0 then 0
      else ((x % 3 + y % 3) % 3) + 3 * base3Add (x / 3) (y / 3) := by
    rw [base3Add]
  rw [hdef]
  split
  · rename_i h; obtain ⟨rfl, rfl⟩ := h; simp [base3Add]
  · omega

/-- Key digit-level property of carryless base-3 addition. -/
theorem digit3_base3Add (k x y : Nat) :
    digit3 k (base3Add x y) = (digit3 k x + digit3 k y) % 3 := by
  induction k generalizing x y with
  | zero =>
    simp only [digit3, Nat.pow_zero, Nat.div_one]
    exact base3Add_mod_three x y
  | succ k ih =>
    simp only [digit3, Nat.pow_succ]
    have hdiv : ∀ z : Nat, z / (3 ^ k * 3) = (z / 3) / 3 ^ k := fun z => by
      rw [Nat.mul_comm, Nat.div_div_eq_div_mul]
    rw [hdiv (base3Add x y), base3Add_div_three, hdiv x, hdiv y]
    exact ih (x / 3) (y / 3)

/-! ## Pointwise counting inequality for the top base-3 digit -/

private def indEq (a x : Nat) : Nat := if x = a then 1 else 0

private theorem pointwise_base3_ineq (a b : Nat) (ha : a < 3) (hb : b < 3) :
    indEq 1 a + indEq 1 b ≤
    indEq 1 ((a + b) % 3) + 2 * indEq 2 ((a + b) % 3) + indEq 2 a + indEq 2 b := by
  unfold indEq
  match a, b, ha, hb with
  | 0, 0, _, _ => decide
  | 0, 1, _, _ => decide
  | 0, 2, _, _ => decide
  | 1, 0, _, _ => decide
  | 1, 1, _, _ => decide
  | 1, 2, _, _ => decide
  | 2, 0, _, _ => decide
  | 2, 1, _, _ => decide
  | 2, 2, _, _ => decide

private theorem sum_map_le {α : Type} (l : List α) (g h : α → Nat)
    (hle : ∀ x ∈ l, g x ≤ h x) :
    (l.map g).sum ≤ (l.map h).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := hle a (List.mem_cons_self ..)
    have ht := ih (fun x hx => hle x (List.mem_cons_of_mem a hx))
    omega

private theorem sum_map_add {α : Type} (l : List α) (g h : α → Nat) :
    (l.map (fun x => g x + h x)).sum = (l.map g).sum + (l.map h).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem sum_map_mul_const {α : Type} (l : List α) (c : Nat) (g : α → Nat) :
    (l.map (fun x => c * g x)).sum = c * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

/-- Count of `i ∈ Fin n` satisfying a predicate on `i.val`. -/
private def countFin (n : Nat) (P : Nat → Nat) : Nat :=
  ((List.finRange n).map (fun i => P i.val)).sum

private theorem countFin_succ (n : Nat) (P : Nat → Nat) :
    countFin (n + 1) P = countFin n P + P n := by
  unfold countFin
  have hperm : ((List.finRange (n + 1)).map Fin.val).Perm
      (n :: (List.finRange n).map Fin.val) := by
    have fin_inj : Function.Injective (Fin.val : Fin (n + 1) → Nat) := fun _ _ h => Fin.ext h
    have fin_inj' : Function.Injective (Fin.val : Fin n → Nat) := fun _ _ h => Fin.ext h
    have hnd1 := nodup_map_of_injective fin_inj (nodup_finRange (n + 1))
    have hnd2 : (n :: (List.finRange n).map Fin.val).Nodup := by
      rw [List.nodup_cons]
      refine ⟨?_, nodup_map_of_injective fin_inj' (nodup_finRange n)⟩
      intro hmem
      obtain ⟨i, _, hi⟩ := List.mem_map.mp hmem
      have := i.isLt; omega
    refine perm_of_nodup_iff hnd1 hnd2 ?_
    intro x
    constructor
    · intro hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      by_cases heq : i.val = n
      · rw [heq]; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨i.val, by omega⟩, List.mem_finRange _, rfl⟩)
    · intro hx
      cases hx with
      | head => exact List.mem_map.mpr ⟨⟨n, Nat.lt_succ_self n⟩, List.mem_finRange _, rfl⟩
      | tail _ hmem =>
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmem
        exact List.mem_map.mpr ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, List.mem_finRange _, rfl⟩
  have hpm := hperm.map P
  rw [List.map_map, List.map_cons, List.map_map] at hpm
  have hfold := foldr_perm (fun a b => a + b) (fun a b x => by dsimp; omega) 0 hpm
  simp only [List.sum_eq_foldr]
  have h1 : ((List.finRange (n + 1)).map (fun i => P i.val)).foldr (· + ·) 0 =
      (P n :: (List.finRange n).map (fun i => P i.val)).foldr (· + ·) 0 := hfold
  rw [h1, List.foldr_cons]
  omega

private theorem countFin_digit3_one {k n : Nat} (hn : n ≤ 3 ^ (k + 1)) :
    countFin n (fun x => indEq 1 (digit3 k x)) =
    if n ≤ 3 ^ k then 0 else if n ≤ 2 * 3 ^ k then n - 3 ^ k else 3 ^ k := by
  induction n with
  | zero => simp [countFin]
  | succ n ih =>
    rw [countFin_succ, ih (by omega)]
    have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ]; omega
    have hpos : 0 < 3 ^ k := Nat.pow_pos (by omega)
    have hdig : digit3 k n = n / 3 ^ k := by
      unfold digit3
      have : n / 3 ^ k < 3 := by
        rw [Nat.div_lt_iff_lt_mul hpos]; omega
      exact Nat.mod_eq_of_lt this
    rw [hdig]
    unfold indEq
    have hq : n / 3 ^ k = 0 ∨ n / 3 ^ k = 1 ∨ n / 3 ^ k = 2 := by
      have : n / 3 ^ k < 3 := by rw [Nat.div_lt_iff_lt_mul hpos]; omega
      omega
    have hq0 : n / 3 ^ k = 0 ↔ n < 3 ^ k := by
      constructor
      · intro h
        have hdm := Nat.div_add_mod n (3 ^ k)
        have hml := Nat.mod_lt n hpos
        rw [h, Nat.mul_zero, Nat.zero_add] at hdm
        omega
      · intro h; exact Nat.div_eq_of_lt h
    have hq1 : n / 3 ^ k = 1 ↔ 3 ^ k ≤ n ∧ n < 2 * 3 ^ k := by
      constructor
      · intro h
        have hdm := Nat.div_add_mod n (3 ^ k)
        have hml := Nat.mod_lt n hpos
        rw [h, Nat.mul_one] at hdm
        omega
      · intro ⟨h1, h2⟩
        have hlt : n / 3 ^ k < 2 := by rw [Nat.div_lt_iff_lt_mul hpos]; omega
        have hge : 1 ≤ n / 3 ^ k := by rw [Nat.le_div_iff_mul_le hpos]; omega
        omega
    by_cases hc1 : n < 3 ^ k
    · have h0 := hq0.mpr hc1
      rw [h0]; simp only [show (0 : Nat) ≠ 1 by omega, ↓reduceIte, Nat.add_zero]
      split <;> split <;> omega
    · by_cases hc2 : n < 2 * 3 ^ k
      · have h1 := hq1.mpr ⟨by omega, hc2⟩
        rw [h1]; simp only [↓reduceIte]
        by_cases hA : n + 1 ≤ 3 ^ k <;> by_cases hB : n + 1 ≤ 2 * 3 ^ k <;>
        by_cases hC : n ≤ 3 ^ k <;> by_cases hD : n ≤ 2 * 3 ^ k <;>
        simp only [hA, hB, hC, hD, ↓reduceIte] <;> omega
      · have hne1 : n / 3 ^ k ≠ 1 := fun h => by have := hq1.mp h; omega
        simp only [hne1, ↓reduceIte, Nat.add_zero]
        by_cases hA : n + 1 ≤ 3 ^ k <;> by_cases hB : n + 1 ≤ 2 * 3 ^ k <;>
        by_cases hC : n ≤ 3 ^ k <;> by_cases hD : n ≤ 2 * 3 ^ k <;>
        simp only [hA, hB, hC, hD, ↓reduceIte] <;> omega

private theorem countFin_digit3_two {k n : Nat} (hn : n ≤ 3 ^ (k + 1)) :
    countFin n (fun x => indEq 2 (digit3 k x)) =
    if n ≤ 2 * 3 ^ k then 0 else n - 2 * 3 ^ k := by
  induction n with
  | zero => simp [countFin]
  | succ n ih =>
    rw [countFin_succ, ih (by omega)]
    have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ]; omega
    have hpos : 0 < 3 ^ k := Nat.pow_pos (by omega)
    have hdig : digit3 k n = n / 3 ^ k := by
      unfold digit3
      have : n / 3 ^ k < 3 := by rw [Nat.div_lt_iff_lt_mul hpos]; omega
      exact Nat.mod_eq_of_lt this
    rw [hdig]
    unfold indEq
    have hq2 : n / 3 ^ k = 2 ↔ 2 * 3 ^ k ≤ n := by
      constructor
      · intro h
        have hdm := Nat.div_add_mod n (3 ^ k)
        rw [h] at hdm
        omega
      · intro hge
        have hlt : n / 3 ^ k < 3 := by rw [Nat.div_lt_iff_lt_mul hpos]; omega
        have h2 : 2 ≤ n / 3 ^ k := by rw [Nat.le_div_iff_mul_le hpos]; omega
        omega
    by_cases hc : 2 * 3 ^ k ≤ n
    · have h2 := hq2.mpr hc
      rw [h2]; simp only [↓reduceIte]
      split <;> split <;> omega
    · have hne2 : n / 3 ^ k ≠ 2 := fun h => hc (hq2.mp h)
      simp only [hne2, ↓reduceIte, Nat.add_zero]
      split <;> split <;> omega

/-- **Theorem 2B (Base-3 Phase-Transition Obstruction)**:
Whenever `3^k < n < 3^(k+1)`, if `{0, ..., n - 1}` admits a truncated base-3
carryless complete mapping, then `4 * n ≥ 9 * 3^k` (equivalently `n ≥ (9/4) * 3^k`).
In particular, no integer in the open interval `(3^k, (9/4) * 3^k)` ever admits one. -/
theorem base3_phase_transition_bound {k n : Nat}
    (hlo : 3 ^ k < n) (hhi : n < 3 ^ (k + 1)) (M : Base3CompleteMapping n) :
    4 * n ≥ 9 * 3 ^ k := by
  have hsum_ineq :
      ((List.finRange n).map (fun i =>
        indEq 1 (digit3 k i.val) + indEq 1 (digit3 k (M.f i).val))).sum ≤
      ((List.finRange n).map (fun i =>
        indEq 1 (digit3 k (base3Add i.val (M.f i).val)) +
        2 * indEq 2 (digit3 k (base3Add i.val (M.f i).val)) +
        indEq 2 (digit3 k i.val) +
        indEq 2 (digit3 k (M.f i).val))).sum := by
    apply sum_map_le
    intro i _
    rw [digit3_base3Add]
    exact pointwise_base3_ineq (digit3 k i.val) (digit3 k (M.f i).val)
      (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
  -- Rewrite LHS and RHS using bijectivity of M.f and M.add3_bij
  have hL : ((List.finRange n).map (fun i =>
        indEq 1 (digit3 k i.val) + indEq 1 (digit3 k (M.f i).val))).sum =
      countFin n (fun x => indEq 1 (digit3 k x)) +
      countFin n (fun x => indEq 1 (digit3 k x)) := by
    rw [sum_map_add]
    congr 1
    exact sum_map_finRange_of_bijective M.f_bij (fun i => indEq 1 (digit3 k i.val))
  have hR : ((List.finRange n).map (fun i =>
        indEq 1 (digit3 k (base3Add i.val (M.f i).val)) +
        2 * indEq 2 (digit3 k (base3Add i.val (M.f i).val)) +
        indEq 2 (digit3 k i.val) +
        indEq 2 (digit3 k (M.f i).val))).sum =
      countFin n (fun x => indEq 1 (digit3 k x)) +
      2 * countFin n (fun x => indEq 2 (digit3 k x)) +
      countFin n (fun x => indEq 2 (digit3 k x)) +
      countFin n (fun x => indEq 2 (digit3 k x)) := by
    rw [sum_map_add, sum_map_add, sum_map_add, sum_map_mul_const]
    have h1 := sum_map_finRange_of_bijective M.add3_bij (fun i => indEq 1 (digit3 k i.val))
    have h2 := sum_map_finRange_of_bijective M.add3_bij (fun i => indEq 2 (digit3 k i.val))
    have h3 := sum_map_finRange_of_bijective M.f_bij (fun i => indEq 2 (digit3 k i.val))
    dsimp at h1 h2 h3
    rw [h1, h2, h3]
    rfl
  rw [hL, hR, countFin_digit3_one (by omega), countFin_digit3_two (by omega)] at hsum_ineq
  by_cases hmid : n ≤ 2 * 3 ^ k
  · simp [show ¬(n ≤ 3 ^ k) by omega, hmid] at hsum_ineq
    omega
  · simp [show ¬(n ≤ 3 ^ k) by omega, hmid] at hsum_ineq
    omega

/-! ## Global Base-3 Divisibility Obstruction (`3 ∣ n` for `n ≥ 2`) -/

/-- Sum of `k`-th base-3 digits over `0..n-1` modulo 3 must vanish if `Base3CompleteMapping n` exists. -/
theorem base3_digit_sum_mod_three {n : Nat} (M : Base3CompleteMapping n) (k : Nat) :
    countFin n (digit3 k) % 3 = 0 := by
  -- For every i, digit3 k (base3Add i (f i)) ≡ digit3 k i + digit3 k (f i) (mod 3)
  have hmod_sum : ∀ l : List (Fin n),
      (l.map (fun i => digit3 k (base3Add i.val (M.f i).val))).sum % 3 =
      ((l.map (fun i => digit3 k i.val)).sum + (l.map (fun i => digit3 k (M.f i).val)).sum) % 3 := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [Nat.add_mod, digit3_base3Add, ih]
      omega
  have h1 := hmod_sum (List.finRange n)
  have hA := sum_map_finRange_of_bijective M.add3_bij (fun i => digit3 k i.val)
  have hB := sum_map_finRange_of_bijective M.f_bij (fun i => digit3 k i.val)
  dsimp at hA hB
  rw [hA, hB] at h1
  unfold countFin
  omega

private theorem countFin_add_constant_digit3 (k m : Nat) :
    countFin ((m + 1) * 3 ^ k) (digit3 k) =
    countFin (m * 3 ^ k) (digit3 k) + 3 ^ k * (m % 3) := by
  have haux : ∀ j : Nat, j ≤ 3 ^ k →
      countFin (m * 3 ^ k + j) (digit3 k) = countFin (m * 3 ^ k) (digit3 k) + j * (m % 3) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hsucc : m * 3 ^ k + (j + 1) = (m * 3 ^ k + j) + 1 := by omega
      rw [hsucc, countFin_succ, ih (by omega)]
      have hdig : digit3 k (m * 3 ^ k + j) = m % 3 := by
        unfold digit3
        have hpos : 0 < 3 ^ k := Nat.pow_pos (by omega)
        have hdiv : (m * 3 ^ k + j) / 3 ^ k = m := by
          rw [Nat.add_comm, Nat.add_mul_div_right j m hpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
        rw [hdiv]
      rw [hdig]
      have hmul : (j + 1) * (m % 3) = j * (m % 3) + m % 3 := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
  have h := haux (3 ^ k) (Nat.le_refl _)
  have hmul : (m + 1) * 3 ^ k = m * 3 ^ k + 3 ^ k := by rw [Nat.add_mul, Nat.one_mul]
  rw [hmul]
  exact h

private theorem countFin_mul_pow3_mod3 (k : Nat) (hk : k ≥ 1) (m : Nat) :
    countFin (m * 3 ^ k) (digit3 k) % 3 = 0 := by
  induction m with
  | zero => rw [Nat.zero_mul]; rfl
  | succ m ih =>
    rw [countFin_add_constant_digit3]
    have hdiv3 : 3 ^ k % 3 = 0 := by
      cases k with
      | zero => omega
      | succ k' =>
        rw [Nat.pow_succ]
        exact Nat.mul_mod_left (3 ^ k') 3
    have hmul0 : (3 ^ k * (m % 3)) % 3 = 0 := by
      rw [Nat.mul_mod, hdiv3]; simp
    omega

private theorem countFin_zero_digit_three_mul (q : Nat) :
    countFin (3 * q) (digit3 0) % 3 = 0 := by
  induction q with
  | zero => simp [countFin]
  | succ q ih =>
    have h1 : 3 * (q + 1) = 3 * q + 3 := by omega
    rw [h1, countFin_succ, countFin_succ, countFin_succ]
    have hd0 : digit3 0 (3 * q) = 0 := by unfold digit3; simp
    have hd1 : digit3 0 (3 * q + 1) = 1 := by unfold digit3; simp
    have hd2 : digit3 0 (3 * q + 2) = 2 := by unfold digit3; simp
    rw [hd0, hd1, hd2]
    omega

private theorem factor_pow3 (x : Nat) (hx : x ≥ 1) :
    ∃ k m : Nat, x = m * 3 ^ k ∧ m % 3 ≠ 0 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h3 : x % 3 = 0
    · obtain ⟨k, m, heq, hne⟩ := ih (x / 3) (by omega) (by omega)
      refine ⟨k + 1, m, ?_, hne⟩
      rw [Nat.pow_succ, ← Nat.mul_assoc, ← heq]
      omega
    · exact ⟨0, x, by simp, h3⟩

/-- **Theorem 2A (Base-3 Divisibility Obstruction)**:
For every `n ≥ 2`, if `{0, ..., n - 1}` admits a truncated base-3 carryless
complete mapping, then `3 ∣ n`. -/
theorem base3_divisible_by_three {n : Nat} (hn : n ≥ 2) (M : Base3CompleteMapping n) :
    3 ∣ n := by
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · exact ⟨n / 3, by omega⟩
  · exfalso
    obtain ⟨k, m, heq, hne⟩ := factor_pow3 (n - 1) (by omega)
    have hk : k ≥ 1 := by
      by_cases hk0 : k = 0
      · subst hk0; simp at heq; omega
      · omega
    have hn_eq : n = m * 3 ^ k + 1 := by omega
    have hsum0 := base3_digit_sum_mod_three M k
    rw [hn_eq, countFin_succ] at hsum0
    have hmul0 := countFin_mul_pow3_mod3 k hk m
    have hdig : digit3 k (m * 3 ^ k) = m % 3 := by
      unfold digit3
      have hpos : 0 < 3 ^ k := Nat.pow_pos (by omega)
      rw [Nat.mul_div_cancel m hpos]
    rw [hdig] at hsum0
    omega
  · exfalso
    have hsum0 := base3_digit_sum_mod_three M 0
    have hn_eq : n = 3 * (n / 3) + 2 := by omega
    rw [hn_eq, countFin_succ, countFin_succ] at hsum0
    have hq0 := countFin_zero_digit_three_mul (n / 3)
    have hd0 : digit3 0 (3 * (n / 3)) = 0 := by unfold digit3; simp
    have hd1 : digit3 0 (3 * (n / 3) + 1) = 1 := by unfold digit3; simp
    rw [hd0, hd1] at hsum0
    omega

end TruncatedCompleteMappings

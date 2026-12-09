import TruncatedCompleteMappings.Basic

/-!
# Necessity of `n = 0 ∨ n = 1 ∨ 4 ∣ n` for Truncated XOR-Complete Mappings

If `f : Fin n → Fin n` is a truncated XOR-complete mapping, then the XOR of all
elements of `{0, ..., n - 1}` must vanish, which happens if and only if
`n = 0`, `n = 1`, or `4 ∣ n`.
-/

namespace TruncatedCompleteMappings

/-- Bitwise XOR of all elements of a list of natural numbers. -/
def xorList (l : List Nat) : Nat :=
  l.foldr (· ^^^ ·) 0

theorem xorList_perm {l₁ l₂ : List Nat} (h : l₁.Perm l₂) :
    xorList l₁ = xorList l₂ :=
  foldr_perm (fun a b => a ^^^ b) (fun a b x => by
    dsimp
    rw [← Nat.xor_assoc, Nat.xor_comm a b, Nat.xor_assoc]) 0 h

theorem xorList_map_xor {α : Type} (l : List α) (g h : α → Nat) :
    xorList (l.map (fun x => g x ^^^ h x)) =
    xorList (l.map g) ^^^ xorList (l.map h) := by
  induction l with
  | nil => simp [xorList]
  | cons a t ih =>
    simp only [xorList, List.map_cons, List.foldr_cons] at ih ⊢
    rw [ih]
    calc (g a ^^^ h a) ^^^ (xorList (t.map g) ^^^ xorList (t.map h))
        = g a ^^^ (h a ^^^ (xorList (t.map g) ^^^ xorList (t.map h))) := Nat.xor_assoc ..
      _ = g a ^^^ ((h a ^^^ xorList (t.map g)) ^^^ xorList (t.map h)) := by rw [Nat.xor_assoc]
      _ = g a ^^^ ((xorList (t.map g) ^^^ h a) ^^^ xorList (t.map h)) := by rw [Nat.xor_comm (h a)]
      _ = g a ^^^ (xorList (t.map g) ^^^ (h a ^^^ xorList (t.map h))) := by rw [Nat.xor_assoc]
      _ = (g a ^^^ xorList (t.map g)) ^^^ (h a ^^^ xorList (t.map h)) := by rw [← Nat.xor_assoc]

/-- `xorList` of `[0, 1, ..., n - 1]`. -/
def xorRange : Nat → Nat
  | 0 => 0
  | n + 1 => xorRange n ^^^ n

private theorem fin_val_inj {n : Nat} : Function.Injective (Fin.val : Fin n → Nat) :=
  fun _ _ h => Fin.ext h

theorem xorList_finRange_eq_xorRange (n : Nat) :
    xorList ((List.finRange n).map Fin.val) = xorRange n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hperm : ((List.finRange (n + 1)).map Fin.val).Perm
        (n :: (List.finRange n).map Fin.val) := by
      have hnd1 : ((List.finRange (n + 1)).map Fin.val).Nodup :=
        nodup_map_of_injective fin_val_inj (nodup_finRange (n + 1))
      have hnd2 : (n :: (List.finRange n).map Fin.val).Nodup := by
        rw [List.nodup_cons]
        refine ⟨?_, nodup_map_of_injective fin_val_inj (nodup_finRange n)⟩
        intro hmem
        obtain ⟨i, _, hi⟩ := List.mem_map.mp hmem
        have := i.isLt
        omega
      refine perm_of_nodup_iff hnd1 hnd2 ?_
      intro x
      constructor
      · intro hx
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
        by_cases heq : i.val = n
        · rw [heq]; exact List.mem_cons_self ..
        · apply List.mem_cons_of_mem
          exact List.mem_map.mpr ⟨⟨i.val, by omega⟩, List.mem_finRange _, rfl⟩
      · intro hx
        cases hx with
        | head =>
          exact List.mem_map.mpr ⟨⟨n, Nat.lt_succ_self n⟩, List.mem_finRange _, rfl⟩
        | tail _ hmem =>
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmem
          exact List.mem_map.mpr ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, List.mem_finRange _, rfl⟩
    rw [xorList_perm hperm]
    simp only [xorList, List.foldr_cons]
    change n ^^^ xorList ((List.finRange n).map Fin.val) = xorRange n ^^^ n
    rw [ih, Nat.xor_comm]

theorem xor_lt_two {r₁ r₂ : Nat} (hr₁ : r₁ < 2) (hr₂ : r₂ < 2) : r₁ ^^^ r₂ < 2 := by
  match r₁, r₂, hr₁, hr₂ with
  | 0, 0, _, _ => decide
  | 0, 1, _, _ => decide
  | 1, 0, _, _ => decide
  | 1, 1, _, _ => decide

theorem testBit_zero_two_mul_add (a r : Nat) (hr : r < 2) :
    (2 * a + r).testBit 0 = decide (r = 1) := by
  rw [Nat.testBit_zero]
  match r, hr with
  | 0, _ =>
    have : (2 * a + 0) % 2 = 0 := by omega
    rw [this]
  | 1, _ =>
    have : (2 * a + 1) % 2 = 1 := by omega
    rw [this]

theorem two_mul_xor_two_mul_add_one (a b : Nat) (r₁ r₂ : Nat) (hr₁ : r₁ < 2) (hr₂ : r₂ < 2) :
    (2 * a + r₁) ^^^ (2 * b + r₂) = 2 * (a ^^^ b) + (r₁ ^^^ r₂) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  have hxr : r₁ ^^^ r₂ < 2 := xor_lt_two hr₁ hr₂
  match i with
  | 0 =>
    rw [testBit_zero_two_mul_add a r₁ hr₁,
        testBit_zero_two_mul_add b r₂ hr₂,
        testBit_zero_two_mul_add (a ^^^ b) (r₁ ^^^ r₂) hxr]
    match r₁, r₂, hr₁, hr₂ with
    | 0, 0, _, _ => decide
    | 0, 1, _, _ => decide
    | 1, 0, _, _ => decide
    | 1, 1, _, _ => decide
  | i + 1 =>
    have hdiv1 : (2 * a + r₁) / 2 = a := by omega
    have hdiv2 : (2 * b + r₂) / 2 = b := by omega
    have hdiv3 : (2 * (a ^^^ b) + (r₁ ^^^ r₂)) / 2 = a ^^^ b := by omega
    rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, hdiv1, hdiv2, hdiv3, Nat.testBit_xor]

theorem four_mul_xor_add (a b r₁ r₂ : Nat) (hr₁ : r₁ < 4) (hr₂ : r₂ < 4) :
    (4 * a + r₁) ^^^ (4 * b + r₂) = 4 * (a ^^^ b) + (r₁ ^^^ r₂) := by
  have h1 : 4 * a + r₁ = 2 * (2 * a + r₁ / 2) + r₁ % 2 := by omega
  have h2 : 4 * b + r₂ = 2 * (2 * b + r₂ / 2) + r₂ % 2 := by omega
  rw [h1, h2, two_mul_xor_two_mul_add_one _ _ _ _ (by omega) (by omega),
      two_mul_xor_two_mul_add_one _ _ _ _ (by omega) (by omega)]
  have h3 : r₁ ^^^ r₂ = 2 * ((r₁ / 2) ^^^ (r₂ / 2)) + ((r₁ % 2) ^^^ (r₂ % 2)) := by
    have hstep := two_mul_xor_two_mul_add_one (r₁ / 2) (r₂ / 2) (r₁ % 2) (r₂ % 2)
      (by omega) (by omega)
    have hr1' : 2 * (r₁ / 2) + r₁ % 2 = r₁ := by omega
    have hr2' : 2 * (r₂ / 2) + r₂ % 2 = r₂ := by omega
    rw [hr1', hr2'] at hstep
    exact hstep
  omega

theorem xor_even_succ (m : Nat) : (2 * m) ^^^ (2 * m + 1) = 1 := by
  have h := two_mul_xor_two_mul_add_one m m 0 1 (by omega) (by omega)
  simpa using h

theorem xor_one_even (m : Nat) : 1 ^^^ (2 * m) = 2 * m + 1 := by
  have h := two_mul_xor_two_mul_add_one 0 m 1 0 (by omega) (by omega)
  simpa using h

theorem xorRange_four_mul (k : Nat) : xorRange (4 * k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h4 : 4 * (k + 1) = 4 * k + 4 := by omega
    rw [h4]
    simp only [xorRange]
    rw [ih, Nat.zero_xor]
    have h1 : (4 * k) ^^^ (4 * k + 1) = 1 := by
      have := xor_even_succ (2 * k)
      have heq : 2 * (2 * k) = 4 * k := by omega
      rw [heq] at this
      exact this
    rw [h1]
    have h2 : 1 ^^^ (4 * k + 2) = 4 * k + 3 := by
      have := xor_one_even (2 * k + 1)
      have heq1 : 2 * (2 * k + 1) = 4 * k + 2 := by omega
      rw [heq1] at this
      exact this
    rw [h2, Nat.xor_self]

theorem xorRange_eq_zero_iff (n : Nat) :
    xorRange n = 0 ↔ n = 0 ∨ n = 1 ∨ 4 ∣ n := by
  constructor
  · intro h
    have hmod : n = 4 * (n / 4) + n % 4 := by omega
    have hr : n % 4 < 4 := Nat.mod_lt n (by omega)
    generalize hk_eq : n / 4 = k at hmod
    generalize hr_eq : n % 4 = r at hmod hr
    have hbase := xorRange_four_mul k
    match r, hr with
    | 0, _ =>
      right; right; exact ⟨k, by omega⟩
    | 1, _ =>
      have : xorRange n = 4 * k := by
        rw [hmod]; simp [xorRange, hbase]
      rw [this] at h
      right; left; omega
    | 2, _ =>
      have : xorRange n = 1 := by
        rw [hmod]; simp only [xorRange, hbase, Nat.zero_xor]
        have := xor_even_succ (2 * k)
        have heq : 2 * (2 * k) = 4 * k := by omega
        rw [heq] at this
        exact this
      rw [this] at h
      omega
    | 3, _ =>
      have : xorRange n = 4 * k + 3 := by
        rw [hmod]; simp only [xorRange, hbase, Nat.zero_xor]
        have h1 : (4 * k) ^^^ (4 * k + 1) = 1 := by
          have := xor_even_succ (2 * k)
          have heq : 2 * (2 * k) = 4 * k := by omega
          rw [heq] at this
          exact this
        rw [h1]
        have := xor_one_even (2 * k + 1)
        have heq1 : 2 * (2 * k + 1) = 4 * k + 2 := by omega
        rw [heq1] at this
        exact this
      rw [this] at h
      omega
  · rintro (rfl | rfl | ⟨k, rfl⟩)
    · rfl
    · rfl
    · exact xorRange_four_mul k

/-- **Necessity**: If `{0, ..., n - 1}` admits a truncated XOR-complete mapping,
then `n = 0`, `n = 1`, or `4 ∣ n`. -/
theorem xor_complete_mapping_necessity {n : Nat} (M : XorCompleteMapping n) :
    n = 0 ∨ n = 1 ∨ 4 ∣ n := by
  rw [← xorRange_eq_zero_iff]
  have hf_perm : ((List.finRange n).map (fun i => (M.f i).val)).Perm
      ((List.finRange n).map Fin.val) := by
    have hp := (map_finRange_perm_of_bijective M.f_bij).map Fin.val
    simpa [List.map_map] using hp
  have hx_perm : ((List.finRange n).map (fun i => i.val ^^^ (M.f i).val)).Perm
      ((List.finRange n).map Fin.val) := by
    have hp := (map_finRange_perm_of_bijective M.xor_bij).map Fin.val
    simpa [List.map_map] using hp
  have hsum : xorRange n = xorRange n ^^^ xorRange n := by
    calc xorRange n
        = xorList ((List.finRange n).map Fin.val) := (xorList_finRange_eq_xorRange n).symm
      _ = xorList ((List.finRange n).map (fun i => i.val ^^^ (M.f i).val)) :=
          (xorList_perm hx_perm).symm
      _ = xorList ((List.finRange n).map Fin.val) ^^^
          xorList ((List.finRange n).map (fun i => (M.f i).val)) :=
          xorList_map_xor (List.finRange n) Fin.val (fun i => (M.f i).val)
      _ = xorList ((List.finRange n).map Fin.val) ^^^
          xorList ((List.finRange n).map Fin.val) := by rw [xorList_perm hf_perm]
      _ = xorRange n ^^^ xorRange n := by rw [xorList_finRange_eq_xorRange]
  rw [Nat.xor_self] at hsum
  exact hsum

end TruncatedCompleteMappings

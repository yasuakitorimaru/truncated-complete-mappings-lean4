/-!
# Basic Definitions and Finite-Bijection Utilities

Core definitions of truncated XOR-complete mappings (base 2) and truncated
base-3 carryless complete mappings, together with reusable lemmas on bijections
of `Fin n` and permutation invariance of folds.
-/

namespace TruncatedCompleteMappings

/-- A function `f : α → β` is bijective if it is both injective and surjective. -/
def Bijective {α β : Type} (f : α → β) : Prop :=
  Function.Injective f ∧ Function.Surjective f

/-- A truncated XOR-complete mapping on `{0, 1, ..., n - 1}`:
a bijection `f : Fin n → Fin n` such that `i ↦ i.val ^^^ (f i).val` stays
below `n` and is also a bijection `Fin n → Fin n`. -/
structure XorCompleteMapping (n : Nat) where
  f : Fin n → Fin n
  f_bij : Bijective f
  xor_lt : ∀ i : Fin n, (i.val ^^^ (f i).val) < n
  xor_bij : Bijective (fun i : Fin n => (⟨i.val ^^^ (f i).val, xor_lt i⟩ : Fin n))

/-- Carryless (digitwise mod 3) addition in base 3. -/
def base3Add (x y : Nat) : Nat :=
  if h : x = 0 ∧ y = 0 then 0
  else ((x % 3 + y % 3) % 3) + 3 * base3Add (x / 3) (y / 3)
termination_by x + y
decreasing_by
  have hne : x ≠ 0 ∨ y ≠ 0 := by
    by_cases hx : x = 0
    · right; intro hy; exact h ⟨hx, hy⟩
    · left; exact hx
  omega

/-- A truncated base-3 carryless complete mapping on `{0, 1, ..., n - 1}`. -/
structure Base3CompleteMapping (n : Nat) where
  f : Fin n → Fin n
  f_bij : Bijective f
  add3_lt : ∀ i : Fin n, base3Add i.val (f i).val < n
  add3_bij : Bijective (fun i : Fin n => (⟨base3Add i.val (f i).val, add3_lt i⟩ : Fin n))

/-! ## Permutation invariance of folds and `List.finRange` lemmas -/

theorem foldr_perm {α β : Type} (op : α → β → β)
    (hcomm : ∀ a b x, op a (op b x) = op b (op a x))
    (init : β) {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    l₁.foldr op init = l₂.foldr op init := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [List.foldr, ih]
  | swap a b l => simp [List.foldr, hcomm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem nodup_finRange (n : Nat) : (List.finRange n).Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hij heq
  have hval : (List.finRange n)[i].val = (List.finRange n)[j].val := congrArg Fin.val heq
  simp [List.getElem_finRange] at hval
  omega

theorem nodup_map_of_injective {α β : Type} {f : α → β} (hf : Function.Injective f)
    {l : List α} (hnd : l.Nodup) : (l.map f).Nodup :=
  List.Pairwise.map f (fun _ _ hne heq => hne (hf heq)) hnd

theorem count_eq_one_of_nodup_mem {α : Type} [DecidableEq α]
    {l : List α} (hnd : l.Nodup) {x : α} (hx : x ∈ l) : l.count x = 1 := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.count_cons]
    cases hx with
    | head =>
      have h0 : t.count x = 0 := List.count_eq_zero.mpr hnd.1
      simp [h0]
    | tail _ ht =>
      have hne : a ≠ x := fun heq => hnd.1 (heq ▸ ht)
      have hbeq : (a == x) = false := beq_false_of_ne hne
      simp [hbeq, ih hnd.2 ht]

theorem perm_of_nodup_iff {α : Type} [DecidableEq α]
    {l₁ l₂ : List α} (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (hext : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁.Perm l₂ := by
  rw [List.perm_iff_count]
  intro x
  by_cases hx : x ∈ l₁
  · have hx2 : x ∈ l₂ := (hext x).mp hx
    rw [count_eq_one_of_nodup_mem h₁ hx, count_eq_one_of_nodup_mem h₂ hx2]
  · have hx2 : x ∉ l₂ := fun h => hx ((hext x).mpr h)
    rw [List.count_eq_zero.mpr hx, List.count_eq_zero.mpr hx2]

theorem map_finRange_perm_of_bijective {n : Nat} {f : Fin n → Fin n}
    (hf : Bijective f) :
    ((List.finRange n).map f).Perm (List.finRange n) := by
  have hnd1 : ((List.finRange n).map f).Nodup :=
    nodup_map_of_injective hf.1 (nodup_finRange n)
  have hnd2 : (List.finRange n).Nodup := nodup_finRange n
  refine perm_of_nodup_iff hnd1 hnd2 ?_
  intro y
  constructor
  · intro _; exact List.mem_finRange y
  · intro _
    obtain ⟨x, rfl⟩ := hf.2 y
    exact List.mem_map.mpr ⟨x, List.mem_finRange x, rfl⟩

theorem sum_map_finRange_of_bijective {n : Nat} {f : Fin n → Fin n}
    (hf : Bijective f) (g : Fin n → Nat) :
    ((List.finRange n).map (fun i => g (f i))).sum =
    ((List.finRange n).map g).sum := by
  have hperm := (map_finRange_perm_of_bijective hf).map g
  rw [List.map_map] at hperm
  have hfold := foldr_perm (fun a b => a + b) (fun a b x => by dsimp; omega) 0 hperm
  simpa [List.sum_eq_foldr] using hfold

/-! ## Pigeonhole: an injection `Fin n → Fin n` is automatically bijective -/

theorem length_le_of_nodup_subset {α : Type} [DecidableEq α]
    {l₁ l₂ : List α} (hnd : l₁.Nodup) (hsub : l₁.Subset l₂) :
    l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l₂ := hsub (List.mem_cons_self ..)
    have ht : t.Subset (l₂.erase a) := by
      intro x hx
      have hne : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub (List.mem_cons_of_mem a hx))
    have hle := ih hnd.2 ht
    have hlen_erase : (l₂.erase a).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < l₂.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

theorem surjective_of_injective_fin {n : Nat} {f : Fin n → Fin n}
    (hinj : Function.Injective f) : Function.Surjective f := by
  intro y
  have hnd1 : ((List.finRange n).map f).Nodup :=
    nodup_map_of_injective hinj (nodup_finRange n)
  have hmem : y ∈ (List.finRange n).map f := by
    by_cases h : y ∈ (List.finRange n).map f
    · exact h
    · exfalso
      have hsub : ((List.finRange n).map f).Subset ((List.finRange n).erase y) := by
        intro w hw
        have hne : w ≠ y := fun heq => h (heq ▸ hw)
        exact (List.mem_erase_of_ne hne).mpr (List.mem_finRange w)
      have hle := length_le_of_nodup_subset hnd1 hsub
      have hlen1 : ((List.finRange n).map f).length = n := by simp
      have hlen2 : ((List.finRange n).erase y).length = n - 1 := by
        rw [List.length_erase_of_mem (List.mem_finRange y), List.length_finRange]
      have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) y.isLt
      omega
  obtain ⟨x, _, hx⟩ := List.mem_map.mp hmem
  exact ⟨x, hx⟩

theorem bijective_of_injective_fin {n : Nat} {f : Fin n → Fin n}
    (hinj : Function.Injective f) : Bijective f :=
  ⟨hinj, surjective_of_injective_fin hinj⟩

/-- Computable inverse of a bijection `f : Fin n → Fin n` via search over `List.finRange n`. -/
def finInv {n : Nat} (f : Fin n → Fin n) (hf : Bijective f) (y : Fin n) : Fin n :=
  match h : (List.finRange n).find? (fun x => decide (f x = y)) with
  | some x => x
  | none =>
    absurd h (by
      obtain ⟨x, hx⟩ := hf.2 y
      intro hnone
      have := List.find?_eq_none.mp hnone x (List.mem_finRange x)
      simp [hx] at this)

theorem finInv_apply_right {n : Nat} (f : Fin n → Fin n) (hf : Bijective f) (y : Fin n) :
    f (finInv f hf y) = y := by
  unfold finInv
  split
  · rename_i x hx
    have hpred := List.find?_some hx
    exact of_decide_eq_true hpred
  · rename_i hnone
    exfalso
    obtain ⟨x, hx⟩ := hf.2 y
    have := List.find?_eq_none.mp hnone x (List.mem_finRange x)
    simp [hx] at this

theorem finInv_apply_left {n : Nat} (f : Fin n → Fin n) (hf : Bijective f) (x : Fin n) :
    finInv f hf (f x) = x :=
  hf.1 (finInv_apply_right f hf (f x))

theorem finInv_bijective {n : Nat} (f : Fin n → Fin n) (hf : Bijective f) :
    Bijective (finInv f hf) := by
  refine ⟨?_, ?_⟩
  · intro y₁ y₂ heq
    have := congrArg f heq
    rw [finInv_apply_right f hf, finInv_apply_right f hf] at this
    exact this
  · intro x
    exact ⟨f x, finInv_apply_left f hf x⟩

theorem bijective_comp {α β γ : Type} {f : β → γ} {g : α → β}
    (hf : Bijective f) (hg : Bijective g) : Bijective (fun x => f (g x)) := by
  refine ⟨?_, ?_⟩
  · intro x₁ x₂ h
    exact hg.1 (hf.1 h)
  · intro z
    obtain ⟨y, hy⟩ := hf.2 z
    obtain ⟨x, hx⟩ := hg.2 y
    exact ⟨x, by dsimp; rw [hx, hy]⟩

end TruncatedCompleteMappings

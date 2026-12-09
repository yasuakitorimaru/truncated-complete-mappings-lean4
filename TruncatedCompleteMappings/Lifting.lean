import TruncatedCompleteMappings.MatchedCover

/-!
# Universal 2-to-4 Lifting Lemma and Complete Characterization of Truncated XOR-Complete Mappings

We prove:
1. **Universal 2-to-4 Lifting Lemma**: Any 2-regular list of ordered XOR-triples on
   `{0, ..., k - 1}` lifts constructively to a `XorCompleteMapping (4 * k)`.
2. **Sufficiency**: For every `n` with `n = 0 ∨ n = 1 ∨ 4 ∣ n`, there exists a
   computable `XorCompleteMapping n`.
3. **Main Theorem 1 (`xor_complete_mapping_iff`)**:
   `Nonempty (XorCompleteMapping n) ↔ n = 0 ∨ n = 1 ∨ 4 ∣ n`.
-/

namespace TruncatedCompleteMappings

/-! ## Occurrence-index bijection for 2-regular lists -/

/-- Number of occurrences of `xs[i]` strictly before index `i`. -/
def occBefore (xs : List Nat) (i : Nat) (hi : i < xs.length) : Nat :=
  (xs.take i).count xs[i]

theorem take_split_getElem {α : Type} (xs : List α) (i : Nat) (hi : i < xs.length) :
    xs = xs.take i ++ xs[i] :: xs.drop (i + 1) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.drop_succ_cons, List.cons_append]
      congr 1
      exact ih i (by simp at hi; omega)

theorem take_lt_split {α : Type} (xs : List α) {i j : Nat} (hij : i < j) (hj : j < xs.length) :
    xs.take j = xs.take i ++ xs[i] :: (xs.drop (i + 1)).take (j - i - 1) := by
  induction xs generalizing i j with
  | nil => simp at hj
  | cons a t ih =>
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j =>
        simp
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [List.take_succ_cons, List.getElem_cons_succ, List.drop_succ_cons, List.cons_append]
        congr 1
        have hsub : j + 1 - (i + 1) - 1 = j - i - 1 := by omega
        rw [hsub]
        exact ih (by omega) (by simp at hj; omega)

theorem occBefore_lt_two {xs : List Nat} {k : Nat}
    (hcnt : ∀ q : Nat, xs.count q = if q < k then 2 else 0)
    (i : Nat) (hi : i < xs.length) :
    xs[i] < k ∧ occBefore xs i hi < 2 := by
  have hsplit := take_split_getElem xs i hi
  have hcount : xs.count xs[i] = (xs.take i).count xs[i] + 1 + (xs.drop (i + 1)).count xs[i] := by
    have h1 : xs.count xs[i] = (xs.take i ++ xs[i] :: xs.drop (i + 1)).count xs[i] :=
      congrArg (fun l => l.count xs[i]) hsplit
    rw [h1, List.count_append, List.count_cons_self]
    omega
  have hq := hcnt xs[i]
  rw [hcount] at hq
  by_cases hlt : xs[i] < k
  · simp [hlt] at hq
    exact ⟨hlt, by unfold occBefore; omega⟩
  · simp [hlt] at hq

theorem occBefore_injective {xs : List Nat}
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length)
    (hval : xs[i] = xs[j]) (hocc : occBefore xs i hi = occBefore xs j hj) :
    i = j := by
  by_cases hlt : i < j
  · exfalso
    have hsplit := take_lt_split xs hlt hj
    have hge : occBefore xs j hj ≥ occBefore xs i hi + 1 := by
      unfold occBefore
      rw [← hval, hsplit, List.count_append, List.count_cons_self]
      omega
    omega
  · by_cases hgt : j < i
    · exfalso
      have hsplit := take_lt_split xs hgt hi
      have hge : occBefore xs i hi ≥ occBefore xs j hj + 1 := by
        unfold occBefore
        rw [hval, hsplit, List.count_append, List.count_cons_self]
        omega
      omega
    · omega

/-! ## Universal 2-to-4 Lifting Lemma -/

private theorem lift_low_bits_xor (u v w t : Nat) (hu : u < 2) (hv : v < 2) (hw : w < 2) (ht : t < 2) :
    (2 * u + t) ^^^ (v + 2 * ((u ^^^ v ^^^ w) ^^^ t)) =
    2 * (w ^^^ (t ^^^ v)) + (t ^^^ v) := by
  match u, v, w, t, hu, hv, hw, ht with
  | 0, 0, 0, 0, _, _, _, _ => decide
  | 0, 0, 0, 1, _, _, _, _ => decide
  | 0, 0, 1, 0, _, _, _, _ => decide
  | 0, 0, 1, 1, _, _, _, _ => decide
  | 0, 1, 0, 0, _, _, _, _ => decide
  | 0, 1, 0, 1, _, _, _, _ => decide
  | 0, 1, 1, 0, _, _, _, _ => decide
  | 0, 1, 1, 1, _, _, _, _ => decide
  | 1, 0, 0, 0, _, _, _, _ => decide
  | 1, 0, 0, 1, _, _, _, _ => decide
  | 1, 0, 1, 0, _, _, _, _ => decide
  | 1, 0, 1, 1, _, _, _, _ => decide
  | 1, 1, 0, 0, _, _, _, _ => decide
  | 1, 1, 0, 1, _, _, _, _ => decide
  | 1, 1, 1, 0, _, _, _, _ => decide
  | 1, 1, 1, 1, _, _, _, _ => decide

private theorem xor_cancel_left (a b : Nat) : a ^^^ (a ^^^ b) = b := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-- **Universal 2-to-4 Lifting Lemma**:
Given any list `L` of `2k` ordered XOR-triples `(a, b, c)` (`a ^^^ b = c`)
such that every `q < k` appears exactly twice in each of the three coordinates,
there exists an explicit, computable `XorCompleteMapping (4 * k)`. -/
def liftOrderedTriples (k : Nat) (L : List (Nat × Nat × Nat))
    (hlen : L.length = 2 * k)
    (hvalid : ∀ t ∈ L, t.1 ^^^ t.2.1 = t.2.2)
    (hcnt1 : ∀ q : Nat, (L.map (·.1)).count q = if q < k then 2 else 0)
    (hcnt2 : ∀ q : Nat, (L.map (·.2.1)).count q = if q < k then 2 else 0)
    (hcnt3 : ∀ q : Nat, (L.map (·.2.2)).count q = if q < k then 2 else 0) :
    XorCompleteMapping (4 * k) := by
  let xs := L.map (·.1)
  let ys := L.map (·.2.1)
  let zs := L.map (·.2.2)
  have hcnt1' : ∀ q : Nat, xs.count q = if q < k then 2 else 0 := hcnt1
  have hcnt2' : ∀ q : Nat, ys.count q = if q < k then 2 else 0 := hcnt2
  have hcnt3' : ∀ q : Nat, zs.count q = if q < k then 2 else 0 := hcnt3
  have hxs_len : xs.length = 2 * k := by simp [xs, hlen]
  have hys_len : ys.length = 2 * k := by simp [ys, hlen]
  have hzs_len : zs.length = 2 * k := by simp [zs, hlen]
  -- Helper index bounds for p : Fin (4 * k)
  let idxOf (p : Fin (4 * k)) : Nat := p.val / 2
  let bitOf (p : Fin (4 * k)) : Nat := p.val % 2
  have hidx_xs : ∀ p : Fin (4 * k), idxOf p < xs.length := fun p => by
    have := p.isLt; dsimp [idxOf]; omega
  have hidx_ys : ∀ p : Fin (4 * k), idxOf p < ys.length := fun p => by
    have := p.isLt; dsimp [idxOf]; omega
  have hidx_zs : ∀ p : Fin (4 * k), idxOf p < zs.length := fun p => by
    have := p.isLt; dsimp [idxOf]; omega
  -- Define the three maps Φ, Ψ, Ω : Fin (4 * k) → Fin (4 * k)
  let Φ : Fin (4 * k) → Fin (4 * k) := fun p =>
    ⟨4 * xs[idxOf p]'(hidx_xs p) + 2 * occBefore xs (idxOf p) (hidx_xs p) + bitOf p, by
      have ⟨ha, hu⟩ := occBefore_lt_two hcnt1' (idxOf p) (hidx_xs p)
      have ht : bitOf p < 2 := Nat.mod_lt _ (by omega)
      omega⟩
  let Ψ : Fin (4 * k) → Fin (4 * k) := fun p =>
    ⟨4 * ys[idxOf p]'(hidx_ys p) + occBefore ys (idxOf p) (hidx_ys p) +
      2 * ((occBefore xs (idxOf p) (hidx_xs p) ^^^ occBefore ys (idxOf p) (hidx_ys p) ^^^
            occBefore zs (idxOf p) (hidx_zs p)) ^^^ bitOf p), by
      have ⟨_, hu⟩ := occBefore_lt_two hcnt1' (idxOf p) (hidx_xs p)
      have ⟨hb, hv⟩ := occBefore_lt_two hcnt2' (idxOf p) (hidx_ys p)
      have ⟨_, hw⟩ := occBefore_lt_two hcnt3' (idxOf p) (hidx_zs p)
      have hs := xor_lt_two (xor_lt_two hu hv) hw
      have ht : bitOf p < 2 := Nat.mod_lt _ (by omega)
      have hst := xor_lt_two hs ht
      omega⟩
  let Ω : Fin (4 * k) → Fin (4 * k) := fun p =>
    ⟨4 * zs[idxOf p]'(hidx_zs p) +
      2 * (occBefore zs (idxOf p) (hidx_zs p) ^^^ (bitOf p ^^^ occBefore ys (idxOf p) (hidx_ys p))) +
      (bitOf p ^^^ occBefore ys (idxOf p) (hidx_ys p)), by
      have ⟨_, hv⟩ := occBefore_lt_two hcnt2' (idxOf p) (hidx_ys p)
      have ⟨hc, hw⟩ := occBefore_lt_two hcnt3' (idxOf p) (hidx_zs p)
      have ht : bitOf p < 2 := Nat.mod_lt _ (by omega)
      have ht' := xor_lt_two ht hv
      have hwt' := xor_lt_two hw ht'
      omega⟩
  have hΦ_bij : Bijective Φ := by
    apply bijective_of_injective_fin
    intro p₁ p₂ heq
    have hval := congrArg Fin.val heq
    dsimp only [Φ] at hval
    have ⟨_, hu1⟩ := occBefore_lt_two hcnt1' (idxOf p₁) (hidx_xs p₁)
    have ⟨_, hu2⟩ := occBefore_lt_two hcnt1' (idxOf p₂) (hidx_xs p₂)
    have ht1 : bitOf p₁ < 2 := Nat.mod_lt _ (by omega)
    have ht2 : bitOf p₂ < 2 := Nat.mod_lt _ (by omega)
    have ha_eq : xs[idxOf p₁]'(hidx_xs p₁) = xs[idxOf p₂]'(hidx_xs p₂) := by omega
    have hu_eq : occBefore xs (idxOf p₁) (hidx_xs p₁) = occBefore xs (idxOf p₂) (hidx_xs p₂) := by omega
    have ht_eq : bitOf p₁ = bitOf p₂ := by omega
    have hidx_eq : idxOf p₁ = idxOf p₂ :=
      occBefore_injective (hidx_xs p₁) (hidx_xs p₂) ha_eq hu_eq
    apply Fin.ext
    dsimp only [idxOf, bitOf] at hidx_eq ht_eq
    omega
  have hΨ_bij : Bijective Ψ := by
    apply bijective_of_injective_fin
    intro p₁ p₂ heq
    have hval := congrArg Fin.val heq
    dsimp only [Ψ] at hval
    have ⟨_, hu1⟩ := occBefore_lt_two hcnt1' (idxOf p₁) (hidx_xs p₁)
    have ⟨_, hu2⟩ := occBefore_lt_two hcnt1' (idxOf p₂) (hidx_xs p₂)
    have ⟨_, hv1⟩ := occBefore_lt_two hcnt2' (idxOf p₁) (hidx_ys p₁)
    have ⟨_, hv2⟩ := occBefore_lt_two hcnt2' (idxOf p₂) (hidx_ys p₂)
    have ⟨_, hw1⟩ := occBefore_lt_two hcnt3' (idxOf p₁) (hidx_zs p₁)
    have ⟨_, hw2⟩ := occBefore_lt_two hcnt3' (idxOf p₂) (hidx_zs p₂)
    have ht1 : bitOf p₁ < 2 := Nat.mod_lt _ (by omega)
    have ht2 : bitOf p₂ < 2 := Nat.mod_lt _ (by omega)
    have hs1 : (occBefore xs (idxOf p₁) (hidx_xs p₁) ^^^
                occBefore ys (idxOf p₁) (hidx_ys p₁) ^^^
                occBefore zs (idxOf p₁) (hidx_zs p₁)) < 2 :=
      xor_lt_two (xor_lt_two hu1 hv1) hw1
    have hs2 : (occBefore xs (idxOf p₂) (hidx_xs p₂) ^^^
                occBefore ys (idxOf p₂) (hidx_ys p₂) ^^^
                occBefore zs (idxOf p₂) (hidx_zs p₂)) < 2 :=
      xor_lt_two (xor_lt_two hu2 hv2) hw2
    have hst1 := xor_lt_two hs1 ht1
    have hst2 := xor_lt_two hs2 ht2
    have hb_eq : ys[idxOf p₁]'(hidx_ys p₁) = ys[idxOf p₂]'(hidx_ys p₂) := by omega
    have hv_eq : occBefore ys (idxOf p₁) (hidx_ys p₁) = occBefore ys (idxOf p₂) (hidx_ys p₂) := by omega
    have hst_eq : (occBefore xs (idxOf p₁) (hidx_xs p₁) ^^^
                   occBefore ys (idxOf p₁) (hidx_ys p₁) ^^^
                   occBefore zs (idxOf p₁) (hidx_zs p₁)) ^^^ bitOf p₁ =
                  (occBefore xs (idxOf p₂) (hidx_xs p₂) ^^^
                   occBefore ys (idxOf p₂) (hidx_ys p₂) ^^^
                   occBefore zs (idxOf p₂) (hidx_zs p₂)) ^^^ bitOf p₂ := by omega
    have hidx_eq : idxOf p₁ = idxOf p₂ :=
      occBefore_injective (hidx_ys p₁) (hidx_ys p₂) hb_eq hv_eq
    have hu_eq : occBefore xs (idxOf p₁) (hidx_xs p₁) = occBefore xs (idxOf p₂) (hidx_xs p₂) := by
      simp [occBefore, hidx_eq]
    have hw_eq : occBefore zs (idxOf p₁) (hidx_zs p₁) = occBefore zs (idxOf p₂) (hidx_zs p₂) := by
      simp [occBefore, hidx_eq]
    rw [hu_eq, hv_eq, hw_eq] at hst_eq
    have ht_eq : bitOf p₁ = bitOf p₂ := by
      have h := congrArg (fun z => (occBefore xs (idxOf p₂) (hidx_xs p₂) ^^^
                  occBefore ys (idxOf p₂) (hidx_ys p₂) ^^^
                  occBefore zs (idxOf p₂) (hidx_zs p₂)) ^^^ z) hst_eq
      dsimp only at h
      rwa [xor_cancel_left, xor_cancel_left] at h
    apply Fin.ext
    dsimp only [idxOf, bitOf] at hidx_eq ht_eq
    omega
  have hΩ_bij : Bijective Ω := by
    apply bijective_of_injective_fin
    intro p₁ p₂ heq
    have hval := congrArg Fin.val heq
    dsimp only [Ω] at hval
    have ⟨_, hv1⟩ := occBefore_lt_two hcnt2' (idxOf p₁) (hidx_ys p₁)
    have ⟨_, hv2⟩ := occBefore_lt_two hcnt2' (idxOf p₂) (hidx_ys p₂)
    have ⟨_, hw1⟩ := occBefore_lt_two hcnt3' (idxOf p₁) (hidx_zs p₁)
    have ⟨_, hw2⟩ := occBefore_lt_two hcnt3' (idxOf p₂) (hidx_zs p₂)
    have ht1 : bitOf p₁ < 2 := Nat.mod_lt _ (by omega)
    have ht2 : bitOf p₂ < 2 := Nat.mod_lt _ (by omega)
    have ht1' := xor_lt_two ht1 hv1
    have ht2' := xor_lt_two ht2 hv2
    have hwt1 := xor_lt_two hw1 ht1'
    have hwt2 := xor_lt_two hw2 ht2'
    have hc_eq : zs[idxOf p₁]'(hidx_zs p₁) = zs[idxOf p₂]'(hidx_zs p₂) := by omega
    have ht'_eq : bitOf p₁ ^^^ occBefore ys (idxOf p₁) (hidx_ys p₁) =
                  bitOf p₂ ^^^ occBefore ys (idxOf p₂) (hidx_ys p₂) := by omega
    have hwt_eq : occBefore zs (idxOf p₁) (hidx_zs p₁) ^^^ (bitOf p₁ ^^^ occBefore ys (idxOf p₁) (hidx_ys p₁)) =
                  occBefore zs (idxOf p₂) (hidx_zs p₂) ^^^ (bitOf p₂ ^^^ occBefore ys (idxOf p₂) (hidx_ys p₂)) := by omega
    rw [ht'_eq] at hwt_eq
    have hw_eq : occBefore zs (idxOf p₁) (hidx_zs p₁) = occBefore zs (idxOf p₂) (hidx_zs p₂) := by
      have h := congrArg (fun z => z ^^^ (bitOf p₂ ^^^ occBefore ys (idxOf p₂) (hidx_ys p₂))) hwt_eq
      simpa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using h
    have hidx_eq : idxOf p₁ = idxOf p₂ :=
      occBefore_injective (hidx_zs p₁) (hidx_zs p₂) hc_eq hw_eq
    have hv_eq : occBefore ys (idxOf p₁) (hidx_ys p₁) = occBefore ys (idxOf p₂) (hidx_ys p₂) := by
      simp [occBefore, hidx_eq]
    rw [hv_eq] at ht'_eq
    have ht_eq : bitOf p₁ = bitOf p₂ := by
      have h := congrArg (fun z => z ^^^ occBefore ys (idxOf p₂) (hidx_ys p₂)) ht'_eq
      simpa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using h
    apply Fin.ext
    dsimp only [idxOf, bitOf] at hidx_eq ht_eq
    omega
  have hxor_eq : ∀ p : Fin (4 * k), (Φ p).val ^^^ (Ψ p).val = (Ω p).val := by
    intro p
    dsimp only [Φ, Ψ, Ω]
    have ⟨_, hu⟩ := occBefore_lt_two hcnt1' (idxOf p) (hidx_xs p)
    have ⟨_, hv⟩ := occBefore_lt_two hcnt2' (idxOf p) (hidx_ys p)
    have ⟨_, hw⟩ := occBefore_lt_two hcnt3' (idxOf p) (hidx_zs p)
    have ht : bitOf p < 2 := Nat.mod_lt _ (by omega)
    have hs := xor_lt_two (xor_lt_two hu hv) hw
    have hst := xor_lt_two hs ht
    have h1 : 4 * xs[idxOf p]'(hidx_xs p) + 2 * occBefore xs (idxOf p) (hidx_xs p) + bitOf p =
        4 * xs[idxOf p]'(hidx_xs p) + (2 * occBefore xs (idxOf p) (hidx_xs p) + bitOf p) := by omega
    have h2 : 4 * ys[idxOf p]'(hidx_ys p) + occBefore ys (idxOf p) (hidx_ys p) +
        2 * ((occBefore xs (idxOf p) (hidx_xs p) ^^^ occBefore ys (idxOf p) (hidx_ys p) ^^^
              occBefore zs (idxOf p) (hidx_zs p)) ^^^ bitOf p) =
        4 * ys[idxOf p]'(hidx_ys p) + (occBefore ys (idxOf p) (hidx_ys p) +
        2 * ((occBefore xs (idxOf p) (hidx_xs p) ^^^ occBefore ys (idxOf p) (hidx_ys p) ^^^
              occBefore zs (idxOf p) (hidx_zs p)) ^^^ bitOf p)) := by omega
    rw [h1, h2, four_mul_xor_add _ _ _ _ (by omega) (by omega)]
    have hLidx : idxOf p < L.length := by have := p.isLt; dsimp [idxOf]; omega
    have habc : (xs[idxOf p]'(hidx_xs p)) ^^^ (ys[idxOf p]'(hidx_ys p)) = zs[idxOf p]'(hidx_zs p) := by
      have ht_mem : L[idxOf p]'hLidx ∈ L := List.getElem_mem hLidx
      have hvL := hvalid (L[idxOf p]'hLidx) ht_mem
      simpa [xs, ys, zs] using hvL
    rw [habc, lift_low_bits_xor _ _ _ _ hu hv hw ht]
    rw [← Nat.add_assoc]
  -- Assemble the XorCompleteMapping (4 * k) via f = Ψ ∘ Φ⁻¹
  let Φinv := finInv Φ hΦ_bij
  have hΦinv_bij : Bijective Φinv := finInv_bijective Φ hΦ_bij
  refine
    { f := fun x => Ψ (Φinv x)
      f_bij := bijective_comp hΨ_bij hΦinv_bij
      xor_lt := fun x => by
        have hx : x.val = (Φ (Φinv x)).val := congrArg Fin.val (finInv_apply_right Φ hΦ_bij x).symm
        rw [hx, hxor_eq (Φinv x)]
        exact (Ω (Φinv x)).isLt
      xor_bij := by
        have heq_fn : (fun x : Fin (4 * k) =>
            (⟨x.val ^^^ (Ψ (Φinv x)).val, by
              have hx : x.val = (Φ (Φinv x)).val := congrArg Fin.val (finInv_apply_right Φ hΦ_bij x).symm
              rw [hx, hxor_eq (Φinv x)]
              exact (Ω (Φinv x)).isLt⟩ : Fin (4 * k))) = (fun x => Ω (Φinv x)) := by
          funext x
          apply Fin.ext
          dsimp
          have hx : x.val = (Φ (Φinv x)).val := congrArg Fin.val (finInv_apply_right Φ hΦ_bij x).symm
          rw [hx, hxor_eq (Φinv x)]
        rw [heq_fn]
        exact bijective_comp hΩ_bij hΦinv_bij }

/-! ## Expanding a `MatchedPair` Cover + Zero-Padding into `2k` Ordered XOR-Triples -/

/-- Expand a matched pair of two unordered XOR-triples into 6 cyclic ordered triples. -/
def expandPair (p : MatchedPair) : List (Nat × Nat × Nat) :=
  [ (p.a,  p.b1, p.c1), (p.b1, p.c1, p.a), (p.c1, p.a,  p.b1),
    (p.a,  p.b2, p.c2), (p.b2, p.c2, p.a), (p.c2, p.a,  p.b2) ]

private theorem xor_cyclic1 {a b c : Nat} (h : a ^^^ b = c) : b ^^^ c = a := by
  rw [← h, Nat.xor_comm a b, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

private theorem xor_cyclic2 {a b c : Nat} (h : a ^^^ b = c) : c ^^^ a = b := by
  rw [← h, Nat.xor_comm a b, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem expandPair_valid {p : MatchedPair} (hp : p.Valid) :
    ∀ t ∈ expandPair p, t.1 ^^^ t.2.1 = t.2.2 := by
  obtain ⟨h1, h2⟩ := hp
  intro t ht
  simp only [expandPair, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1
  · exact xor_cyclic1 h1
  · exact xor_cyclic2 h1
  · exact h2
  · exact xor_cyclic1 h2
  · exact xor_cyclic2 h2

private theorem count_cons_nat (x a : Nat) (l : List Nat) :
    (a :: l).count x = (if x = a then 1 else 0) + l.count x := by
  rw [List.count_cons]
  by_cases h : x = a
  · subst h; simp; omega
  · have hne : a ≠ x := fun heq => h heq.symm
    simp [h, beq_false_of_ne hne]

private theorem count_six (x a b c d e f : Nat) :
    ([a, b, c, d, e, f] : List Nat).count x =
    (if x = a then 1 else 0) + (if x = b then 1 else 0) + (if x = c then 1 else 0) +
    (if x = d then 1 else 0) + (if x = e then 1 else 0) + (if x = f then 1 else 0) := by
  simp only [count_cons_nat, List.count_nil, Nat.add_zero]
  omega

theorem expandPair_count1 (x : Nat) (p : MatchedPair) :
    ((expandPair p).map (·.1)).count x = countInPair x p := by
  simp only [expandPair, List.map_cons, List.map_nil, count_six, countInPair, countInTriple]
  omega

theorem expandPair_count2 (x : Nat) (p : MatchedPair) :
    ((expandPair p).map (·.2.1)).count x = countInPair x p := by
  simp only [expandPair, List.map_cons, List.map_nil, count_six, countInPair, countInTriple]
  omega

theorem expandPair_count3 (x : Nat) (p : MatchedPair) :
    ((expandPair p).map (·.2.2)).count x = countInPair x p := by
  simp only [expandPair, List.map_cons, List.map_nil, count_six, countInPair, countInTriple]
  omega

theorem flatMap_expandPair_count1 (x : Nat) (ps : List MatchedPair) :
    ((ps.flatMap expandPair).map (·.1)).count x = countInPairs x ps := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    rw [List.flatMap_cons, List.map_append, List.count_append, expandPair_count1, ih, countInPairs_cons]

theorem flatMap_expandPair_count2 (x : Nat) (ps : List MatchedPair) :
    ((ps.flatMap expandPair).map (·.2.1)).count x = countInPairs x ps := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    rw [List.flatMap_cons, List.map_append, List.count_append, expandPair_count2, ih, countInPairs_cons]

theorem flatMap_expandPair_count3 (x : Nat) (ps : List MatchedPair) :
    ((ps.flatMap expandPair).map (·.2.2)).count x = countInPairs x ps := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    rw [List.flatMap_cons, List.map_append, List.count_append, expandPair_count3, ih, countInPairs_cons]

theorem buildMatchedPairs_length (m : Nat) : (buildMatchedPairs m).length = m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h0 : m = 0
    · subst h0; simp [buildMatchedPairs]
    · by_cases h1 : m = 1
      · subst h1; simp [buildMatchedPairs]
      · have hhalf : m / 2 < m := by omega
        have hlen_h := ih (m / 2) hhalf
        have hflat_len : ∀ ps : List MatchedPair, (ps.flatMap liftPair).length = 2 * ps.length := by
          intro ps
          induction ps with
          | nil => rfl
          | cons p r ihr => simp [List.flatMap_cons, liftPair, ihr]; omega
        by_cases heven : m % 2 = 0
        · obtain ⟨p1, rest, heq, _⟩ := (buildMatchedPairs_spec (m / 2) (by omega)).2.2
          have hdef : buildMatchedPairs m = liftTopPair p1 ++ rest.flatMap liftPair := by
            rw [buildMatchedPairs]; simp [h0, h1, heven, heq]
          rw [hdef, List.length_append, hflat_len]
          have hlen_cons : (p1 :: rest).length = m / 2 := by rw [← heq]; exact hlen_h
          simp [liftTopPair] at hlen_cons ⊢
          omega
        · have hdef : buildMatchedPairs m =
              ⟨2 * (3 * (m / 2)) + 3, 1, 2 * (3 * (m / 2)) + 2, 1, 2 * (3 * (m / 2)) + 2⟩ ::
              (buildMatchedPairs (m / 2)).flatMap liftPair := by
            rw [buildMatchedPairs]; simp [h0, h1, heven]
          rw [hdef, List.length_cons, hflat_len, hlen_h]
          omega

theorem flatMap_expandPair_length (ps : List MatchedPair) :
    (ps.flatMap expandPair).length = 6 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p r ih => simp [List.flatMap_cons, expandPair, ih]; omega

/-- Zero-padding triples for remainder `r = (k - 1) % 3 + 1 ∈ {1, 2, 3}`. -/
def padTriples (m r : Nat) : List (Nat × Nat × Nat) :=
  match r with
  | 1 => [(0, 0, 0), (0, 0, 0)]
  | 2 => [(0, 0, 0), (0, 3 * m + 1, 3 * m + 1), (3 * m + 1, 0, 3 * m + 1), (3 * m + 1, 3 * m + 1, 0)]
  | _ => [(0, 3 * m + 1, 3 * m + 1), (3 * m + 1, 0, 3 * m + 1), (3 * m + 1, 3 * m + 1, 0),
          (0, 3 * m + 2, 3 * m + 2), (3 * m + 2, 0, 3 * m + 2), (3 * m + 2, 3 * m + 2, 0)]

/-- Build the `2k` ordered XOR-triples on `{0, ..., k - 1}` for any `k ≥ 1`. -/
def buildOrderedTriples (k : Nat) : List (Nat × Nat × Nat) :=
  let m := (k - 1) / 3
  let r := (k - 1) % 3 + 1
  (buildMatchedPairs m).flatMap expandPair ++ padTriples m r

private theorem count_two (x a b : Nat) :
    ([a, b] : List Nat).count x = (if x = a then 1 else 0) + (if x = b then 1 else 0) := by
  simp only [count_cons_nat, List.count_nil, Nat.add_zero]

private theorem count_four (x a b c d : Nat) :
    ([a, b, c, d] : List Nat).count x =
    (if x = a then 1 else 0) + (if x = b then 1 else 0) +
    (if x = c then 1 else 0) + (if x = d then 1 else 0) := by
  simp only [count_cons_nat, List.count_nil, Nat.add_zero]
  omega

private theorem buildMatchedPairs_count_all (m : Nat) (x : Nat) :
    countInPairs x (buildMatchedPairs m) = if 1 ≤ x ∧ x ≤ 3 * m then 2 else 0 := by
  by_cases hm : m = 0
  · subst hm
    have : buildMatchedPairs 0 = [] := by simp [buildMatchedPairs]
    rw [this, countInPairs_nil]
    split <;> omega
  · exact (buildMatchedPairs_spec m (by omega)).2.1 x

private theorem buildMatchedPairs_valid_all (m : Nat) :
    ∀ p ∈ buildMatchedPairs m, p.Valid := by
  by_cases hm : m = 0
  · subst hm
    have : buildMatchedPairs 0 = [] := by simp [buildMatchedPairs]
    rw [this]; intro p hp; cases hp
  · exact (buildMatchedPairs_spec m (by omega)).1

/-- Explicit, computable construction of a truncated XOR-complete mapping on `4 * k` for any `k ≥ 1`. -/
def constructXorCMFourMul (k : Nat) (hk : k ≥ 1) : XorCompleteMapping (4 * k) := by
  have hr_cases : (k - 1) % 3 + 1 = 1 ∨ (k - 1) % 3 + 1 = 2 ∨ (k - 1) % 3 + 1 = 3 := by omega
  refine liftOrderedTriples k (buildOrderedTriples k) ?_ ?_ ?_ ?_ ?_
  · dsimp only [buildOrderedTriples]
    rw [List.length_append, flatMap_expandPair_length, buildMatchedPairs_length]
    rcases hr_cases with hr | hr | hr <;> rw [hr] <;> simp [padTriples] <;> omega
  · intro t ht
    dsimp only [buildOrderedTriples] at ht
    rw [List.mem_append] at ht
    rcases ht with ht | ht
    · obtain ⟨p, hp, htp⟩ := List.mem_flatMap.mp ht
      exact expandPair_valid (buildMatchedPairs_valid_all ((k - 1) / 3) p hp) t htp
    · rcases hr_cases with hr | hr | hr
      · rw [hr] at ht
        simp only [padTriples, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl <;> decide
      · rw [hr] at ht
        simp only [padTriples, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl
        · decide
        · exact Nat.zero_xor _
        · exact Nat.xor_zero _
        · exact Nat.xor_self _
      · rw [hr] at ht
        simp only [padTriples, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Nat.zero_xor _
        · exact Nat.xor_zero _
        · exact Nat.xor_self _
        · exact Nat.zero_xor _
        · exact Nat.xor_zero _
        · exact Nat.xor_self _
  · intro q
    dsimp only [buildOrderedTriples]
    rw [List.map_append, List.count_append, flatMap_expandPair_count1, buildMatchedPairs_count_all]
    rcases hr_cases with hr | hr | hr
    · rw [hr]; simp only [padTriples, List.map_cons, List.map_nil, count_two]
      split <;> split <;> split <;> omega
    · rw [hr]; simp only [padTriples, List.map_cons, List.map_nil, count_four]
      split <;> split <;> split <;> split <;> omega
    · rw [hr]; simp only [padTriples, List.map_cons, List.map_nil, count_six]
      split <;> split <;> split <;> split <;> split <;> omega
  · intro q
    dsimp only [buildOrderedTriples]
    rw [List.map_append, List.count_append, flatMap_expandPair_count2, buildMatchedPairs_count_all]
    rcases hr_cases with hr | hr | hr
    · rw [hr]; simp only [padTriples, List.map_cons, List.map_nil, count_two]
      split <;> split <;> split <;> omega
    · rw [hr]; simp only [padTriples, List.map_cons, List.map_nil, count_four]
      split <;> split <;> split <;> split <;> omega
    · rw [hr]; simp only [padTriples, List.map_cons, List.map_nil, count_six]
      split <;> split <;> split <;> split <;> split <;> omega
  · intro q
    dsimp only [buildOrderedTriples]
    rw [List.map_append, List.count_append, flatMap_expandPair_count3, buildMatchedPairs_count_all]
    rcases hr_cases with hr | hr | hr
    · rw [hr]; simp only [padTriples, List.map_cons, List.map_nil, count_two]
      split <;> split <;> split <;> omega
    · rw [hr]; simp only [padTriples, List.map_cons, List.map_nil, count_four]
      split <;> split <;> split <;> split <;> omega
    · rw [hr]; simp only [padTriples, List.map_cons, List.map_nil, count_six]
      split <;> split <;> split <;> split <;> split <;> omega

/-- Trivial truncated XOR-complete mapping for `n = 0`. -/
def xorCMZero : XorCompleteMapping 0 where
  f := fun i => Fin.elim0 i
  f_bij := ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  xor_lt := fun i => Fin.elim0 i
  xor_bij := ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

/-- Trivial truncated XOR-complete mapping for `n = 1`. -/
def xorCMOne : XorCompleteMapping 1 where
  f := fun _ => ⟨0, by omega⟩
  f_bij := ⟨fun a b _ => Fin.ext (by omega), fun y => ⟨⟨0, by omega⟩, Fin.ext (by omega)⟩⟩
  xor_lt := fun i => by
    have hi : i.val = 0 := by omega
    rw [hi]
    decide
  xor_bij := ⟨fun a b _ => Fin.ext (by omega), fun y => ⟨⟨0, by omega⟩, Fin.ext (by
    have hy : y.val = 0 := by omega
    rw [hy]
    decide)⟩⟩

/-- **Sufficiency**: If `n = 0`, `n = 1`, or `4 ∣ n`, then `{0, ..., n - 1}` admits a
truncated XOR-complete mapping. -/
theorem xor_complete_mapping_sufficiency {n : Nat} (h : n = 0 ∨ n = 1 ∨ 4 ∣ n) :
    Nonempty (XorCompleteMapping n) := by
  rcases h with rfl | rfl | ⟨k, rfl⟩
  · exact ⟨xorCMZero⟩
  · exact ⟨xorCMOne⟩
  · by_cases hk : k = 0
    · subst hk; exact ⟨xorCMZero⟩
    · exact ⟨constructXorCMFourMul k (by omega)⟩

/-- **Main Theorem 1 (Exact Characterization of Truncated XOR-Complete Mappings)**:
For every natural number `n`, there exists a bijection `f : Fin n → Fin n` such that
`i ↦ i ^^^ f i` is also a bijection `Fin n → Fin n` if and only if
`n = 0`, `n = 1`, or `4 ∣ n`. -/
theorem xor_complete_mapping_iff (n : Nat) :
    Nonempty (XorCompleteMapping n) ↔ n = 0 ∨ n = 1 ∨ 4 ∣ n :=
  ⟨fun ⟨M⟩ => xor_complete_mapping_necessity M, xor_complete_mapping_sufficiency⟩

end TruncatedCompleteMappings

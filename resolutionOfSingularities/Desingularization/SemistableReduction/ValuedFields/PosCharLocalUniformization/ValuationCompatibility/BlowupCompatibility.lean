import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationCompatibility.SemistableNormalForm
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

def IsValuationSeparated (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {C : Subfield Ω} {r s : ℕ}
    (x : Fin r → Ω) (W : Fin s → Ω) (K : IntermediateField C Ω) : Prop :=
  ∀ (I I' : Fin r ⊕ Fin s → Fin p) (c c' : Ω), c ∈ K → c' ∈ K → c ≠ 0 → c' ≠ 0 →
    w (uniformizerMonomial (Sum.elim x W) I * c ^ p) = w (uniformizerMonomial (Sum.elim x W) I' * c' ^ p) →
      ∀ i, I (Sum.inl i) = I' (Sum.inl i)

def inducedResidueFieldMap (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {C : Subfield Ω} {s : ℕ}
    (W : Fin s → Ω) (K : IntermediateField C Ω) : Prop :=
  ∀ u : (Fin s → Fin p) → Ω, (∀ J, u J ∈ K) → (∀ J, w (u J) ≤ 1) →
    w (∑ J, uniformizerMonomial W J * u J ^ p) < 1 → ∀ J, w (u J) < 1

def linkOfEdgeSource (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (r s : ℕ) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω)
    (K : IntermediateField C Ω), IsSemistableShape w C x W θ → (K : Set Ω) = henselization w (grothendieckGroup C x W θ) →
      ∀ a ∈ K, ∃ c : (Fin r ⊕ Fin s → Fin p) → Ω, (∀ I, c I ∈ K) ∧
        a = ∑ I, uniformizerMonomial (Sum.elim x W) I * c I ^ p

def linkOfEdgeTarget (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (r s : ℕ) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω)
    (K : IntermediateField C Ω), IsSemistableShape w C x W θ → (K : Set Ω) = henselization w (grothendieckGroup C x W θ) →
      IsValuationSeparated p w x W K

def linkOfEdgeIntersection (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (r s : ℕ) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω)
    (K : IntermediateField C Ω), IsSemistableShape w C x W θ → (K : Set Ω) = henselization w (grothendieckGroup C x W θ) →
      inducedResidueFieldMap p w W K

theorem monotone_sum {Ω : Type u} [Field Ω] {r s p : ℕ} (x : Fin r → Ω) (W : Fin s → Ω)
    (I : Fin r ⊕ Fin s → Fin p) : uniformizerMonomial (Sum.elim x W) I =
      uniformizerMonomial x (fun i => I (Sum.inl i)) * uniformizerMonomial W (fun l => I (Sum.inr l)) := by
  unfold uniformizerMonomial
  rw [Fintype.prod_sum_type]
  simp

theorem orthogonal_of {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {C : Subfield Ω} {p r s : ℕ}
    (hp : 0 < p) (x : Fin r → Ω) (W : Fin s → Ω) (K : IntermediateField C Ω)
    (hW1 : ∀ l, w (W l) = 1) (hV : IsValuationSeparated p w x W K) (hR : inducedResidueFieldMap p w W K)
    (c : (Fin r ⊕ Fin s → Fin p) → Ω) (hc : ∀ I, c I ∈ K) :
    w (∑ I, uniformizerMonomial (Sum.elim x W) I * c I ^ p) =
      Finset.univ.sup fun I => w (uniformizerMonomial (Sum.elim x W) I * c I ^ p) := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : (Fin r ⊕ Fin s → Fin p) → Ω,
      f = fun I => uniformizerMonomial (Sum.elim x W) I * c I ^ p := ⟨_, rfl⟩
  have hfI : ∀ I, uniformizerMonomial (Sum.elim x W) I * c I ^ p = f I := fun I => by rw [hf]
  simp only [hfI]
  apply le_antisymm
  · exact w.map_sum_le fun I _ => Finset.le_sup (f := fun I => w (f I)) (Finset.mem_univ I)
  by_contra hlt
  replace hlt := not_le.1 hlt
  have : Nonempty (Fin r ⊕ Fin s → Fin p) := ⟨fun _ => ⟨0, hp⟩⟩
  obtain ⟨I1, -, hI1⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun I => w (f I))
  obtain ⟨M, hMdef⟩ : ∃ M, M = Finset.univ.sup fun I => w (f I) := ⟨_, rfl⟩
  rw [← hMdef] at hlt hI1
  have hM0 : 0 < M := lt_of_le_of_lt zero_le hlt
  have hWJ : ∀ J : Fin s → Fin p, w (uniformizerMonomial W J) = 1 := by
    intro J; simp [uniformizerMonomial, map_prod, map_pow, hW1]
  have hwf : ∀ I, w (f I) = w (uniformizerMonomial x (fun i => I (Sum.inl i))) * w (c I) ^ p := by
    intro I; rw [← hfI, monotone_sum, map_mul, map_mul, hWJ, mul_one, map_pow]
  have hcne : ∀ I, w (f I) = M → c I ≠ 0 := by
    intro I h h0
    rw [← hfI, h0, zero_pow hp.ne', mul_zero, map_zero] at h
    exact hM0.ne' h.symm
  have hc1 : c I1 ≠ 0 := hcne I1 hI1.symm
  obtain ⟨S, hSdef⟩ : ∃ S : Finset (Fin r ⊕ Fin s → Fin p),
      S = Finset.univ.filter (fun I => w (f I) = M) := ⟨_, rfl⟩
  have hmemS : ∀ I, I ∈ S ↔ w (f I) = M := by intro I; simp [hSdef]
  have hI1S : I1 ∈ S := (hmemS I1).2 hI1.symm
  have hSx : ∀ I ∈ S, ∀ i, I (Sum.inl i) = I1 (Sum.inl i) := by
    intro I hI
    refine hV I I1 (c I) (c I1) (hc I) (hc I1) (hcne I ((hmemS I).1 hI)) hc1 ?_
    rw [hfI, hfI, (hmemS I).1 hI, ← hI1]
  have hrest : w (∑ I ∈ Finset.univ.filter (fun I => ¬ w (f I) = M), f I) < M :=
    w.map_sum_lt hM0.ne' fun I hI =>
      lt_of_le_of_ne (hMdef ▸ Finset.le_sup (f := fun I => w (f I)) (Finset.mem_univ I))
        (Finset.mem_filter.1 hI).2
  have hSsum : w (∑ I ∈ S, f I) < M := by
    have h0 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun I => w (f I) = M) f
    have h2 : ∑ I ∈ S, f I = ∑ I, f I + -∑ I ∈ Finset.univ.filter (fun I => ¬ w (f I) = M), f I := by
      rw [hSdef, ← h0]; ring
    rw [h2]
    exact w.map_add_lt hlt (by rw [w.map_neg]; exact hrest)
  obtain ⟨X, hXdef⟩ : ∃ X, X = uniformizerMonomial x (fun i => I1 (Sum.inl i)) := ⟨_, rfl⟩
  have hfu : ∀ I ∈ S, f I = (X * c I1 ^ p) * (uniformizerMonomial W (fun l => I (Sum.inr l)) * (c I / c I1) ^ p) := by
    intro I hI
    rw [← hfI, monotone_sum, hXdef]
    have : (fun i => I (Sum.inl i)) = fun i => I1 (Sum.inl i) := funext (hSx I hI)
    rw [this, div_pow]
    field_simp [pow_ne_zero p hc1]
  have hX : w (X * c I1 ^ p) = M := by rw [hI1, hwf I1, map_mul, map_pow, hXdef]
  have hwu : ∀ I ∈ S, w (c I / c I1) = 1 := by
    intro I hI
    have h1 := hwf I
    rw [(hmemS I).1 hI, show (fun i => I (Sum.inl i)) = fun i => I1 (Sum.inl i) from
      funext (hSx I hI)] at h1
    have h2 := hwf I1
    rw [← hI1] at h2
    have hX0 : w (uniformizerMonomial x (fun i => I1 (Sum.inl i))) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at h2; exact hM0.ne' h2
    have h3 : w (c I) ^ p = w (c I1) ^ p := mul_left_cancel₀ hX0 (h1.symm.trans h2)
    have h4 : w (c I) = w (c I1) := (pow_left_inj₀ zero_le zero_le hp.ne').1 h3
    rw [map_div₀, h4, div_self (by simpa using hc1)]
  have hsmall : w (∑ I ∈ S, uniformizerMonomial W (fun l => I (Sum.inr l)) * (c I / c I1) ^ p) < 1 := by
    have h1 : ∑ I ∈ S, f I = (X * c I1 ^ p) *
        ∑ I ∈ S, uniformizerMonomial W (fun l => I (Sum.inr l)) * (c I / c I1) ^ p := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl hfu
    rw [h1, map_mul, hX] at hSsum
    by_contra h
    replace h := not_lt.1 h
    exact absurd hSsum (not_lt.2 (le_mul_of_one_le_right zero_le h))
  let e : (Fin s → Fin p) → (Fin r ⊕ Fin s → Fin p) := fun J => Sum.elim (fun i => I1 (Sum.inl i)) J
  have he_S : ∀ I ∈ S, e (fun l => I (Sum.inr l)) = I := by
    intro I hI; funext j
    cases j with
    | inl i => exact (hSx I hI i).symm
    | inr l => rfl
  let u' : (Fin s → Fin p) → Ω := fun J => if e J ∈ S then c (e J) / c I1 else 0
  have hsum' : ∑ J, uniformizerMonomial W J * u' J ^ p =
      ∑ I ∈ S, uniformizerMonomial W (fun l => I (Sum.inr l)) * (c I / c I1) ^ p := by
    have h1 : ∑ J, uniformizerMonomial W J * u' J ^ p =
        ∑ J ∈ Finset.univ.filter (fun J => e J ∈ S), uniformizerMonomial W J * (c (e J) / c I1) ^ p := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun J _ => ?_
      simp only [u']
      split_ifs <;> simp [zero_pow hp.ne']
    rw [h1]
    refine Finset.sum_nbij' e (fun I => fun l => I (Sum.inr l)) ?_ ?_ ?_ ?_ ?_
    · intro J hJ; exact (Finset.mem_filter.1 hJ).2
    · intro I hI
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [he_S I hI]; exact hI
    · intro J _; rfl
    · intro I hI; exact he_S I hI
    · intro J _; rfl
  have hu'K : ∀ J, u' J ∈ K := by
    intro J; simp only [u']; split_ifs
    · exact div_mem (hc _) (hc I1)
    · exact zero_mem K
  have hu'1 : ∀ J, w (u' J) ≤ 1 := by
    intro J; simp only [u']; split_ifs with h
    · exact (hwu _ h).le
    · simp
  have hfin := hR u' hu'K hu'1 (hsum' ▸ hsmall) (fun l => I1 (Sum.inr l))
  have hEI1 : e (fun l => I1 (Sum.inr l)) = I1 := he_S I1 hI1S
  simp only [u', hEI1, if_pos hI1S] at hfin
  rw [hwu I1 hI1S] at hfin
  exact lt_irrefl _ hfin

theorem valuation_eq_one {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {C : Subfield Ω} {r s : ℕ}
    {x : Fin r → Ω} {W : Fin s → Ω} {θ : Ω} (h : IsSemistableShape w C x W θ) (l : Fin s) : w (W l) = 1 := by
  classical
  have := h.2.1 (MvPolynomial.X l) (fun d => by
      rw [MvPolynomial.coeff_X']; split_ifs <;> simp)
    ⟨Finsupp.single l 1, by simp⟩
  simpa [evalWeight] using this

theorem compatibility_of_blowup (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω)
    (h1 : linkOfEdgeSource p w C) (h2 : linkOfEdgeTarget p w C) (h3 : linkOfEdgeIntersection p w C) : linkOfEdge p w C := by
  intro hp hS r s x W θ K hsh hK
  exact ⟨h1 hp hS r s x W θ K hsh hK, fun c hc => orthogonal_of w hp.pos x W K (valuation_eq_one w hsh)
    (h2 hp hS r s x W θ K hsh hK) (h3 hp hS r s x W θ K hsh hK) c hc⟩

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

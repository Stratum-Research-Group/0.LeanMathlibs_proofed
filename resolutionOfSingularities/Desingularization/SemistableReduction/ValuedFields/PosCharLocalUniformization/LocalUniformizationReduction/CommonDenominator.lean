import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationReduction.AdmissibleMonomial
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.LocalUniformizationReduction
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω}

theorem algebraMap_mem_integers (c : valuationRing C w) : algebraMap (valuationRing C w) Ω c = algebraMap C Ω (c : C) := rfl

def valuationCenterSubset {k : Type u} [Field k] [Algebra k Ω] (B : Subalgebra (valuationRing k w) Ω) : Subalgebra (valuationRing k w) Ω where
  carrier := valuationCenter w B
  mul_mem' := center_mul
  add_mem' := center_add
  one_mem' := one_mem_center
  zero_mem' := mem_center_of_mem B.zero_mem
  algebraMap_mem' c := mem_center_of_mem (B.algebraMap_mem c)

theorem exists_representative {K : IntermediateField C Ω} {A : Subalgebra (valuationRing C w) Ω} (hA : IsAffine w K A) {f : Ω}
    (hf : f ∈ K) : ∃ g ∈ A, ∃ h ∈ A, h ≠ 0 ∧ f = g / h := by
  obtain ⟨g, hg, h, hh, e⟩ := (hA.2.2 f).1 hf
  by_cases h0 : h = 0
  · exact ⟨0, A.zero_mem, 1, A.one_mem, one_ne_zero, by rw [e, h0, div_zero, zero_div]⟩
  · exact ⟨g, hg, h, hh, h0, e⟩

theorem exists_mem_integers (c : C) : ∃ δ : valuationRing C w, (δ : C) ≠ 0 ∧ w (algebraMap C Ω ((δ : C) * c)) ≤ 1 := by
  by_cases hc : w (algebraMap C Ω c) ≤ 1
  · exact ⟨1, one_ne_zero, by simpa using hc⟩
  · have hlt : 1 < w (algebraMap C Ω c) := lt_of_not_ge hc
    have hc0 : c ≠ 0 := fun h0 => by
      rw [h0, map_zero, map_zero] at hlt; exact absurd hlt (not_lt.2 zero_le_one)
    have hm : c⁻¹ ∈ valuationRing C w := by
      rw [Valuation.mem_integer_iff, Valuation.comap_apply, map_inv₀, map_inv₀]
      exact inv_le_one_of_one_le₀ hlt.le
    exact ⟨⟨c⁻¹, hm⟩, inv_ne_zero hc0, by simp [inv_mul_cancel₀ hc0]⟩

theorem Monomialization.one {r : ℕ} {x : Fin r → Ω} {B : Subalgebra (valuationRing C w) Ω} : Monomialization w C (valuationCenter w B) x 1 :=
  ⟨1, one_ne_zero, 1, one_mem_center, map_one w, 0, by simp⟩

theorem Monomialization.pow {r : ℕ} {x : Fin r → Ω} {B : Subalgebra (valuationRing C w) Ω} (hx : ∀ i, x i ≠ 0) {ψ : Ω}
    (h : Monomialization w C (valuationCenter w B) x ψ) (N : ℕ) : Monomialization w C (valuationCenter w B) x (ψ ^ N) := by
  induction N with
  | zero => rw [pow_zero]; exact Monomialization.one
  | succ N ih => rw [pow_succ]; exact ih.mul hx h

theorem Monomialization.const_mul {r : ℕ} {x : Fin r → Ω} {R : Set Ω} {ψ : Ω} (c : C) (hc : c ≠ 0)
    (h : Monomialization w C R x ψ) : Monomialization w C R x (algebraMap C Ω c * ψ) := by
  obtain ⟨γ, hγ, e, he, we, a, rfl⟩ := h
  exact ⟨c * γ, mul_ne_zero hc hγ, e, he, we, a, by rw [map_mul]; ring⟩

noncomputable def coordinateFunction {r s : ℕ} (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω) : Fin r ⊕ Fin s ⊕ Bool → Ω :=
  Sum.elim x (Sum.elim W fun b => cond b (∏ i, x i)⁻¹ θ)

theorem numerator_mem {r s : ℕ} (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω) (j : Fin r ⊕ Fin s ⊕ Bool) :
    coordinateFunction x W θ j ∈ grothendieckGroup C x W θ := by
  have hx : ∀ i, x i ∈ grothendieckGroup C x W θ := fun i =>
    IntermediateField.subset_adjoin C _ (Or.inl (Or.inl ⟨i, rfl⟩))
  rcases j with i | l | b
  · exact hx i
  · exact IntermediateField.subset_adjoin C _ (Or.inl (Or.inr ⟨l, rfl⟩))
  · cases b
    · exact IntermediateField.subset_adjoin C _ (Or.inr rfl)
    · exact inv_mem (prod_mem fun i _ => hx i)

theorem generator_eq {r s : ℕ} {x x' : Fin r → Ω} {W : Fin s → Ω} {θ : Ω} {π : C} (hadm : IsAdmissible w C x π x') {z : Ω}
    (hz : z ∈ ({chartCoordinate π x'} ∪ Set.range x' ∪ Set.range W ∪ {θ} : Set Ω)) :
    ∃ (j : Fin r ⊕ Fin s ⊕ Bool) (c : C), z = algebraMap C Ω c * coordinateFunction x W θ j := by
  obtain ⟨⟨γ, -, hx'⟩, -⟩ := hadm
  rcases hz with ((h | ⟨i, rfl⟩) | ⟨l, rfl⟩) | h
  · rw [Set.mem_singleton_iff] at h
    subst h
    refine ⟨Sum.inr (Sum.inr true), π * ∏ i, γ i, ?_⟩
    simp only [chartCoordinate, coordinateFunction, Sum.elim_inr, cond_true, hx', Finset.prod_div_distrib, map_mul, map_prod]
    rw [div_div_eq_mul_div, div_eq_mul_inv]
  · exact ⟨Sum.inl i, (γ i)⁻¹, by rw [hx' i, map_inv₀, div_eq_inv_mul]; rfl⟩
  · exact ⟨Sum.inr (Sum.inl l), 1, by simp [coordinateFunction]⟩
  · rw [Set.mem_singleton_iff] at h
    subst h
    exact ⟨Sum.inr (Sum.inr false), 1, by simp [coordinateFunction]⟩

theorem mul_mem_chartRing {r s : ℕ} {x x' : Fin r → Ω} {W : Fin s → Ω} {θ : Ω} {π : C} (hadm : IsAdmissible w C x π x')
    {A : Subalgebra (valuationRing C w) Ω} (n d : Fin r ⊕ Fin s ⊕ Bool → Ω) (hn : ∀ j, n j ∈ A) (hd : ∀ j, d j ∈ A)
    (hz : ∀ j, coordinateFunction x W θ j * d j = n j) {g : Ω} (hg : g ∈ BlowupChartRing w C π x' W θ) :
    ∃ δ : valuationRing C w, (δ : C) ≠ 0 ∧ ∃ N : ℕ, algebraMap (valuationRing C w) Ω δ * (∏ j, d j) ^ N * g ∈ A := by
  classical
  have hD : (∏ j, d j) ∈ A := prod_mem fun j _ => hd j
  have hg' : g ∈ Algebra.adjoin (valuationRing C w) ({chartCoordinate π x'} ∪ Set.range x' ∪ Set.range W ∪ {θ} : Set Ω) := hg
  clear hg
  induction hg' using Algebra.adjoin_induction with
  | mem z hz' =>
    obtain ⟨j, c, rfl⟩ := generator_eq hadm hz'
    obtain ⟨δ, hδ, hδc⟩ := exists_mem_integers (w := w) c
    refine ⟨δ, hδ, 1, ?_⟩
    have hm : (δ : C) * c ∈ valuationRing C w := (Valuation.mem_integer_iff _ _).2 hδc
    have hmem : algebraMap C Ω ((δ : C) * c) ∈ A := A.algebraMap_mem (⟨(δ : C) * c, hm⟩ : valuationRing C w)
    have e : algebraMap (valuationRing C w) Ω δ * (∏ j, d j) ^ 1 * (algebraMap C Ω c * coordinateFunction x W θ j) =
        algebraMap C Ω ((δ : C) * c) * n j * ∏ j' ∈ Finset.univ.erase j, d j' := by
      rw [← hz j, pow_one, ← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ j), algebraMap_mem_integers, map_mul]
      ring
    rw [e]
    exact A.mul_mem (A.mul_mem hmem (hn j)) (prod_mem fun j' _ => hd j')
  | algebraMap c => exact ⟨1, by simp, 0, by simp [A.algebraMap_mem c]⟩
  | add a b _ _ ha hb =>
    obtain ⟨δ₁, h₁, N₁, m₁⟩ := ha
    obtain ⟨δ₂, h₂, N₂, m₂⟩ := hb
    refine ⟨δ₁ * δ₂, by simpa using mul_ne_zero h₁ h₂, N₁ + N₂, ?_⟩
    have e : algebraMap (valuationRing C w) Ω (δ₁ * δ₂) * (∏ j, d j) ^ (N₁ + N₂) * (a + b) =
        algebraMap (valuationRing C w) Ω δ₂ * (∏ j, d j) ^ N₂ * (algebraMap (valuationRing C w) Ω δ₁ * (∏ j, d j) ^ N₁ * a) +
        algebraMap (valuationRing C w) Ω δ₁ * (∏ j, d j) ^ N₁ * (algebraMap (valuationRing C w) Ω δ₂ * (∏ j, d j) ^ N₂ * b) := by
      rw [map_mul, pow_add]; ring
    rw [e]
    exact A.add_mem (A.mul_mem (A.mul_mem (A.algebraMap_mem _) (A.pow_mem hD _)) m₁)
      (A.mul_mem (A.mul_mem (A.algebraMap_mem _) (A.pow_mem hD _)) m₂)
  | mul a b _ _ ha hb =>
    obtain ⟨δ₁, h₁, N₁, m₁⟩ := ha
    obtain ⟨δ₂, h₂, N₂, m₂⟩ := hb
    refine ⟨δ₁ * δ₂, by simpa using mul_ne_zero h₁ h₂, N₁ + N₂, ?_⟩
    have e : algebraMap (valuationRing C w) Ω (δ₁ * δ₂) * (∏ j, d j) ^ (N₁ + N₂) * (a * b) =
        (algebraMap (valuationRing C w) Ω δ₁ * (∏ j, d j) ^ N₁ * a) *
          (algebraMap (valuationRing C w) Ω δ₂ * (∏ j, d j) ^ N₂ * b) := by
      rw [map_mul, pow_add]; ring
    rw [e]
    exact A.mul_mem m₁ m₂

end

theorem exists_common_denominator (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : LocalUniformizationOfClearingDenominators p w C := by
  classical
  intro _ _ r s x W θ hsh _ A hA
  obtain ⟨t, ht⟩ := hA.1
  choose n hn d hd hd0 hnd using fun j => exists_representative hA (numerator_mem (C := C) x W θ j)
  have hz : ∀ j, coordinateFunction x W θ j * d j = n j := fun j => by rw [hnd j, div_mul_cancel₀ _ (hd0 j)]
  have hAK : ∀ a ∈ A, a ∈ grothendieckGroup C x W θ := fun a ha =>
    (hA.2.2 a).2 ⟨a, ha, 1, A.one_mem, (div_one a).symm⟩
  have htA : ∀ a ∈ t, a ∈ A := fun a ha => ht ▸ Algebra.subset_adjoin ha
  refine ⟨(t ∪ Finset.univ.image d).filter (· ≠ 0), fun φ hφ => ?_, fun π x' hadm hsee => ?_⟩
  · obtain ⟨hφ1, hφ0⟩ := Finset.mem_filter.1 hφ
    refine ⟨hAK φ ?_, hφ0⟩
    rcases Finset.mem_union.1 hφ1 with h | h
    · exact htA φ h
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
      exact hd j
  have hx' := ne_zero_of_isAdmissible hsh.1.1 hadm
  have hR : ∀ a ∈ A, a ∈ LocalizedCoordinateRing w C π x' W θ := by
    intro a ha
    have hsub : (t : Set Ω) ⊆ valuationCenterSubset (BlowupChartRing w C π x' W θ) := by
      intro b hb
      by_cases hb0 : b = 0
      · rw [hb0]; exact (valuationCenterSubset (BlowupChartRing w C π x' W θ)).zero_mem
      · exact (hsee b (Finset.mem_filter.2 ⟨Finset.mem_union_left _ hb, hb0⟩)).2.1 (hA.2.1 b (htA b hb))
    rw [← ht] at ha
    exact Algebra.adjoin_le hsub ha
  refine ⟨hR, fun f hf => ?_⟩
  have hf' : ∃ g ∈ BlowupChartRing w C π x' W θ, ∃ h ∈ BlowupChartRing w C π x' W θ, w h = 1 ∧ f = g / h := hf
  obtain ⟨g, hg, h, hh, wh, rfl⟩ := hf'
  obtain ⟨δ₁, h₁, N₁, m₁⟩ := mul_mem_chartRing hadm n d hn hd hz hg
  obtain ⟨δ₂, h₂, N₂, m₂⟩ := mul_mem_chartRing hadm n d hn hd hz hh
  have hD : (∏ j, d j) ∈ A := prod_mem fun j _ => hd j
  have hDm : Monomialization w C (LocalizedCoordinateRing w C π x' W θ) x' (∏ j, d j) :=
    Finset.prod_induction d (Monomialization w C (LocalizedCoordinateRing w C π x' W θ) x') (fun _ _ ha hb => ha.mul hx' hb) Monomialization.one
      fun j _ => (hsee (d j) (Finset.mem_filter.2 ⟨Finset.mem_union_right _
        (Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩), hd0 j⟩)).1
  have hh0 : h ≠ 0 := ne_zero_of_valuation_eq_one wh
  refine ⟨algebraMap C Ω ((δ₁ : C) * δ₂) * (h * (∏ j, d j) ^ (N₁ + N₂)), ?_, ?_, ?_⟩
  · have e : algebraMap C Ω ((δ₁ : C) * δ₂) * (h * (∏ j, d j) ^ (N₁ + N₂)) =
        (algebraMap (valuationRing C w) Ω δ₁ * (∏ j, d j) ^ N₁) *
          (algebraMap (valuationRing C w) Ω δ₂ * (∏ j, d j) ^ N₂ * h) := by
      rw [algebraMap_mem_integers, algebraMap_mem_integers, map_mul, pow_add]; ring
    rw [e]
    exact A.mul_mem (A.mul_mem (A.algebraMap_mem _) (A.pow_mem hD _)) m₂
  · exact Monomialization.const_mul _ (mul_ne_zero h₁ h₂)
      (Monomialization.unit_mul (mem_center_of_mem hh) wh (hDm.pow hx' _))
  · have e : g / h * (algebraMap C Ω ((δ₁ : C) * δ₂) * (h * (∏ j, d j) ^ (N₁ + N₂))) =
        (algebraMap (valuationRing C w) Ω δ₂ * (∏ j, d j) ^ N₂) *
          (algebraMap (valuationRing C w) Ω δ₁ * (∏ j, d j) ^ N₁ * g) := by
      rw [div_mul_eq_mul_div, div_eq_iff hh0, algebraMap_mem_integers, algebraMap_mem_integers, map_mul, pow_add]; ring
    rw [e]
    exact A.mul_mem (A.mul_mem (A.algebraMap_mem _) (A.pow_mem hD _)) m₁

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.LocalUniformizationReduction

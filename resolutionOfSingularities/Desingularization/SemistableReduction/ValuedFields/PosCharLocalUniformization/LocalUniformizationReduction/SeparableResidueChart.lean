import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationReduction.CommonDenominator
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.LocalUniformizationReduction
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

def MaximalEquality {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) {r s : ℕ} (π : C) (x' : Fin r → Ω)
    (W : Fin s → Ω) (θ : Ω) : Prop :=
  ∀ f ∈ LocalizedCoordinateRing w C π x' W θ, w f < 1 → ∃ (ϖ : C) (a₀ a' : Ω) (a : Fin r → Ω),
    w (algebraMap C Ω ϖ) < 1 ∧ a₀ ∈ LocalizedCoordinateRing w C π x' W θ ∧ a' ∈ LocalizedCoordinateRing w C π x' W θ ∧ (∀ i, a i ∈ LocalizedCoordinateRing w C π x' W θ) ∧
    f = algebraMap C Ω ϖ * a₀ + a' * chartCoordinate π x' + ∑ i, a i * x' i

def SeparableResidueField {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) {r s : ℕ} (π : C) (x' : Fin r → Ω)
    (W : Fin s → Ω) (θ : Ω) : Prop :=
  ∀ f ∈ LocalizedCoordinateRing w C π x' W θ, ∃ G : (MvPolynomial (Fin s) (valuationRing C w))[X],
    w ((G.map (MvPolynomial.aeval W).toRingHom).eval f) < 1 ∧
    w ((derivative (G.map (MvPolynomial.aeval W).toRingHom)).eval f) = 1

def InvariantEquality {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) {r s : ℕ} (x : Fin r → Ω)
    (W : Fin s → Ω) (θ : Ω) : Prop :=
  r = rationalRank C (restrict w (grothendieckGroup C x W θ)) ∧ s = residueTranscendenceDegree C (restrict w (grothendieckGroup C x W θ)) ∧
    ((r + 0 + s : ℕ) : Cardinal.{u}) = Algebra.trdeg C (grothendieckGroup C x W θ)

def LocalUniformizationOfMaximalEquality (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (r s : ℕ) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω),
    IsSemistableShape w C x W θ → OrthogonalTheta w C x W θ → ∀ (π : C) (x' : Fin r → Ω), IsAdmissible w C x π x' → MaximalEquality w C π x' W θ

def LocalUniformizationOfSeparableResidueField (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (r s : ℕ) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω),
    IsSemistableShape w C x W θ → OrthogonalTheta w C x W θ → ∀ (π : C) (x' : Fin r → Ω), IsAdmissible w C x π x' → SeparableResidueField w C π x' W θ

def LocalUniformizationOfInvariantEquality (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (r s : ℕ) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω),
    IsSemistableShape w C x W θ → OrthogonalTheta w C x W θ → InvariantEquality w C x W θ

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω} {r s : ℕ}
  {x x' : Fin r → Ω} {W : Fin s → Ω} {θ : Ω} {π : C}

theorem valuation_lift_eq_one (hsh : IsSemistableShape w C x W θ) (l : Fin s) : w (W l) = 1 := by
  classical
  have h := hsh.2.1 (MvPolynomial.X l) (fun d => by
      rw [MvPolynomial.coeff_X']
      split_ifs <;> simp)
    ⟨Finsupp.single l 1, by rw [MvPolynomial.coeff_X]; simp⟩
  simpa [evalWeight] using h

theorem valuation_le_one_of_mem_chartRing (hsh : IsSemistableShape w C x W θ) (hadm : IsAdmissible w C x π x') {f : Ω} (hf : f ∈ BlowupChartRing w C π x' W θ) :
    w f ≤ 1 := by
  have hP : 0 < w (∏ i, x' i) := lt_of_le_of_lt zero_le hadm.2.2.2
  have hf' : f ∈ Algebra.adjoin (valuationRing C w) ({chartCoordinate π x'} ∪ Set.range x' ∪ Set.range W ∪ {θ} : Set Ω) := hf
  clear hf
  induction hf' using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with ((h | ⟨i, rfl⟩) | ⟨l, rfl⟩) | h
    · rw [Set.mem_singleton_iff] at h
      subst h
      rw [chartCoordinate, map_div₀]
      exact ((div_lt_one₀ hP).2 hadm.2.2.2).le
    · exact (hadm.2.1 i).le
    · exact (valuation_lift_eq_one hsh l).le
    · rw [Set.mem_singleton_iff] at h
      subst h
      exact hsh.2.2.1.1
  | algebraMap c => exact (Valuation.mem_integer_iff _ _).1 c.2
  | add a b _ _ ha hb => exact (w.map_add a b).trans (max_le ha hb)
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_le_one' ha hb

theorem chartRing_le_baseSubfield (hadm : IsAdmissible w C x π x') {f : Ω} (hf : f ∈ BlowupChartRing w C π x' W θ) : f ∈ grothendieckGroup C x W θ := by
  have hx : ∀ i, x i ∈ grothendieckGroup C x W θ := fun i => IntermediateField.subset_adjoin C _ (Or.inl (Or.inl ⟨i, rfl⟩))
  obtain ⟨⟨c, -, hx'⟩, -⟩ := hadm
  have hx'K : ∀ i, x' i ∈ grothendieckGroup C x W θ := fun i => by
    rw [hx' i]; exact div_mem (hx i) ((grothendieckGroup C x W θ).algebraMap_mem _)
  have hf' : f ∈ Algebra.adjoin (valuationRing C w) ({chartCoordinate π x'} ∪ Set.range x' ∪ Set.range W ∪ {θ} : Set Ω) := hf
  clear hf
  induction hf' using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with ((h | ⟨i, rfl⟩) | ⟨l, rfl⟩) | h
    · rw [Set.mem_singleton_iff] at h
      subst h
      exact div_mem ((grothendieckGroup C x W θ).algebraMap_mem _) (prod_mem fun i _ => hx'K i)
    · exact hx'K i
    · exact IntermediateField.subset_adjoin C _ (Or.inl (Or.inr ⟨l, rfl⟩))
    · rw [Set.mem_singleton_iff] at h
      subst h
      exact IntermediateField.subset_adjoin C _ (Or.inr rfl)
  | algebraMap c => exact (grothendieckGroup C x W θ).algebraMap_mem (c : C)
  | add a b _ _ ha hb => exact add_mem ha hb
  | mul a b _ _ ha hb => exact mul_mem ha hb

theorem adjoin_mul_mem (hadm : IsAdmissible w C x π x') {t : Ω}
    (ht : t ∈ Algebra.adjoin C (Set.range x ∪ Set.range W ∪ {θ})) :
    ∃ δ : valuationRing C w, (δ : C) ≠ 0 ∧ algebraMap (valuationRing C w) Ω δ * t ∈ BlowupChartRing w C π x' W θ := by
  obtain ⟨⟨c, hc, hx'⟩, -⟩ := hadm
  have hocB : ∀ d : C, w (algebraMap C Ω d) ≤ 1 → algebraMap C Ω d ∈ BlowupChartRing w C π x' W θ := fun d hd =>
    (BlowupChartRing w C π x' W θ).algebraMap_mem (⟨d, (Valuation.mem_integer_iff _ _).2 hd⟩ : valuationRing C w)
  induction ht using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with (⟨i, rfl⟩ | ⟨l, rfl⟩) | h
    · obtain ⟨δ, hδ, hδc⟩ := exists_mem_integers (w := w) (c i)
      refine ⟨δ, hδ, ?_⟩
      have hxi : x i = algebraMap C Ω (c i) * x' i := by
        have := (_root_.map_ne_zero (algebraMap C Ω)).2 (hc i)
        rw [hx' i]; field_simp
      rw [hxi, ← mul_assoc, algebraMap_mem_integers, ← map_mul]
      exact (BlowupChartRing w C π x' W θ).mul_mem (hocB _ hδc) (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))))
    · exact ⟨1, by simp, by rw [map_one, one_mul]; exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨l, rfl⟩))⟩
    · rw [Set.mem_singleton_iff] at h
      subst h
      exact ⟨1, by simp, by rw [map_one, one_mul]; exact Algebra.subset_adjoin (Or.inr rfl)⟩
  | algebraMap d =>
    obtain ⟨δ, hδ, hδc⟩ := exists_mem_integers (w := w) d
    exact ⟨δ, hδ, by rw [algebraMap_mem_integers, ← map_mul]; exact hocB _ hδc⟩
  | add a b _ _ ha hb =>
    obtain ⟨δ₁, h₁, m₁⟩ := ha
    obtain ⟨δ₂, h₂, m₂⟩ := hb
    refine ⟨δ₁ * δ₂, by simpa using mul_ne_zero h₁ h₂, ?_⟩
    have e : algebraMap (valuationRing C w) Ω (δ₁ * δ₂) * (a + b) = algebraMap (valuationRing C w) Ω δ₂ * (algebraMap (valuationRing C w) Ω δ₁ * a) +
        algebraMap (valuationRing C w) Ω δ₁ * (algebraMap (valuationRing C w) Ω δ₂ * b) := by rw [map_mul]; ring
    rw [e]
    exact add_mem (mul_mem ((BlowupChartRing w C π x' W θ).algebraMap_mem _) m₁) (mul_mem ((BlowupChartRing w C π x' W θ).algebraMap_mem _) m₂)
  | mul a b _ _ ha hb =>
    obtain ⟨δ₁, h₁, m₁⟩ := ha
    obtain ⟨δ₂, h₂, m₂⟩ := hb
    refine ⟨δ₁ * δ₂, by simpa using mul_ne_zero h₁ h₂, ?_⟩
    have e : algebraMap (valuationRing C w) Ω (δ₁ * δ₂) * (a * b) =
        (algebraMap (valuationRing C w) Ω δ₁ * a) * (algebraMap (valuationRing C w) Ω δ₂ * b) := by rw [map_mul]; ring
    rw [e]
    exact mul_mem m₁ m₂

theorem isAffine_chart (hsh : IsSemistableShape w C x W θ) (hadm : IsAdmissible w C x π x') :
    IsAffine w (grothendieckGroup C x W θ) (BlowupChartRing w C π x' W θ) := by
  refine ⟨Subalgebra.fg_def.2 ⟨_, (((Set.finite_singleton _).union (Set.finite_range _)).union
    (Set.finite_range _)).union (Set.finite_singleton _), rfl⟩, fun f hf => valuation_le_one_of_mem_chartRing hsh hadm hf, fun f => ⟨fun hf => ?_, ?_⟩⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hf
    obtain ⟨δ₁, h₁, m₁⟩ := adjoin_mul_mem hadm ha
    obtain ⟨δ₂, h₂, m₂⟩ := adjoin_mul_mem hadm hb
    have h₁' : algebraMap (valuationRing C w) Ω δ₁ ≠ 0 := by rw [algebraMap_mem_integers]; exact (_root_.map_ne_zero _).2 h₁
    have h₂' : algebraMap (valuationRing C w) Ω δ₂ ≠ 0 := by rw [algebraMap_mem_integers]; exact (_root_.map_ne_zero _).2 h₂
    refine ⟨algebraMap (valuationRing C w) Ω δ₂ * (algebraMap (valuationRing C w) Ω δ₁ * a),
      mul_mem ((BlowupChartRing w C π x' W θ).algebraMap_mem _) m₁,
      algebraMap (valuationRing C w) Ω δ₁ * (algebraMap (valuationRing C w) Ω δ₂ * b),
      mul_mem ((BlowupChartRing w C π x' W θ).algebraMap_mem _) m₂, ?_⟩
    rw [show algebraMap (valuationRing C w) Ω δ₂ * (algebraMap (valuationRing C w) Ω δ₁ * a) =
        (algebraMap (valuationRing C w) Ω δ₁ * algebraMap (valuationRing C w) Ω δ₂) * a by ring,
      show algebraMap (valuationRing C w) Ω δ₁ * (algebraMap (valuationRing C w) Ω δ₂ * b) =
        (algebraMap (valuationRing C w) Ω δ₁ * algebraMap (valuationRing C w) Ω δ₂) * b by ring,
      mul_div_mul_left _ _ (mul_ne_zero h₁' h₂')]
  · rintro ⟨g, hg, h, hh, rfl⟩
    exact div_mem (chartRing_le_baseSubfield hadm hg) (chartRing_le_baseSubfield hadm hh)

theorem isValueIndependent_chartCoordinates (hsh : IsSemistableShape w C x W θ) (hadm : IsAdmissible w C x π x') :
    Desingularization.SemistableReduction.PositiveCharUniformization.IsValueIndependent (w.comap (algebraMap C Ω)) w x' := by
  refine ⟨ne_zero_of_isAdmissible hsh.1.1 hadm, fun a γ hγ h => ?_⟩
  obtain ⟨⟨c, hc, hx'⟩, -⟩ := hadm
  have hxi : ∀ i, w (x i) = w (x' i) * w (algebraMap C Ω (c i)) := fun i => by
    have := (_root_.map_ne_zero (algebraMap C Ω)).2 (hc i)
    rw [hx' i, map_div₀, div_mul_cancel₀]
    exact (Valuation.ne_zero_iff w).2 this
  refine hsh.1.2 a (γ * ∏ i, c i ^ a i) (mul_ne_zero hγ (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hc i))) ?_
  simp only [hxi, mul_zpow, Finset.prod_mul_distrib]
  rw [h]
  show w (algebraMap C Ω γ) * _ = w (algebraMap C Ω (γ * ∏ i, c i ^ a i))
  rw [map_mul (algebraMap C Ω), map_mul w, map_prod (algebraMap C Ω), map_prod w]
  simp only [map_zpow₀]

end

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.LocalUniformizationReduction

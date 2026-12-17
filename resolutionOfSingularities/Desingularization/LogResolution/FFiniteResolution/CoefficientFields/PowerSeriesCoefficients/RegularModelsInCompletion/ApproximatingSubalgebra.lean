import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.RegularModelsInCompletion.ClosureSubfieldOfCompletion
open scoped NNReal IntermediateField
open IsLocalRing

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

variable (p : ℕ) [Fact p.Prime] (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

def CompletionIsRegularWithValuationMaxIdeal {κ : Subfield Ω} {n : ℕ} {τ : Fin n → Ω} (d : RegularLocalChartData p w κ τ) : Prop :=
  ∃ _ : IsRegularLocalRing (completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d)),
  IsAdicComplete (maximalIdeal (completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d))) (completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d)) ∧
  (∀ f : completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d), f ∈ maximalIdeal _ ↔ w (f : Ω) < 1) ∧
  Ideal.span (Set.range (Fin.append (boundaryCoordInCompletion p w d) (paramInCompletion p w d))) = maximalIdeal _ ∧
  ringKrullDim (completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d)) = d.r + d.c ∧
  (∀ i, Prime (boundaryCoordInCompletion p w d i)) ∧
  PBasisAndFrobeniusFiniteness.PSpansWithin p (adicCompletion w d.R.toSubring) (Fin.append (Fin.append (fun i => ((d.x i : d.R) : Ω))
    (fun i => ((d.y i : d.R) : Ω))) (fun i => ((d.W i : d.R) : Ω)))

def CompletionIsRegularWithValuationMaxIdealOfIsComplete : Prop :=
  ThickLocalUniformization.IsCompleteValuation w →
  ∀ (κ : Subfield Ω) (K : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w K) → ThickLocalUniformization.IsThick p (Desingularization.restrict w K) →
    ∀ (A₀ : Subalgebra κ K), A₀.FG → (∀ f : K, ∃ a ∈ A₀, ∃ b ∈ A₀, f = a / b) → (∀ g ∈ A₀, w (g : Ω) ≤ 1) →
    ∀ (N : ℕ) (τ : Fin N → K) (d : RegularLocalChartData p w κ (fun i => (τ i : Ω))), (∀ i, τ i ∈ A₀) → ThickLocalUniformization.IsPBasis p τ →
      (∀ g ∈ A₀, (g : Ω) ∈ adicCompletion w d.R.toSubring) → CoordsIsPBasisOfClosure p w K d → HasRankAndResidueCoords p w K d →
      (∀ f ∈ d.R, f ∈ monomialFractionClosure w ((A₀.map K.val : Subalgebra κ Ω) : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω))) →
      CompletionIsRegularWithValuationMaxIdeal p Ω w d

def IsApproximatingSubalgebra {κ : Subfield Ω} (K : IntermediateField κ Ω) (A₀ : Subalgebra κ K) {n : ℕ} {τ : Fin n → Ω}
    (d : RegularLocalChartData p w κ τ) (A : Subalgebra κ K) (m j : K) (u0 : Fin (d.r + d.c) → K) (W0 : Fin d.s → K) : Prop :=
  A.FG ∧ A₀ ≤ A ∧ m ∈ A₀ ∧ IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (m : Ω) ∧
  (∀ f ∈ A, ∃ k : ℕ, ∃ a ∈ A₀, f = a / m ^ k) ∧ (∀ f ∈ A, (f : Ω) ∈ adicCompletion w d.R.toSubring) ∧
  (∀ s ∈ adicCompletion w d.R.toSubring, ∃ a ∈ A, ∃ b ∈ A, w (b : Ω) = 1 ∧ w (s - (a : Ω) / b) < 1) ∧
  (∀ i, u0 i ∈ A) ∧ (∀ i, W0 i ∈ A) ∧
  (∀ i : Fin d.r, ∃ e : Ω, e ∈ adicCompletion w d.R.toSubring ∧ e ≠ 0 ∧ e⁻¹ ∈ adicCompletion w d.R.toSubring ∧
    (u0 (Fin.castAdd d.c i) : Ω) = ((d.x i : d.R) : Ω) * e) ∧
  (∀ f ∈ adicCompletion w d.R.toSubring, w f < 1 ↔
    ∃ c : Fin (d.r + d.c) → Ω, (∀ i, c i ∈ adicCompletion w d.R.toSubring) ∧ f = ∑ i, c i * (u0 i : Ω)) ∧
  (∀ a : (Fin d.s → Fin p) → Ω, (∀ I, a I ∈ adicCompletion w d.R.toSubring) →
    w (∑ I, (∏ i, (W0 i : Ω) ^ (I i : ℕ)) * a I ^ p) < 1 → ∀ I, w (a I) < 1) ∧
  PBasisAndFrobeniusFiniteness.PSpansWithin p (adicCompletion w d.R.toSubring) (Fin.append (fun i => (u0 i : Ω)) (fun i => (W0 i : Ω))) ∧
  PIndependentWithin p (closureSubfield w (K : Set Ω) : Set Ω) (Fin.append (fun i => (u0 i : Ω)) (fun i => (W0 i : Ω))) ∧
  PBasisAndFrobeniusFiniteness.PSpansWithin p (K : Set Ω) (Fin.append (fun i => (u0 i : Ω)) (fun i => (W0 i : Ω))) ∧
  j ∈ A ∧ j ≠ 0 ∧ IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (j : Ω) ∧
  ∀ a ∈ A, ∃ b : (Fin (d.r + d.c + d.s) → Fin p) → K, (∀ I, b I ∈ A) ∧
    (j : Ω) ^ p * a = ∑ I, (∏ i, (Fin.append (fun i => (u0 i : Ω)) (fun i => (W0 i : Ω)) i) ^ (I i : ℕ)) * (b I : Ω) ^ p

def ExistsApproximatingSubalgebra : Prop :=
  ∀ (κ : Subfield Ω) (K : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w K) → ThickLocalUniformization.IsThick p (Desingularization.restrict w K) →
    ∀ (A₀ : Subalgebra κ K), A₀.FG → (∀ f : K, ∃ a ∈ A₀, ∃ b ∈ A₀, f = a / b) → (∀ g ∈ A₀, w (g : Ω) ≤ 1) →
    ∀ (N : ℕ) (τ : Fin N → K) (d : RegularLocalChartData p w κ (fun i => (τ i : Ω))), (∀ i, τ i ∈ A₀) → ThickLocalUniformization.IsPBasis p τ →
      (∀ g ∈ A₀, (g : Ω) ∈ adicCompletion w d.R.toSubring) → CoordsIsPBasisOfClosure p w K d → HasRankAndResidueCoords p w K d →
      (∀ f ∈ d.R, f ∈ monomialFractionClosure w ((A₀.map K.val : Subalgebra κ Ω) : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω))) →
      CompletionIsRegularInClosure p w K d →
      (∃ b₀ : K, IsPSpanningMultiplier p A₀ τ b₀ ∧ IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (b₀ : Ω)) →
      ∃ (A : Subalgebra κ K) (m j : K) (u0 : Fin (d.r + d.c) → K) (W0 : Fin d.s → K), IsApproximatingSubalgebra p Ω w K A₀ d A m j u0 W0

def ExistsRegularModelOfApproximatingSubalgebra : Prop :=
  ∀ (κ : Subfield Ω) (K : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w K) → ThickLocalUniformization.IsThick p (Desingularization.restrict w K) →
    ∀ (A₀ : Subalgebra κ K), A₀.FG → (∀ f : K, ∃ a ∈ A₀, ∃ b ∈ A₀, f = a / b) → (∀ g ∈ A₀, w (g : Ω) ≤ 1) →
    ∀ (N : ℕ) (τ : Fin N → K) (d : RegularLocalChartData p w κ (fun i => (τ i : Ω))), (∀ i, τ i ∈ A₀) → ThickLocalUniformization.IsPBasis p τ →
      (∀ g ∈ A₀, (g : Ω) ∈ adicCompletion w d.R.toSubring) → CoordsIsPBasisOfClosure p w K d → HasRankAndResidueCoords p w K d →
      CompletionIsRegularInClosure p w K d →
      ∀ (A : Subalgebra κ K) (m j : K) (u0 : Fin (d.r + d.c) → K) (W0 : Fin d.s → K), IsApproximatingSubalgebra p Ω w K A₀ d A m j u0 W0 →
      ∀ (hκ : ∀ c : κ, (c : Ω) ∈ adicCompletion w d.R.toSubring) (hr : d.r = Desingularization.rationalRank (Desingularization.restrict w K))
        (x0 : Fin (Desingularization.rationalRank (Desingularization.restrict w K)) → K) (u : Fin (Desingularization.rationalRank (Desingularization.restrict w K)) → Ω),
        (∀ i, u i ∈ adicCompletion w d.R.toSubring ∧ u i ≠ 0 ∧ (u i)⁻¹ ∈ adicCompletion w d.R.toSubring ∧
          (x0 i : Ω) = ((d.x (Fin.cast hr.symm i) : d.R) : Ω) * u i) →
        ∀ hx : ∀ i, x0 i ∈ MonomialFractionClosure.intersectCompletion w K d.R.toSubring (fun y => (d.dom ⟨y, y.2⟩).1) hκ,
          (∃ (c : ℕ) (y : Fin c → MonomialFractionClosure.intersectCompletion w K d.R.toSubring (fun y => (d.dom ⟨y, y.2⟩).1) hκ),
            Desingularization.IsRegularLocalModel (Desingularization.restrict w K) (MonomialFractionClosure.intersectCompletion w K d.R.toSubring (fun y => (d.dom ⟨y, y.2⟩).1) hκ)
              (Fin.append (fun i => ⟨x0 i, hx i⟩) y)) ∧
          ∃ (A' : Subalgebra κ K) (b : K), A'.FG ∧ A₀ ≤ A' ∧ b ∈ A₀ ∧ b ≠ 0 ∧
            IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (b : Ω) ∧
            (∀ f ∈ A', ∃ n : ℕ, ∃ a ∈ A₀, f = a / b ^ n) ∧
            ∀ f : K, (f : Ω) ∈ adicCompletion w d.R.toSubring ↔ ∃ g ∈ A', ∃ h ∈ A', w (h : Ω) = 1 ∧ f = g / h

variable {p Ω w}

theorem completionIsRegularInClosure_of_withValuationMaxIdeal {κ : Subfield Ω} (K : IntermediateField κ Ω) (A₀ : Subalgebra κ K) {N : ℕ} {τ : Fin N → Ω}
    (d : RegularLocalChartData p w κ τ)
    (hD : ∀ f ∈ d.R, f ∈ monomialFractionClosure w ((A₀.map K.val : Subalgebra κ Ω) : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω)))
    (hC : CompletionIsRegularWithValuationMaxIdeal p Ω w d) : CompletionIsRegularInClosure p w K d := by
  obtain ⟨i1, h1, h2, h3, h4, h5, h6⟩ := hC
  exact ⟨i1, h1, h2, h3, h4, h5, h6, Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CompletionInClosure.adicCompletion_subset_closureSubfield w K A₀ d hD⟩

theorem regularModelLocalization_of_existsRegularModelOfApproximating (hc : ThickLocalUniformization.IsCompleteValuation w) (h1 : CompletionIsRegularWithValuationMaxIdealOfIsComplete p Ω w) (h2 : ExistsApproximatingSubalgebra p Ω w)
    (h3 : ExistsRegularModelOfApproximatingSubalgebra p Ω w) : RegularModelLocalizationOfIntersectCompletion p Ω w := by
  intro κ K hκ hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hD hb hκ' hr x0 u hu hx
  have hF : CompletionIsRegularInClosure p w K d :=
    completionIsRegularInClosure_of_withValuationMaxIdeal K A₀ d hD (h1 hc κ K hκ hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hD)
  obtain ⟨A, m, j, u0, W0, hout⟩ := h2 κ K hκ hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hD hF hb
  exact h3 κ K hκ hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hF A m j u0 W0 hout hκ' hr x0 u hu hx

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

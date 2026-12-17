import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.RegularModelsInCompletion.RegularLocalModelOfAssociatedCoords
open scoped NNReal IntermediateField
open IsLocalRing

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

variable (p : ℕ) [Fact p.Prime] (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

def ExistsSubalgebraLocalizingToRegularModel : Prop :=
  ∀ (κ : Subfield Ω) (K : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w K) → ThickLocalUniformization.IsThick p (Desingularization.restrict w K) →
    ∀ (A₀ : Subalgebra κ K), A₀.FG → (∀ f : K, ∃ a ∈ A₀, ∃ b ∈ A₀, f = a / b) → (∀ g ∈ A₀, w (g : Ω) ≤ 1) →
    ∀ (N : ℕ) (τ : Fin N → K) (d : RegularLocalChartData p w κ (fun i => (τ i : Ω))), (∀ i, τ i ∈ A₀) → ThickLocalUniformization.IsPBasis p τ →
      (∀ g ∈ A₀, (g : Ω) ∈ adicCompletion w d.R.toSubring) → CoordsIsPBasisOfClosure p w K d → HasRankAndResidueCoords p w K d →
      CompletionIsRegularInClosure p w K d →
      ∀ (A : Subalgebra κ K) (m j : K) (u0 : Fin (d.r + d.c) → K) (W0 : Fin d.s → K), IsApproximatingSubalgebra p Ω w K A₀ d A m j u0 W0 →
      ∀ (hκ : ∀ c : κ, (c : Ω) ∈ adicCompletion w d.R.toSubring) (hr : d.r = Desingularization.rationalRank (Desingularization.restrict w K)),
        ∃ A'' : Subalgebra κ K, A''.FG ∧ A ≤ A'' ∧ (∀ f ∈ A'', ∃ s : ℕ, j ^ s * f ∈ A) ∧
          (∀ f : K, (f : Ω) ∈ adicCompletion w d.R.toSubring ↔ ∃ g ∈ A'', ∃ h ∈ A'', w (h : Ω) = 1 ∧ f = g / h) ∧
          ∃ (hu0 : ∀ i, u0 i ∈ MonomialFractionClosure.intersectCompletion w K d.R.toSubring (fun y => (d.dom ⟨y, y.2⟩).1) hκ)
            (y : Fin d.c → MonomialFractionClosure.intersectCompletion w K d.R.toSubring (fun y => (d.dom ⟨y, y.2⟩).1) hκ),
            Desingularization.IsRegularLocalModel (Desingularization.restrict w K) (MonomialFractionClosure.intersectCompletion w K d.R.toSubring (fun y => (d.dom ⟨y, y.2⟩).1) hκ)
              (Fin.append (fun i : Fin (Desingularization.rationalRank (Desingularization.restrict w K)) =>
                (⟨u0 (Fin.castAdd d.c (Fin.cast hr.symm i)), hu0 _⟩ :
                  MonomialFractionClosure.intersectCompletion w K d.R.toSubring (fun y => (d.dom ⟨y, y.2⟩).1) hκ)) y)

variable {p Ω w}

theorem existsRegularModelOfApproximating_of_existsSubalgebraLocalizing (h23 : ExistsSubalgebraLocalizingToRegularModel p Ω w) : ExistsRegularModelOfApproximatingSubalgebra p Ω w := by
  intro κ K hκ hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hF A m j u0 W0 hout hκ' hr x0 u hu hx
  obtain ⟨A'', hA''fg, hAA'', hA''j, hloc, hu0, y, hreg⟩ :=
    h23 κ K hκ hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hF A m j u0 W0 hout hκ' hr
  obtain ⟨-, hA0A, hm, hmm, hAm, -, -, -, -, he, -, -, -, -, -, hjA, hj0, hjm, -⟩ := hout
  choose e he using he
  obtain ⟨b, hbA0, hb0, hbm, hden⟩ := Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialCommonDenominator.exists_isMonomialInCompletion_common_denominator w d.R.toSubring (regularLocalChartData_valuation_le_one d)
    (fun i => ((d.x i : d.R) : Ω)) d.val.1 A₀ A A'' m j hm hmm hAm hjA hj0 hjm hA''j
  refine ⟨⟨d.c, y, ?_⟩, A'', b, hA''fg, hA0A.trans hAA'', hbA0, hb0, hbm, hden, hloc⟩
  exact Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AssociatedCoordinates.isRegularLocalModel_of_coords_eq_mul_units w K d.R.toSubring _ hκ' x0
    (fun i => u0 (Fin.castAdd d.c (Fin.cast hr.symm i))) hx (fun i => hu0 _) y
    (fun i => ((d.x (Fin.cast hr.symm i) : d.R) : Ω)) (fun i => d.val.1 _) u (fun i => e (Fin.cast hr.symm i))
    hu (fun i => he (Fin.cast hr.symm i)) hreg

theorem regularModelLocalization_of_existsSubalgebraLocalizing (hc : ThickLocalUniformization.IsCompleteValuation w) (h1 : CompletionIsRegularWithValuationMaxIdealOfIsComplete p Ω w) (h2 : ExistsApproximatingSubalgebra p Ω w)
    (h3 : ExistsSubalgebraLocalizingToRegularModel p Ω w) : RegularModelLocalizationOfIntersectCompletion p Ω w :=
  regularModelLocalization_of_existsRegularModelOfApproximating hc h1 h2 (existsRegularModelOfApproximating_of_existsSubalgebraLocalizing h3)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

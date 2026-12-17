import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.RegularModelsInCompletion.FiniteSubalgebraPExpansion
open scoped NNReal IntermediateField
open IsLocalRing

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

variable (p : ℕ) [Fact p.Prime] (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

def LocalizationIsRegularModelOfPExpansion : Prop :=
  ∀ (κ : Subfield Ω) (K : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w K) → ThickLocalUniformization.IsThick p (Desingularization.restrict w K) →
    ∀ (A₀ : Subalgebra κ K), A₀.FG → (∀ f : K, ∃ a ∈ A₀, ∃ b ∈ A₀, f = a / b) → (∀ g ∈ A₀, w (g : Ω) ≤ 1) →
    ∀ (N : ℕ) (τ : Fin N → K) (d : RegularLocalChartData p w κ (fun i => (τ i : Ω))), (∀ i, τ i ∈ A₀) → ThickLocalUniformization.IsPBasis p τ →
      (∀ g ∈ A₀, (g : Ω) ∈ adicCompletion w d.R.toSubring) → CoordsIsPBasisOfClosure p w K d → HasRankAndResidueCoords p w K d →
      CompletionIsRegularInClosure p w K d →
      ∀ (A : Subalgebra κ K) (m j : K) (u0 : Fin (d.r + d.c) → K) (W0 : Fin d.s → K), IsApproximatingSubalgebra p Ω w K A₀ d A m j u0 W0 →
      ∀ (hκ : ∀ c : κ, (c : Ω) ∈ adicCompletion w d.R.toSubring) (hr : d.r = Desingularization.rationalRank (Desingularization.restrict w K)) (A'' : Subalgebra κ K),
        A''.FG → A ≤ A'' → (∀ f ∈ A'', (f : Ω) ∈ adicCompletion w d.R.toSubring) → (∀ f ∈ A'', ∃ s : ℕ, j ^ s * f ∈ A) →
        (∀ f ∈ A'', ∃ a : (Fin (d.r + d.c + d.s) → Fin p) → K, (∀ I, a I ∈ A'') ∧
          (f : Ω) = ∑ I, (∏ i, (Fin.append (fun i => (u0 i : Ω)) (fun i => (W0 i : Ω)) i) ^ (I i : ℕ)) * (a I : Ω) ^ p) →
          (∀ f : K, (f : Ω) ∈ adicCompletion w d.R.toSubring ↔ ∃ g ∈ A'', ∃ h ∈ A'', w (h : Ω) = 1 ∧ f = g / h) ∧
          ∃ (hu0 : ∀ i, u0 i ∈ MonomialFractionClosure.intersectCompletion w K d.R.toSubring (fun y => (d.dom ⟨y, y.2⟩).1) hκ)
            (y : Fin d.c → MonomialFractionClosure.intersectCompletion w K d.R.toSubring (fun y => (d.dom ⟨y, y.2⟩).1) hκ),
            Desingularization.IsRegularLocalModel (Desingularization.restrict w K) (MonomialFractionClosure.intersectCompletion w K d.R.toSubring (fun y => (d.dom ⟨y, y.2⟩).1) hκ)
              (Fin.append (fun i : Fin (Desingularization.rationalRank (Desingularization.restrict w K)) =>
                (⟨u0 (Fin.castAdd d.c (Fin.cast hr.symm i)), hu0 _⟩ :
                  MonomialFractionClosure.intersectCompletion w K d.R.toSubring (fun y => (d.dom ⟨y, y.2⟩).1) hκ)) y)

variable {p Ω w}

theorem coe_fin_append {κ : Subfield Ω} {K : IntermediateField κ Ω} {a b : ℕ} (u : Fin a → K) (v : Fin b → K) :
    (fun i => ((Fin.append u v i : K) : Ω)) = Fin.append (fun i => (u i : Ω)) (fun i => (v i : Ω)) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

theorem existsSubalgebraLocalizing_of_localizationIsRegularModel (h3 : LocalizationIsRegularModelOfPExpansion p Ω w) : ExistsSubalgebraLocalizingToRegularModel p Ω w := by
  intro κ K hκ hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hF A m j u0 W0 hout hκ' hr
  have hout' := hout
  obtain ⟨hAfg, hA0A, -, -, -, hAS, -, hu0A, hW0A, -, -, -, hSp, hPIndep, hSpK, hjA, hj0, -, hB1⟩ := hout'
  have hc : ∀ i, ((Fin.append u0 W0 i : K) : Ω) = Fin.append (fun i => (u0 i : Ω)) (fun i => (W0 i : Ω)) i :=
    fun i => congrFun (coe_fin_append (Ω := Ω) (K := K) u0 W0) i
  obtain ⟨A'', h1, h2, h3', h4, h5⟩ := Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PExpansionSubalgebra.exists_fg_subalgebra_pExpansion_of_mul_pow w K hκ A₀ A hfr hA0A hAfg
    (Fin.append u0 W0) (fun i => Fin.addCases (fun i => by simpa using hu0A i) (fun i => by simpa using hW0A i) i)
    (by simp only [hc]; exact hPIndep) (by simp only [hc]; exact hSpK) d.R.toSubring (regularLocalChartData_valuation_le_one d) hF.2.2.2.2.2.2.2 hAS
    (by simp only [hc]; exact hSp) j hjA hj0 (by simp only [hc]; exact hB1)
  have h5' := h5
  simp only [hc] at h5'
  obtain ⟨hloc, hreg⟩ := h3 κ K hκ hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hF A m j u0 W0 hout hκ' hr A''
    h1 h2 h3' h4 h5'
  exact ⟨A'', h1, h2, h4, hloc, hreg⟩

theorem regularModelLocalization_of_localizationIsRegularModel (hc : ThickLocalUniformization.IsCompleteValuation w) (h1 : CompletionIsRegularWithCoordsOfIsComplete p Ω w) (h2 : ExistsApproximatingSubalgebra p Ω w)
    (h3 : LocalizationIsRegularModelOfPExpansion p Ω w) : RegularModelLocalizationOfIntersectCompletion p Ω w :=
  regularModelLocalization_of_withCoords_of_existsSubalgebra hc h1 h2 (existsSubalgebraLocalizing_of_localizationIsRegularModel h3)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

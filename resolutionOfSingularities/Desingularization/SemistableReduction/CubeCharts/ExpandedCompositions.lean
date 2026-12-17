import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.CubeCharts.CellDecompositionProperties
import Desingularization.SemistableReduction.SeriesFamilies.PresentationChains
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.CubeTranslations.HomogeneousCells
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem sumFinsuppEquivProdFinsupp_zero {a b : Type} :
    Finsupp.sumFinsuppEquivProdFinsupp (0 : (a ⊕ b) →₀ ℕ) = (0, 0) := by
  ext x <;> rfl

theorem constantCoeff_composeList_expand (l : List (LocalPresentation k K)) (f : K) : constantCoeff ((composeList l).τ f) = f := by
  induction l generalizing f with
  | nil => exact MvPowerSeries.constantCoeff_C _
  | cons p l ih =>
    show constantCoeff (compExpand p.τ (composeList l).τ f) = f
    rw [← coeff_zero_eq_constantCoeff_apply]
    show coeff (Finsupp.sumFinsuppEquivProdFinsupp (0 : (Fin p.N ⊕ (composeList l).σ) →₀ ℕ)).1
      (p.τ (coeff (Finsupp.sumFinsuppEquivProdFinsupp (0 : (Fin p.N ⊕ (composeList l).σ) →₀ ℕ)).2 ((composeList l).τ f))) = f
    rw [sumFinsuppEquivProdFinsupp_zero]
    simp only [coeff_zero_eq_constantCoeff_apply, p.id0, ih]

theorem hasCoeffsIn_composeList_expand {R : Subalgebra k K} (l : List (LocalPresentation k K)) (hl : ∀ p ∈ l, PreservesCoeffs p.τ R) :
    ∀ f ∈ R, HasCoeffsIn R ((composeList l).τ f) := by
  induction l with
  | nil =>
    intro f hf d
    have key : ∀ d : Empty →₀ ℕ, coeff d (C f : MvPowerSeries Empty K) ∈ R := by
      intro d
      rw [MvPowerSeries.coeff_C]
      split_ifs
      · exact hf
      · exact R.zero_mem
    exact key d
  | cons p l ih =>
    intro f hf d
    have h1 := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) f hf
    exact hl p (List.mem_cons_self) _ (h1 _) _

variable [Desingularization.PerfectBaseField k]

theorem fixes_torus_of_isGaussPoint (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hWeightedBoundProperties : WeightedBoundProperties k) (hCh : PresentationChainWordProperties k) (A : LocalizedFrame k) (ζ : A.Point)
    (hG : A.c.IsGaussPoint ζ ζ) : IsInvariantUnderUnitPolydisc ζ A.c.tor.τ := by
  obtain ⟨R, hRX, hcen, hRle, hζX, l, hw, hval⟩ := hG
  obtain ⟨l', rfl, hl'⟩ := hw
  have hkeep : ∀ p ∈ A.c.tor :: l', PreservesCoeffs p.τ R := fun p hp =>
    (hCh.mapsCoeffsInto_of_isMember A.c A.F.var A.F.inv hRX ((hCh.word_ok A.c hRX ⟨l', rfl, hl'⟩).1 p hp)).1
  have hbd : ∀ f ∈ R, IsBoundedOnPolydisc ζ (fun _ => (1 : ℝ)) (A.c.tor.τ f) (ζ.v f) := by
    intro f hf
    have hcoef := hasCoeffsIn_composeList_expand _ hkeep f hf
    have hB1 : IsBoundedOnPolydisc ζ (fun _ => (1 : ℝ)) ((composeList (A.c.tor :: l')).τ f) 1 :=
      hWeightedBoundProperties.keeps hcen (fun _ => ⟨zero_le_one, le_rfl⟩) hcoef
    have hB2 : IsBoundedOnPolydisc ζ (fun _ => (1 : ℝ)) ((composeList (A.c.tor :: l')).τ f) (ζ.v f) :=
      (hWeightedBoundProperties.gauss_iff hB1).1 (hval f hf).symm.le
    have hfun : (fun _ : Fin A.c.tor.N ⊕ (composeList l').σ => (1 : ℝ)) =
        Sum.elim (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) := by
      funext x; cases x <;> rfl
    have hB3 : IsBoundedOnPolydisc ζ (Sum.elim (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))) (compExpand A.c.tor.τ (composeList l').τ f) (ζ.v f) := by
      rw [← hfun]; exact hB2
    have h4 := (hWeightedBoundProperties.dbl_iff A.c.tor.τ (composeList l').τ).1 hB3
    refine ⟨fun d => ?_, fun d => ?_⟩
    · have := (h4 d 0).1
      rwa [coeff_zero_eq_constantCoeff_apply, constantCoeff_composeList_expand] at this
    · have := (h4 d 0).2
      rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_composeList_expand, hWeightedBoundProperties.rp_const, hWeightedBoundProperties.rp_const] at this
      rw [hWeightedBoundProperties.rp_const]
      simpa using this
  have hloc : IsLocalizationOf R ζ.R := (hB.spec_iff.1 ((hV.gen A.F.var hRX).2 ⟨hζX, hRle⟩)).2
  exact hWeightedBoundProperties.frac A.c.tor.τ (fun _ => zero_le_one) A.c.tor.id0 hloc hbd

end Desingularization.SemistableReduction.CubeTranslations.HomogeneousCells

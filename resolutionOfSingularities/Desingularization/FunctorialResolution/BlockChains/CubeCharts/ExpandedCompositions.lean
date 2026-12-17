import Desingularization.SemistableReduction.CubeCharts.ExpandedCompositions
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.CellDecompositionProperties
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.CubeTranslations.HomogeneousCells
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

variable [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.HomogeneousCells.fixes_torus_of_isGaussPoint (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hWeightedBoundProperties : WeightedBoundProperties k) (hCh : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (ζ : A.Point)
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

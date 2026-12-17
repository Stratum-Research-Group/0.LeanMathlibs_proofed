import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.CubeCharts.CellDecompositionProperties
import Desingularization.SemistableReduction.PolydiscInvariance.WeightedBounds
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u

namespace CellCovering

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma spanIn_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ (R : Set K)) : Desingularization.LogRegularModels.spanIn R S ⊆ (R : Set K) := by
  intro f hf
  unfold Desingularization.LogRegularModels.spanIn at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul a x _ hx =>
    rw [Algebra.smul_def]
    exact R.mul_mem a.2 hx

lemma idealSheaf_subset {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J) {R : Subalgebra k K}
    (hR : R ∈ W) : J R ⊆ (R : Set K) := by
  obtain ⟨⟨s, _, _, hch, hWeq⟩, _⟩ := hW
  have hR' := hR
  rw [hWeq] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hA, p, hp, rfl⟩ := hR'
  have hsub : Desingularization.LogRegularModels.spec A ⊆ W := fun x hx => by rw [hWeq]; exact Set.mem_biUnion hA hx
  obtain ⟨S, _, hSA, _, hJS⟩ := hJ A (hch A hA) hsub
  rw [hJS _ ⟨p, hp, rfl⟩]
  apply spanIn_subset
  intro x hx
  exact Algebra.subset_adjoin (Set.mem_union_left _ (hSA hx))

lemma pullback_subset {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J) (R' : Subalgebra k K) :
    Desingularization.LogRegularModels.pullback W J R' ⊆ (R' : Set K) := by
  apply spanIn_subset
  rintro f ⟨R, hR, hdom, hf⟩
  exact hdom.1 (idealSheaf_subset hW hJ hR hf)

end CellCovering

open Desingularization.SemistableReduction.CubeTranslations.CellCovering in
theorem existsCoordinateDeformationNotFixing (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hRS : RegularChartLogCoordCorrespondence k) (hAC : BallIsProductOfAxes k) (hWeightedBoundProperties : WeightedBoundProperties k)
    (hCalc : Cubes.NormCalculus k) : CellDecompositionExists.ExistsCoordinateDeformationNotFixing k := by
  intro A Ξ₁ J ζ C m hSt hQJ hζ hGd hCn hrad hm0 hm1 hlt
  obtain ⟨⟨q, hball, -⟩, hax, -⟩ := hRS.ball C
  choose α hα using hax
  have hq : ¬ IsInvariantUnderPolydisc ζ (fun _ => m) q := by
    obtain ⟨L, hr, hc, hd, -, he, hy, hW⟩ := hRS.toLog C _ hrad
    rcases L with ⟨r', c', d', e, Q, y, W, fg, sat, gen, maxl, res, sep, dim, bdry⟩
    dsimp only at hr hc hd he hy hW
    subst hr hc hd
    simp only [Fin.cast_eq_self] at he hy hW
    let L' : Desingularization.LogRegularModels.LogCoordinates C.R (A.uniformizerIdeal C.R) := ⟨C.r, C.c, C.d, e, Q, y, W, fg, sat, gen, maxl, res, sep, dim, bdry⟩
    have htay : IsLogTranslation L' 1 q := by
      obtain ⟨-, -, -, htr, -⟩ := hball
      refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
      · have := htr (Sum.inl i); simpa [L', LogCoordinateSystem.coord, LogCoordinateSystem.isMonomialIndex, he] using this
      · have := htr (Sum.inr (Sum.inl i)); simpa [L', LogCoordinateSystem.coord, LogCoordinateSystem.isMonomialIndex, hy] using this
      · have := htr (Sum.inr (Sum.inr i)); simpa [L', LogCoordinateSystem.coord, LogCoordinateSystem.isMonomialIndex, hW] using this
    have hT := hCalc.taylorExpansion A.K A.j A.F Ξ₁ J hSt.1 hQJ ζ hζ C.R hCn L' q hball.1 htay
    obtain ⟨f, hf, d, hfd⟩ := (hT.2 m hm0.le hm1.le).2
    have h0 := (hT.1 0).1 f hf 0 (by simp)
    rw [coeff_zero_eq_constantCoeff_apply, hball.1 f] at h0
    have hDn := ((hCalc.num A.K A.j A.F Ξ₁ J hSt.1 hQJ ζ hζ).2 hGd).1
    intro hfix
    have hfR : f ∈ ζ.R := C.cen.1 (pullback_subset A.F.var hQJ.1 C.R hf)
    have hb := (hfix f hfR).2 d
    rw [hWeightedBoundProperties.rp_const] at hb
    have hnm : A.idealNorm J ζ = Desingularization.LogRegularModels.idealNorm A.F.X J ζ := rfl
    linarith
  have hαax : ∀ l, IsDeformation (α l) ∧ ∀ i, α l (C.coord i) = if i = l then
      (if C.isMonomialIndex i then MvPowerSeries.C (C.coord i) * (1 + X ()) else MvPowerSeries.C (C.coord i) + X ())
      else MvPowerSeries.C (C.coord i) := fun l => (hα l).1
  have hAC' := hAC q C.coord C.isMonomialIndex α hball hαax
  have hex : ∃ l, ¬ IsInvariantUnderPolydisc ζ (fun _ => m) (α l) := by
    by_contra h
    push Not at h
    exact hq (hAC'.2.1 ζ (fun _ => m) (fun _ => hm0.le) h)
  obtain ⟨l, hl⟩ := hex
  refine ⟨l, fun α' hα' hfix => hl ?_⟩
  have hAC2 := hAC q C.coord C.isMonomialIndex (Function.update α l α') hball (by
    intro l'
    by_cases h : l' = l
    · subst h; rw [Function.update_self]; exact hα'
    · simpa [Function.update_of_ne h] using hαax l')
  have heq : (α' : A.K → MvPowerSeries Unit A.K) = α l := by
    funext f
    refine MvPowerSeries.ext fun d => ?_
    rw [Finsupp.unique_single d]
    have h1 := hAC2.1 l f (d default)
    have h2 := hAC'.1 l f (d default)
    simp only [Function.update_self] at h1
    exact h1.symm.trans h2
  rw [← heq]
  exact hfix

end Desingularization.SemistableReduction.CubeTranslations

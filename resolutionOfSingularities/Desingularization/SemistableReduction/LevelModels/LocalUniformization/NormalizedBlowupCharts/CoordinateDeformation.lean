import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.CellConditions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.WeightedBounds
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.RenamingVariables
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

namespace CellCover

variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

lemma span_subset_of_subset {R : Subalgebra vk.integer K} {S : Set K} (h : S ⊆ (R : Set K)) : span R S ⊆ (R : Set K) := by
  intro f hf
  unfold span at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul a x _ hx =>
    rw [Algebra.smul_def]
    exact R.mul_mem a.2 hx

lemma idealSheaf_subset_of_mem {W : ModelSpace vk K} {J : IdealSheaf vk K} (hW : IsSeparatedVariety W) (hJ : IsCoherentIdealSheaf W J) {R : Subalgebra vk.integer K}
    (hR : R ∈ W) : J R ⊆ (R : Set K) := by
  obtain ⟨⟨s, _, _, hch, hWeq⟩, _⟩ := hW
  have hR' := hR
  rw [hWeq] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hA, p, hp, rfl⟩ := hR'
  have hsub : spec A ⊆ W := fun x hx => by rw [hWeq]; exact Set.mem_biUnion hA hx
  obtain ⟨S, _, hSA, _, hJS⟩ := hJ A (hch A hA) hsub
  rw [hJS _ ⟨p, hp, rfl⟩]
  apply span_subset_of_subset
  intro x hx
  exact Algebra.subset_adjoin (Set.mem_union_left _ (hSA hx))

lemma pullback_subset {W : ModelSpace vk K} {J : IdealSheaf vk K} (hW : IsSeparatedVariety W) (hJ : IsCoherentIdealSheaf W J) (R' : Subalgebra vk.integer K) :
    pullback W J R' ⊆ (R' : Set K) := by
  apply span_subset_of_subset
  rintro f ⟨R, hR, hdom, hf⟩
  exact hdom.1 (idealSheaf_subset_of_mem hW hJ hR hf)

end CellCover

open Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CellCover in
theorem existsCoordinateDeformationNotFixingAtRadius (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hRS : SemistableChartLogCoordinates vk) (hAC : BallIsProductOfAxes vk) (hWeightedBoundProperties : WeightedBoundProperties vk)
    (hCalc : CubeTowers.LogTaylorCalculus vk) : ExistsCellDecomposition.ExistsCoordinateDeformationNotFixingAtRadius vk := by
  intro A Ξ₁ J ζ C m hSt hQJ hζ hGd hCn hrad hm0 hm1 hlt
  obtain ⟨⟨q, hball, -⟩, hax, -⟩ := hRS.ball C
  choose α hα using hax
  have hq : ¬ IsInvariantUnderPolydisc ζ (fun _ => m) q := by
    obtain ⟨L, hr, hc, hd, -, he, hy, hW⟩ := hRS.toLog C _ hrad.1 hrad.2
    haveI : IsEmpty (Fin C.s) := by rw [hrad.1]; infer_instance
    let e : C.CoordIndex ≃ (Fin L.r ⊕ Fin L.c ⊕ Fin L.d) :=
      Equiv.sumCongr (finCongr hr.symm) (Equiv.sumCongr (finCongr hc.symm)
        ((Equiv.sumEmpty (Fin C.d) (Fin C.s)).trans (finCongr hd.symm)))
    have hmv : IsDeformationMap (ExtensionFixing.renameVars e q) := ExtensionFixing.isDeformationMap_renameVars e hball.1
    have htay : IsLogTranslation L 1 (ExtensionFixing.renameVars e q) := by
      obtain ⟨-, -, -, htr, -⟩ := hball
      refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
      · have h : q (C.x (Fin.cast hr i)) = MvPowerSeries.C (C.x (Fin.cast hr i)) *
            (1 + MvPowerSeries.C 1 * X (Sum.inl (Fin.cast hr i))) := htr (Sum.inl (Fin.cast hr i))
        have he1 : e (Sum.inl (Fin.cast hr i)) = Sum.inl i := rfl
        rw [ExtensionFixing.renameVars_apply, he i, h, map_mul, map_add, map_one, map_mul, ExtensionFixing.renameEquiv_C, ExtensionFixing.renameEquiv_C,
          ExtensionFixing.renameEquiv_eq_rename, rename_X, he1]
      · have h : q (C.y (Fin.cast hc i)) = MvPowerSeries.C (C.y (Fin.cast hc i)) +
            MvPowerSeries.C 1 * X (Sum.inr (Sum.inl (Fin.cast hc i))) := htr (Sum.inr (Sum.inl (Fin.cast hc i)))
        have he1 : e (Sum.inr (Sum.inl (Fin.cast hc i))) = Sum.inr (Sum.inl i) := rfl
        rw [ExtensionFixing.renameVars_apply, hy i, h, map_add, map_mul, ExtensionFixing.renameEquiv_C, ExtensionFixing.renameEquiv_C,
          ExtensionFixing.renameEquiv_eq_rename, rename_X, he1]
      · have h : q (C.W (Fin.cast hd i)) = MvPowerSeries.C (C.W (Fin.cast hd i)) +
            MvPowerSeries.C 1 * X (Sum.inr (Sum.inr (Sum.inl (Fin.cast hd i)))) :=
          htr (Sum.inr (Sum.inr (Sum.inl (Fin.cast hd i))))
        have he1 : e (Sum.inr (Sum.inr (Sum.inl (Fin.cast hd i)))) = Sum.inr (Sum.inr i) := rfl
        rw [ExtensionFixing.renameVars_apply, hW i, h, map_add, map_mul, ExtensionFixing.renameEquiv_C, ExtensionFixing.renameEquiv_C,
          ExtensionFixing.renameEquiv_eq_rename, rename_X, he1]
    have hT := hCalc.taylor_expansion A.K A.j A.F Ξ₁ J hSt.1 hQJ ζ hζ C.R hCn L (ExtensionFixing.renameVars e q) hmv htay
    obtain ⟨f, hf, d, hfd⟩ := (hT.2 m hm0.le hm1.le).2
    have h0 := (hT.1 0).1 f hf 0 (by simp)
    rw [coeff_zero_eq_constantCoeff_apply, hmv f] at h0
    have hDn := ((hCalc.num A.K A.j A.F Ξ₁ J hSt.1 hQJ ζ hζ).2 hGd).1
    intro hfix
    have hfR : f ∈ ζ.R := C.cen.1 (pullback_subset A.F.var hQJ.1 C.R hf)
    have hb := (ExtensionFixing.isInvariantUnderPolydisc_renameVars e hfix f hfR).2 d
    rw [hWeightedBoundProperties.rp_const] at hb
    have hnm : A.idealNorm J ζ = idealNorm A.F.X J ζ := rfl
    linarith
  have hαax : ∀ l, IsDeformationMap (α l) ∧ ∀ i, α l (C.coord i) = if i = l then
      (if C.isMultiplicative i then MvPowerSeries.C (C.coord i) * (1 + X ()) else MvPowerSeries.C (C.coord i) + X ())
      else MvPowerSeries.C (C.coord i) := fun l => ⟨(hα l).1.1, (hα l).1.2.2⟩
  have hAC' := hAC q C.coord C.isMultiplicative α hball hαax
  have hex : ∃ l, ¬ IsInvariantUnderPolydisc ζ (fun _ => m) (α l) := by
    by_contra h
    push Not at h
    exact hq (hAC'.2.1 ζ (fun _ => m) (fun _ => hm0.le) h)
  obtain ⟨l, hl⟩ := hex
  refine ⟨l, fun α' hα' hfix => hl ?_⟩
  have hAC2 := hAC q C.coord C.isMultiplicative (Function.update α l α') hball (by
    intro l'
    by_cases h : l' = l
    · subst h; rw [Function.update_self]; exact ⟨hα'.1, hα'.2.2⟩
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

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls

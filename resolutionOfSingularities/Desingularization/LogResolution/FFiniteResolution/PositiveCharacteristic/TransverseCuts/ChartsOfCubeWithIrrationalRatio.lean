import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.IrrationalLinearIndependence
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.CubeLogRadii
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ChartsOfCubeWithIrrationalRatio
open Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables (Variable logBound)
universe u

theorem chartsOfCubeWithIrrationalRatio_of_existsCubeSystem {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k)
    (hS : BallAppending.ExistsCubeSystem k) (h2 : BallAppending.PrincipalSliceForAll k) (h5 : BallAppending.StrictDecreaseOfSmallerCodim k) : ChartsOfCubeWithIrrationalRatio k := by
  intro A m hcod hsm w hw J a b hJ ha hb hirr hout
  obtain ⟨Y, e⟩ := hS A
  subst e
  obtain ⟨s, N, c, hN, hc, hW⟩ := hout
  have hPS : (toPointwiseCalculus L Fm C Y).SliceGluing := principalSlice_gluedPoints L Fm C Y h2
  have hSt : (toPointwiseCalculus L Fm C Y).InteriorModelOfIndependentValues := strictDecrease_gluedPoints L Fm C Y h5 m hcod (resolvedForSmaller_frame Fm Y hsm)
  have hsub : (∅ : Finset Variable) ⊆ ∅ ∪ lastIndexVars s N := Finset.empty_subset _
  have hcube : IsCube (Y.A ∅) (Y.A (∅ ∪ lastIndexVars s N)) (Y.i hsub)
      (fun a : ↥((∅ ∪ lastIndexVars s N) \ ∅) => Y.μ a.1 (Finset.mem_sdiff.1 a.2).1) (fun _ => N) :=
    variableExponent_eq_const hN ▸ Y.cube hsub
  obtain ⟨W, hWs, hWsee⟩ := hW (Y.A (∅ ∪ lastIndexVars s N)) (Y.i hsub) _ _ (equivLastIndexVars s N) hcube
  let J₁ : (toPointwiseCalculus L Fm C Y).LogFunctionIndex ∅ := (⟨(J, 1), hJ, one_pos⟩ : StableRationalIdeal (Y.A ∅))
  let qa : (toPointwiseCalculus L Fm C Y).LogFunctionIndex ∅ := (⟨(a, 1), ha, one_pos⟩ : StableRationalIdeal (Y.A ∅))
  let qb : (toPointwiseCalculus L Fm C Y).LogFunctionIndex ∅ := (⟨(b, 1), hb, one_pos⟩ : StableRationalIdeal (Y.A ∅))
  let J₀ : (toPointwiseCalculus L Fm C Y).LogFunctionIndex ∅ := (⟨(mulIdeal J (mulIdeal a b), 1), isStable_mulIdeal C hJ (isStable_mulIdeal C ha hb), one_pos⟩ : StableRationalIdeal (Y.A ∅))
  have hdom : CubeVariables.PointwiseTower.BoxBoundaryPoints.SeeingDominates J₀ ((toPointwiseCalculus L Fm C Y).mul J₁ ((toPointwiseCalculus L Fm C Y).mul qa qb)) :=
    CubeVariables.PointwiseTower.BoxBoundaryPoints.seeingDominates_of_logNorm_eq fun z => by
      rw [(toPointwiseCalculus L Fm C Y).lg_mul, (toPointwiseCalculus L Fm C Y).lg_mul]
      show Real.log ((Y.A ∅).idealNorm (mulIdeal J (mulIdeal a b)) z.1) / ((1 : ℕ) : ℝ) = Real.log ((Y.A ∅).idealNorm J z.1) / ((1 : ℕ) : ℝ) +
        (Real.log ((Y.A ∅).idealNorm a z.1) / ((1 : ℕ) : ℝ) + Real.log ((Y.A ∅).idealNorm b z.1) / ((1 : ℕ) : ℝ))
      rw [idealNorm_mulIdeal L hJ.1.1 (isStable_mulIdeal C ha hb).1.1 z.2.1, idealNorm_mulIdeal L ha.1.1 hb.1.1 z.2.1,
        Real.log_mul (idealNorm_pos L hJ.1 z.2.1).ne' (mul_pos (idealNorm_pos L ha.1 z.2.1) (idealNorm_pos L hb.1 z.2.1)).ne',
        Real.log_mul (idealNorm_pos L ha.1 z.2.1).ne' (idealNorm_pos L hb.1 z.2.1).ne']
      simp
  let wL : (toPointwiseCalculus L Fm C Y).L ∅ := NormalizedTube.mk w hw
  have hcc : ∀ u ∈ lastIndexVars s N, -logBound u < logRadii s c u ∧ logRadii s c u < 0 := by
    intro u hu
    rw [logBound_of_mem_lastIndexVars hN hu]
    obtain ⟨a, rfl⟩ := mem_lastIndexVars_iff.1 hu
    rw [logRadii_apply]
    have h0 : 0 < c a := (Real.exp_pos _).trans (hc a).1
    refine ⟨?_, Real.log_neg h0 (hc a).2⟩
    have := Real.log_lt_log (Real.exp_pos _) (hc a).1
    rwa [Real.log_exp] at this
  obtain ⟨q', hq'd, hq'i⟩ : ∃ q', CubeVariables.PointwiseTower.BoxBoundaryPoints.SeeingDominates J₀ q' ∧ Irrational ((toPointwiseCalculus L Fm C Y).lg q' wL) := by
    rcases irrational_or_of_irrational_sub hirr with h | h
    · refine ⟨qa, hdom.trans (CubeVariables.PointwiseTower.BoxBoundaryPoints.seeingDominates_mul_right.trans CubeVariables.PointwiseTower.BoxBoundaryPoints.seeingDominates_mul_left), ?_⟩
      show Irrational (Real.log ((Y.A ∅).idealNorm a w) / ((1 : ℕ) : ℝ)); simpa using h
    · refine ⟨qb, hdom.trans (CubeVariables.PointwiseTower.BoxBoundaryPoints.seeingDominates_mul_right.trans CubeVariables.PointwiseTower.BoxBoundaryPoints.seeingDominates_mul_right), ?_⟩
      show Irrational (Real.log ((Y.A ∅).idealNorm b w) / ((1 : ℕ) : ℝ)); simpa using h
  have hind : LinearIndependent ℚ fun l : Fin 2 => (toPointwiseCalculus L Fm C Y).lg (![(toPointwiseCalculus L Fm C Y).pi ∅, q'] l) wL := by
    have e : (fun l : Fin 2 => (toPointwiseCalculus L Fm C Y).lg (![(toPointwiseCalculus L Fm C Y).pi ∅, q'] l) wL) =
        ![(-1 : ℝ), (toPointwiseCalculus L Fm C Y).lg q' wL] := by
      funext l; fin_cases l
      · exact (toPointwiseCalculus L Fm C Y).lg_pi _ _
      · rfl
    exact e ▸ linearIndependent_neg_one_of_irrational hq'i
  have hAw : ∀ z ∈ CubeVariables.PointwiseTower.sameValueSet wL, CubeVariables.PointwiseTower.base z ∈ CubeVariables.PointwiseTower.sameValueSet wL := fun z hz => by
    unfold CubeVariables.PointwiseTower.base; rwa [(toPointwiseCalculus L Fm C Y).pr_refl]
  have hZ0 : ∀ z : (toPointwiseCalculus L Fm C Y).L (∅ ∪ lastIndexVars s N), (toPointwiseCalculus L Fm C Y).pr Finset.subset_union_left z ∈ CubeVariables.PointwiseTower.sameValueSet wL →
      (∀ u ∈ lastIndexVars s N, ∀ hu, (toPointwiseCalculus L Fm C Y).lg ((toPointwiseCalculus L Fm C Y).mu u hu) z = logRadii s c u) →
      z ∈ (toPointwiseCalculus L Fm C Y).PS (⟨W, hWs⟩ : StableIdeal (Y.A (∅ ∪ lastIndexVars s N))) ((toPointwiseCalculus L Fm C Y).pull (Finset.empty_subset _) J₀) := by
    intro z hz hu
    obtain ⟨-, w', hw', hr⟩ := isOverClosure_of_base_mem_closure L Fm C Y wL z hz
    refine hWsee z.1 z.2 w' hw' hr fun a => ?_
    have h1 := hu _ (mem_lastIndexVars_iff.2 ⟨a, rfl⟩) (Finset.mem_union_right _ (mem_lastIndexVars_iff.2 ⟨a, rfl⟩))
    have h0 : 0 < c a := (Real.exp_pos _).trans (hc a).1
    rw [logRadii_apply] at h1
    have h3 : Real.log (z.1.v (Y.μ _ (Finset.mem_union_right _ (mem_lastIndexVars_iff.2 ⟨a, rfl⟩)))) = Real.log (c a) :=
      (logNorm_variableRationalIdeal L Fm C Y _ _ z).symm.trans h1
    exact eq_of_log_eq_log (z.1.nonneg _) h0 (hc a).2 h3
  obtain ⟨Z', hZ', -⟩ := CubeVariables.PointwiseTower.BoxBoundaryPoints.exists_model_of_linearIndependent_logNorm (G := toPointwiseCalculus L Fm C Y) (R := ∅) (U := lastIndexVars s N) hPS hSt
    (fun _ _ h => absurd h (Finset.notMem_empty _)) (logRadii s c) hcc J₀ wL 1 le_rfl
    ![(toPointwiseCalculus L Fm C Y).pi ∅, q'] (fun l => by fin_cases l; exacts [CubeVariables.PointwiseTower.BoxBoundaryPoints.seeingDominates_uniformizer, hq'd]) hind (stableIdealOne C) (⟨W, hWs⟩ : StableIdeal (Y.A (∅ ∪ lastIndexVars s N)))
    (A := CubeVariables.PointwiseTower.sameValueSet wL) (Bd := ∅) (O := ∅) (CubeVariables.PointwiseTower.BoxBoundaryPoints.isClosed_sameValueSet wL) isClosed_empty isOpen_empty
    subset_rfl (Set.empty_subset _) hAw (Set.empty_subset _) hZ0 (fun z hz => absurd hz (Set.notMem_empty _))
  refine ⟨Z'.1, Z'.2, fun w' hw' => ?_⟩
  have hin : NormalizedTube.mk w' hw'.1 ∈ CubeVariables.PointwiseTower.sameValueSet wL := fun Q => by
    show Real.log ((Y.A ∅).idealNorm Q.1.1 w') / _ = Real.log ((Y.A ∅).idealNorm Q.1.1 w) / _
    rw [hw'.2 Q.1.1 Q.2.1]
  refine near_of_mem_interior _ _ (fun u hu => ?_) (NormalizedTube.mk w' hw'.1) (hZ' hin)
  have := CubeVariables.PointwiseTower.BoxBoundaryPoints.mem_seenLocus_of_logNorm_eq (G := toPointwiseCalculus L Fm C Y) (J' := J₀)
    (fun y => by rw [(toPointwiseCalculus L Fm C Y).lg_pull, (toPointwiseCalculus L Fm C Y).pr_refl]) hu
  exact (hdom.trans CubeVariables.PointwiseTower.BoxBoundaryPoints.seeingDominates_mul_left).mem_seenLocus this

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts

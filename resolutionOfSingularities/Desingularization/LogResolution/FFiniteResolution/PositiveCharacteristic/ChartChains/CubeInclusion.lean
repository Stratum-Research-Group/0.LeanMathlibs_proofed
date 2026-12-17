import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.CubeReindex
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.LocalHypothesesAndConclusions
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeExtraVariables
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isOpenIn_self {K : Type u} [Field K] [Algebra k K] {j : ℕ} (F : TorusVarietyWithBoundary k K j) : IsOpenIn F.X F.X := by
  obtain ⟨⟨s, -, -, hch, hX⟩, -⟩ := F.var
  refine ⟨subset_rfl, fun R hR => ?_⟩
  have hR' := hR
  rw [hX] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  refine ⟨A, hch A hA, hRA, fun x hx => ?_⟩
  rw [hX]
  exact Set.mem_biUnion hA hx

theorem isRestriction_unique {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {i : K →ₐ[k] K'}
    {u : GlobalPresentations.SeminormPoint k K'} {w w' : GlobalPresentations.SeminormPoint k K} (h : IsRestriction i u w) (h' : IsRestriction i u w') : w = w' := by
  obtain ⟨R, v, _, _, _, _, _, _, _⟩ := w
  obtain ⟨R', v', _, _, _, _, _, _, _⟩ := w'
  have hR : R = R' := h.1.trans h'.1.symm
  have hv : v = v' := funext fun f => (h.2 f).trans (h'.2 f).symm
  subst hR hv
  rfl

theorem exists_isGaussPoint (hL : BallAppending.CommutativeAlgebraHypotheses k) (hGaussPointExistsUnique : GlobalPresentations.GaussPointExistsUnique k) (A : LocalizedFrame k) (w : A.Point) (hw : w ∈ A.F.tube A.space) :
    ∃ η, A.c.IsGaussPoint w η :=
  (hGaussPointExistsUnique A.K A.j A.F A.F.X A.F.X A.c (hL.localResolutionHypotheses.sm A.K A.j A.F) (isOpenIn_self A.F) A.F.inv w hw).1.exists

theorem isGaussPoint_mem_normalizedTube_and_levelSet (hL : BallAppending.CommutativeAlgebraHypotheses k) (hFC : BallAppending.FamilyHypotheses k) (hGaussPointExistsUnique : GlobalPresentations.GaussPointExistsUnique k) (hGaussPointSeparation : GlobalPresentations.GaussPointSeparation k) (A : LocalizedFrame k)
    (w : A.Point) (hw : w ∈ A.F.normalizedTube) (η : A.Point) (hη : A.c.IsGaussPoint w η) :
    η ∈ A.F.normalizedTube ∧ IsGaussPoint A η ∧ η ∈ A.levelSet w ∧ ∀ w' ∈ A.levelSet w, A.c.IsGaussPoint w' η := by
  have hm : A.F.IsNormalizedBlowup A.F.X := hL.localResolutionHypotheses.sm A.K A.j A.F
  have hop := isOpenIn_self A.F
  have t27 := (hGaussPointExistsUnique A.K A.j A.F A.F.X A.F.X A.c hm hop A.F.inv w hw.1).2 η hη
  have hηL : η ∈ A.F.normalizedTube := ⟨t27.1, t27.2.1.trans hw.2⟩
  have ginv := (hFC.gaussPointProperties.inv A.c hm hop A.F.inv w hw.1 η hη).2.1
  have t28 := (hGaussPointSeparation A.K A.j A.F A.F.X A.F.X A.c hm hop A.F.inv w ⟨hw, hw.1⟩ η hη).1
  refine ⟨hηL, ⟨t27.1, ginv⟩, ⟨hηL, fun J hJ => (t28 η ⟨hηL, t27.1⟩).1 ginv J hJ⟩, fun w' hw' => ?_⟩
  exact (t28 w' ⟨hw'.1, hw'.1.1⟩).2 hw'.2

theorem exists_eq_inl_of_mem_cubeVariables (i : ℕ) (x : CubeVariables.Variable) (hx : x ∈ CubeVariables.cubeVariables i) : ∃ l, x = Sum.inl l := by
  induction i with
  | zero => simp [CubeVariables.cubeVariables] at hx
  | succ i ih =>
    simp only [CubeVariables.cubeVariables, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact ⟨i, rfl⟩
    · exact ih hx

theorem isCube_inclusion_empty_cubeVariables (Y : CubeSystem k) (i : ℕ) : IsCube (Y.A ∅) (Y.A (CubeVariables.cubeVariables i)) (Y.i (Finset.empty_subset _))
    (fun b : ↥(CubeVariables.cubeVariables i) => Y.μ b.1 b.2) (fun _ => 1) :=
  isCube_inclusion_of_relabel Y (Finset.empty_subset _) Subtype.val (fun b => b.2) (fun b => Finset.notMem_empty _)
    Subtype.val_injective (fun y hy _ => ⟨⟨y, hy⟩, rfl⟩) _ _ (fun _ => rfl)
    (fun b => by obtain ⟨l, hl⟩ := exists_eq_inl_of_mem_cubeVariables i b.1 b.2; rw [hl]; rfl)

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeExtraVariables

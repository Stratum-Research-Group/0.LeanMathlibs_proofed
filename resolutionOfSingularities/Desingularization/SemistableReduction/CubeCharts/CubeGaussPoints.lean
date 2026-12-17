import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.CubeCharts.CubeReindex
import Desingularization.SemistableReduction.PolydiscInvariance.CubeDecompositionDefs
open scoped BigOperators
namespace Desingularization.SemistableReduction.CubeTranslations.AdjoinedVariables
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem isOpenSubspace_self {K : Type u} [Field K] [Algebra k K] {j : ℕ} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) : Desingularization.LogRegularModels.IsOpenSubspace F.X F.X := by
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
    {u : Desingularization.LogRegularModels.SeminormPoint k K'} {w w' : Desingularization.LogRegularModels.SeminormPoint k K} (h : IsRestriction i u w) (h' : IsRestriction i u w') : w = w' := by
  obtain ⟨R, v, _, _, _, _, _, _, _⟩ := w
  obtain ⟨R', v', _, _, _, _, _, _, _⟩ := w'
  have hR : R = R' := h.1.trans h'.1.symm
  have hv : v = v' := funext fun f => (h.2 f).trans (h'.2 f).symm
  subst hR hv
  rfl

theorem exists_isGaussPoint_of_mem_tube (hL : Cubes.LocalAlgebraInputs k) (hGaussPointUnique : BallPresentations.GaussPointUnique k) (A : LocalizedFrame k) (w : A.Point) (hw : w ∈ A.F.tube A.space) :
    ∃ η, A.c.IsGaussPoint w η :=
  (hGaussPointUnique A.K A.j A.F A.F.X A.F.X A.c (hL.resolutionHypotheses_of_logRegularChartProperties.sm A.K A.j A.F) (isOpenSubspace_self A.F) A.F.inv w hw).1.exists

theorem mem_link_and_isGaussPoint_of_isGaussPoint (hL : Cubes.LocalAlgebraInputs k) (hFC : Cubes.FamilyResults k) (hGaussPointUnique : BallPresentations.GaussPointUnique k) (hGaussPointSeparation : BallPresentations.GaussPointSeparation k) (A : LocalizedFrame k)
    (w : A.Point) (hw : w ∈ A.F.link) (η : A.Point) (hη : A.c.IsGaussPoint w η) :
    η ∈ A.F.link ∧ IsGaussPoint A η ∧ η ∈ A.levelSet w ∧ ∀ w' ∈ A.levelSet w, A.c.IsGaussPoint w' η := by
  have hm : A.F.IsNormalizedBlowupModel A.F.X := hL.resolutionHypotheses_of_logRegularChartProperties.sm A.K A.j A.F
  have hop := isOpenSubspace_self A.F
  have t27 := (hGaussPointUnique A.K A.j A.F A.F.X A.F.X A.c hm hop A.F.inv w hw.1).2 η hη
  have hηL : η ∈ A.F.link := ⟨t27.1, t27.2.1.trans hw.2⟩
  have ginv := (hFC.gaussPointProperties.inv A.c hm hop A.F.inv w hw.1 η hη).2.1
  have t28 := (hGaussPointSeparation A.K A.j A.F A.F.X A.F.X A.c hm hop A.F.inv w ⟨hw, hw.1⟩ η hη).1
  refine ⟨hηL, ⟨t27.1, ginv⟩, ⟨hηL, fun J hJ => (t28 η ⟨hηL, t27.1⟩).1 ginv J hJ⟩, fun w' hw' => ?_⟩
  exact (t28 w' ⟨hw'.1, hw'.1.1⟩).2 hw'.2

theorem exists_inl_of_mem_cubeVariables (i : ℕ) (x : Desingularization.Patching.Variable) (hx : x ∈ Desingularization.Patching.cubeVariables i) : ∃ l, x = Sum.inl l := by
  induction i with
  | zero => simp [Desingularization.Patching.cubeVariables] at hx
  | succ i ih =>
    simp only [Desingularization.Patching.cubeVariables, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact ⟨i, rfl⟩
    · exact ih hx

theorem isCube_incl_empty_cubeVariables (Y : CubeSystem k) (i : ℕ) : IsCube (Y.A ∅) (Y.A (Desingularization.Patching.cubeVariables i)) (Y.i (Finset.empty_subset _))
    (fun b : ↥(Desingularization.Patching.cubeVariables i) => Y.μ b.1 b.2) (fun _ => 1) :=
  isCube_incl_of_bijOn_sdiff Y (Finset.empty_subset _) Subtype.val (fun b => b.2) (fun b => Finset.notMem_empty _)
    Subtype.val_injective (fun y hy _ => ⟨⟨y, hy⟩, rfl⟩) _ _ (fun _ => rfl)
    (fun b => by obtain ⟨l, hl⟩ := exists_inl_of_mem_cubeVariables i b.1 b.2; rw [hl]; rfl)

end Desingularization.SemistableReduction.CubeTranslations.AdjoinedVariables

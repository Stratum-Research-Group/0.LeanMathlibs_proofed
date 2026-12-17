import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.CubeReindexing
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussPointLocalStructure
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CubeExtraVariables
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem isOpenSubspace_self {K : Type u} [Field K] [Algebra k K] {j : ℕ} (F : EquivariantVarietyWithBoundary vk K j) : IsOpenSubspace F.X F.X := by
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
    {u : GlobalPrincipalization.SeminormPoint vk K'} {w w' : GlobalPrincipalization.SeminormPoint vk K} (h : IsRestriction i u w) (h' : IsRestriction i u w') : w = w' := by
  obtain ⟨R, v, _, _, _, _, _, _, _⟩ := w
  obtain ⟨R', v', _, _, _, _, _, _, _⟩ := w'
  have hR : R = R' := h.1.trans h'.1.symm
  have hv : v = v' := funext fun f => (h.2 f).trans (h'.2 f).symm
  subst hR hv
  rfl

theorem exists_isGauss_of_mem_tube (hL : CubeTowers.AlgebraicLemmas vk) (hExistsUniqueGaussPoint : GlobalPrincipalization.ExistsUniqueGaussPoint vk) (A : LocalizedFrame vk) (w : A.Point) (hw : w ∈ A.F.tube A.variety) :
    ∃ η, A.c.IsGaussPoint w η :=
  (hExistsUniqueGaussPoint A.K A.j A.F A.F.X A.F.X A.c (hL.standing_hypotheses.sm A.K A.j A.F) (isOpenSubspace_self A.F) A.F.inv w hw).1.exists

theorem gaussPoint_properties (hL : CubeTowers.AlgebraicLemmas vk) (hFC : CubeTowers.FamilyLemmas vk) (hExistsUniqueGaussPoint : GlobalPrincipalization.ExistsUniqueGaussPoint vk) (hGaussPointSeparation : GlobalPrincipalization.GaussPointSeparation vk) (A : LocalizedFrame vk)
    (w : A.Point) (hw : w ∈ A.F.normalizedTube) (η : A.Point) (hη : A.c.IsGaussPoint w η) :
    η ∈ A.F.normalizedTube ∧ IsGaussPoint A η ∧ η ∈ A.levelSet w ∧ ∀ w' ∈ A.levelSet w, A.c.IsGaussPoint w' η := by
  have hm : A.F.IsAdmissibleBlowup A.F.X := hL.standing_hypotheses.sm A.K A.j A.F
  have hop := isOpenSubspace_self A.F
  have t27 := (hExistsUniqueGaussPoint A.K A.j A.F A.F.X A.F.X A.c hm hop A.F.inv w hw.1).2 η hη
  have hηL : η ∈ A.F.normalizedTube := ⟨t27.1, t27.2.1.trans hw.2⟩
  have ginv := (hFC.gaussPointProperties.inv A.c hm hop A.F.inv w hw.1 η hη).2.1
  have t28 := (hGaussPointSeparation A.K A.j A.F A.F.X A.F.X A.c hm hop A.F.inv w ⟨hw, hw.1⟩ η hη).1
  refine ⟨hηL, ⟨t27.1, ginv⟩, ⟨hηL, fun J hJ => (t28 η ⟨hηL, t27.1⟩).1 ginv J hJ⟩, fun w' hw' => ?_⟩
  exact (t28 w' ⟨hw'.1, hw'.1.1⟩).2 hw'.2

theorem exists_eq_inl_of_mem_cube (i : ℕ) (x : ValuationSpaceFamilies.VariableIndex) (hx : x ∈ ValuationSpaceFamilies.cubeVariables i) : ∃ l, x = Sum.inl l := by
  induction i with
  | zero => simp [ValuationSpaceFamilies.cubeVariables] at hx
  | succ i ih =>
    simp only [ValuationSpaceFamilies.cubeVariables, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact ⟨i, rfl⟩
    · exact ih hx

theorem isCube_over_empty (Y : CubeSystem vk) (i : ℕ) : IsCube (Y.A ∅) (Y.A (ValuationSpaceFamilies.cubeVariables i)) (Y.i (Finset.empty_subset _))
    (fun b : ↥(ValuationSpaceFamilies.cubeVariables i) => Y.μ b.1 b.2) (fun _ => 1) :=
  isCube_of_injective_relabelling Y (Finset.empty_subset _) Subtype.val (fun b => b.2) (fun b => Finset.notMem_empty _)
    Subtype.val_injective (fun y hy _ => ⟨⟨y, hy⟩, rfl⟩) _ _ (fun _ => rfl)
    (fun b => by obtain ⟨l, hl⟩ := exists_eq_inl_of_mem_cube i b.1 b.2; rw [hl]; rfl)

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CubeExtraVariables

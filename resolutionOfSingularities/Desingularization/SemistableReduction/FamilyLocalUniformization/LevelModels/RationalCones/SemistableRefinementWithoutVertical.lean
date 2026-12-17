import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.NormalizedBlowupUnitIdeal
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.CommonLevel
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

private theorem coe_eq_span_one {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] (R : Subalgebra g.vE.integer K) :
    (R : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {(1 : K)} := by
  ext x
  constructor
  · intro hx
    have hx1 : x = (⟨x, hx⟩ : R) • (1 : K) := by
      rw [Subalgebra.smul_def]
      simp
    rw [hx1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · intro hx
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.span_subset_of_subset R _ (by simpa using R.one_mem) hx

theorem semistableRefineNoVertical : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SemistableRefineNoVertical.{u} := by
  intro p _ kk _ _ _ g _ h K _ _ V hF hV hG hnv L₁
  obtain ⟨L₂₀, L₂, hL12, hL2, hLev⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsCommonLevel p kk g h K V hF hV hG L₁
  have hK : ∀ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsTriangulationIdeal (V i) (L₂ i) (L₂ i) (n := 1) (r := fun _ => 0) (fun _ => ∅) (fun _ _ => 0) 1 0 (fun _ => 0)
      (fun _ _ => 0) (fun R => (R : Set (K i))) :=
    fun i R hR => ⟨fun _ => rfl, fun hv => absurd hv (hnv i R hR)⟩
  have hnbl : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (V i) (fun R => (R : Set (K i))) = V i :=
    fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.normalizedBlowup_unitIdeal_eq_self_of_hasLogCoordinates (V i) (hV i) (hG i)
  refine ⟨L₂₀, L₂, fun i R => (R : Set (K i)), hL12, hL2, fun i => ⟨?_, ?_, ?_⟩, fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isMonomialIdeal_of_isTriangulationIdeal (hK i),
    fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.eq_spanImage_of_isTriangulationIdeal (hK i), fun i => ⟨(hLev i).1, ?_, ?_⟩, ?_⟩
  · intro A _ _
    exact ⟨{1}, Set.finite_singleton _, by simpa using A.one_mem, ⟨1, rfl, one_ne_zero⟩,
      fun R _ => coe_eq_span_one R⟩
  · intro R _ z hz
    have hzR : z ∈ R := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.span_subset_of_subset R _ (by simpa using Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_uniformizer_mem g R) hz
    refine ⟨hzR, 1, ?_⟩
    rw [pow_one]
    exact Submodule.subset_span hzR
  · rw [hnbl i]
    exact hV i
  · intro A _ _ _
    refine ⟨{1}, Set.finite_singleton _, by simpa using ((L₂ i).comapSubalgebra A).one_mem, fun R _ => ?_⟩
    rw [Set.image_singleton, map_one]
    exact coe_eq_span_one R
  · rw [hnbl i]
    exact (hLev i).1
  · intro i R hR hv
    rw [hnbl i] at hR
    exact absurd hv (hnv i R hR)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

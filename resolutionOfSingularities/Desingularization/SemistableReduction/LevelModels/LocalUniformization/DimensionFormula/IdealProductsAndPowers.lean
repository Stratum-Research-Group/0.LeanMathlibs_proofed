import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.TrivialSeminorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupCompEq
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Submodule
open scoped Pointwise
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem exists_forall_ge_forall_mem_of_finite {ι : Type*} {s : Set ι} (hs : s.Finite) {P : ι → ℕ → Prop}
    (h : ∀ i ∈ s, ∃ n, ∀ m ≥ n, P i m) : ∃ n, ∀ m ≥ n, ∀ i ∈ s, P i m := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0, fun _ _ i hi => absurd hi (Set.notMem_empty i)⟩
  | @insert a s _ _ ih =>
    obtain ⟨n₁, h₁⟩ := h a (Set.mem_insert _ _)
    obtain ⟨n₂, h₂⟩ := ih fun i hi => h i (Set.mem_insert_of_mem _ hi)
    refine ⟨max n₁ n₂, fun m hm i hi => ?_⟩
    rcases hi with rfl | hi
    · exact h₁ m (le_of_max_le_left hm)
    · exact h₂ m (le_of_max_le_right hm) i hi

theorem idealMul_eq_span_mul (I J : IdealSheaf vk K) (R : Subalgebra vk.integer K) :
    idealMul I J R = ((Submodule.span R (I R) * Submodule.span R (J R) : Submodule R K) : Set K) := by
  rw [← span_idealMul le_rfl I J]
  unfold idealMul Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span
  rw [span_eq]

theorem idealPow_eq_span_pow (I : IdealSheaf vk K) (n : ℕ) (R : Subalgebra vk.integer K) :
    idealPow I n R = ((Submodule.span R (I R) ^ n : Submodule R K) : Set K) := rfl

theorem span_coe_eq_self (R : Subalgebra vk.integer K) (N : Submodule R K) : Submodule.span R (N : Set K) = N := span_eq N

theorem idealMul_congr_right (I : IdealSheaf vk K) {J₁ J₂ : IdealSheaf vk K} {R : Subalgebra vk.integer K} (h : J₁ R = J₂ R) :
    idealMul I J₁ R = idealMul I J₂ R := by unfold idealMul; rw [h]

theorem idealMul_idealMul_idealPow (I J : IdealSheaf vk K) (n : ℕ) (R : Subalgebra vk.integer K) :
    idealMul I (idealMul (idealPow I n) J) R = idealMul (idealPow I (n + 1)) J R := by
  rw [idealMul_eq_span_mul, idealMul_eq_span_mul, idealMul_eq_span_mul, idealPow_eq_span_pow, idealPow_eq_span_pow, span_coe_eq_self, span_coe_eq_self, span_coe_eq_self, pow_succ', mul_assoc]

theorem le_normalization (A : Subalgebra vk.integer K) : A ≤ GlobalPrincipalization.normalization A := fun x hx =>
  mem_normalization_iff.2 (isIntegral_algebraMap (R := A) (x := ⟨x, hx⟩))

theorem le_of_mem_spec (hB : SpecLocalizationProperties vk) {B R : Subalgebra vk.integer K} (h : R ∈ spec B) : B ≤ R :=
  ((hB.spec_iff).1 h).2.1

theorem isLocalSubalgebra_of_mem_spec (hB : SpecLocalizationProperties vk) {B R : Subalgebra vk.integer K} (h : R ∈ spec B) : IsLocalSubalgebra R :=
  ((hB.spec_iff).1 h).1

theorem isLocalSubalgebra_of_mem_of_isSeparatedVariety (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) {W : ModelSpace vk K} (hW : IsSeparatedVariety W) {R} (hR : R ∈ W) :
    IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := hV.pt hW hR
  exact isLocalSubalgebra_of_mem_spec hB hRA

theorem isOpenSubspace_self (hV : VarietyProperties vk) {W : ModelSpace vk K} (hW : IsSeparatedVariety W) : IsOpenSubspace W W :=
  ⟨subset_rfl, fun _ hR => hV.pt hW hR⟩

theorem dominates_refl (R : Subalgebra vk.integer K) : Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem mem_span_of_le {R S : Subalgebra vk.integer K} (h : R ≤ S) {A : Set K} {x : K} (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R A) :
    x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S A := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span at *
  rw [← span_span_of_le h A]
  exact subset_span hx

theorem span_singleton_pow (R : Subalgebra vk.integer K) (g : K) (n : ℕ) :
    (Submodule.span R {g} : Submodule R K) ^ n = Submodule.span R {g ^ n} := by
  rw [span_pow, Set.singleton_pow]

theorem normalizedBlowup_eq_self_of_isPrincipalAt (hV : VarietyProperties vk) (hN : NormalizedBlowupProperties vk) {V : ModelSpace vk K} {Q : IdealSheaf vk K} (hVv : IsSeparatedVariety V)
    (hQ : IsCoherentIdealSheaf V Q) (hP : ∀ R ∈ V, IsPrincipalAt Q R) : normalizedBlowup V Q = V := by
  obtain ⟨hv, hm, -, -⟩ := hN.var hVv hQ
  refine hV.eq_of_over hv hVv hm.1 fun R hR => ⟨R, ?_, dominates_refl R⟩
  exact (hN.of_princ hVv hQ hR).2 (hP R hR)

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupCompEq

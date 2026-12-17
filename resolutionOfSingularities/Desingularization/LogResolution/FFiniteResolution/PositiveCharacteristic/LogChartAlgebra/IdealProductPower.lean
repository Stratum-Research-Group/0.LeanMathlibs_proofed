import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealSheafAndIntegralClosureProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.NormalizedBlowupVariety
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupCompEqBlowupMul

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Submodule
open scoped Pointwise

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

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

theorem mulIdeal_eq_span_mul (I J : IdealSheaf k K) (R : Subalgebra k K) :
    mulIdeal I J R = ((span R (I R) * span R (J R) : Submodule R K) : Set K) := by
  rw [← span_mulIdeal le_rfl I J]
  unfold mulIdeal spanIn
  rw [span_eq]

theorem powIdeal_eq_span_pow (I : IdealSheaf k K) (n : ℕ) (R : Subalgebra k K) :
    powIdeal I n R = ((span R (I R) ^ n : Submodule R K) : Set K) := rfl

theorem span_coe_eq (R : Subalgebra k K) (N : Submodule R K) : span R (N : Set K) = N :=
  span_eq N

theorem mulIdeal_congr_right (I : IdealSheaf k K) {J₁ J₂ : IdealSheaf k K} {R : Subalgebra k K} (h : J₁ R = J₂ R) :
    mulIdeal I J₁ R = mulIdeal I J₂ R := by
  unfold mulIdeal
  rw [h]

theorem mulIdeal_mulIdeal_powIdeal (I J : IdealSheaf k K) (n : ℕ) (R : Subalgebra k K) :
    mulIdeal I (mulIdeal (powIdeal I n) J) R = mulIdeal (powIdeal I (n + 1)) J R := by
  rw [mulIdeal_eq_span_mul, mulIdeal_eq_span_mul, mulIdeal_eq_span_mul, powIdeal_eq_span_pow, powIdeal_eq_span_pow, span_coe_eq, span_coe_eq, span_coe_eq, pow_succ',
    mul_assoc]

theorem le_normalization (A : Subalgebra k K) : A ≤ GlobalPresentations.normalization A := fun x hx =>
  mem_normalization.2 (isIntegral_algebraMap (R := A) (x := ⟨x, hx⟩))

theorem le_of_mem_spec (hB : SubalgebraSpecProperties k) {B R : Subalgebra k K} (h : R ∈ spec B) : B ≤ R :=
  ((hB.spec_iff).1 h).2.1

theorem isLocalSubalgebra_of_mem_spec (hB : SubalgebraSpecProperties k) {B R : Subalgebra k K} (h : R ∈ spec B) : IsLocalSubalgebra R :=
  ((hB.spec_iff).1 h).1

theorem isLocalSubalgebra_of_mem_of_isNormalSeparatedVariety (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {R}
    (hR : R ∈ W) : IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := hV.pt hW hR
  exact isLocalSubalgebra_of_mem_spec hB hRA

theorem isOpenIn_self (hV : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) : IsOpenIn W W :=
  ⟨subset_rfl, fun _ hR => hV.pt hW hR⟩

theorem dominates_refl (R : Subalgebra k K) : Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem mem_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) {A : Set K} {x : K} (hx : x ∈ spanIn R A) :
    x ∈ spanIn S A := by
  unfold spanIn at *
  rw [← span_span_of_le h A]
  exact subset_span hx

theorem span_singleton_pow (R : Subalgebra k K) (g : K) (n : ℕ) :
    (span R {g} : Submodule R K) ^ n = span R {g ^ n} := by
  rw [span_pow, Set.singleton_pow]

theorem normalizedBlowup_eq_self_of_isPrincipalAt (hV : VarietyProperties k) (hN : NormalizedBlowupProperties k) {V : BirationalSpace k K} {Q : IdealSheaf k K} (hVv : IsNormalSeparatedVariety V)
    (hQ : IsCoherentIdeal V Q) (hP : ∀ R ∈ V, IsPrincipalAt Q R) : normalizedBlowup V Q = V := by
  obtain ⟨hv, hm, -, -⟩ := hN.var hVv hQ
  refine hV.eq_of_over hv hVv hm.1 fun R hR => ⟨R, ?_, dominates_refl R⟩
  exact (hN.of_princ hVv hQ hR).2 (hP R hR)

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupCompEqBlowupMul

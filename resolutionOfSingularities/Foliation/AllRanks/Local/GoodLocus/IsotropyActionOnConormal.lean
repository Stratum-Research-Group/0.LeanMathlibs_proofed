import Mathlib
import Foliation.AllRanks.Local.GoodLocus.CotangentActionStatements

universe u v w

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing Statement.RationalCharts

section Basic

variable {k : Type*} [Field k] {O : Type*} [CommRing O] [Algebra k O] [IsLocalRing O]

theorem maximalIdeal_sq_le : maximalIdeal O ^ 2 ≤ maximalIdeal O := Ideal.pow_le_self two_ne_zero

theorem derivation_mem_maximalIdeal_of_mem_sq (X : Derivation k O O) {f : O} (hf : f ∈ maximalIdeal O ^ 2) :
    X f ∈ maximalIdeal O := by
  rw [pow_two] at hf
  refine Submodule.mul_induction_on hf ?_ ?_
  · intro a ha b hb
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_right _ _ hb)
  · intro x y hx hy; rw [map_add]; exact add_mem hx hy

theorem derivation_mem_sq_of_mem_sq_of_maps_to_maximalIdeal (X : Derivation k O O) (hX : ∀ g, X g ∈ maximalIdeal O) {f : O}
    (hf : f ∈ maximalIdeal O ^ 2) : X f ∈ maximalIdeal O ^ 2 := by
  rw [pow_two] at hf ⊢
  refine Submodule.mul_induction_on hf ?_ ?_
  · intro a ha b hb
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_mul ha (hX b)) (Ideal.mul_mem_mul hb (hX a))
  · intro x y hx hy; rw [map_add]; exact add_mem hx hy

theorem derivation_mul_sub_mul (X : Derivation k O O) (c f : O) : X (c * f) - c * X f = f * X c := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

theorem derivation_mul_sub_mul_mem_sq (X : Derivation k O O) (hX : ∀ g, X g ∈ maximalIdeal O) (c : O) {f : O}
    (hf : f ∈ maximalIdeal O) : X (c * f) - c * X f ∈ maximalIdeal O ^ 2 := by
  rw [derivation_mul_sub_mul, pow_two]; exact Ideal.mul_mem_mul hf (hX c)

theorem isInvariantCotangentElt_of_mem_sq (TT : Submodule O (Derivation k O O)) {f : O} (hf : f ∈ maximalIdeal O ^ 2) :
    IsInvariantCotangentElt TT f :=
  ⟨maximalIdeal_sq_le hf, fun X _ => derivation_mem_maximalIdeal_of_mem_sq X hf⟩

theorem maximalIdeal_smul_apply_mem_sq_of_isInvariantCotangentElt (TT : Submodule O (Derivation k O O)) {Z : Derivation k O O}
    (hZ : Z ∈ maximalIdeal O • TT) {f : O} (hf : IsInvariantCotangentElt TT f) : Z f ∈ maximalIdeal O ^ 2 := by
  refine Submodule.smul_induction_on hZ ?_ ?_
  · intro c hc X hX
    rw [Derivation.smul_apply, smul_eq_mul, pow_two]
    exact Ideal.mul_mem_mul hc (hf.2 X hX)
  · intro x y hx hy
    rw [Derivation.add_apply]; exact add_mem hx hy

theorem maximalIdeal_smul_derivations_le (TT : Submodule O (Derivation k O O)) : maximalIdeal O • TT ≤ TT :=
  Submodule.smul_le_right

theorem maximalIdeal_smul_derivations_apply_mem (TT : Submodule O (Derivation k O O)) {Z : Derivation k O O}
    (hZ : Z ∈ maximalIdeal O • TT) (g : O) : Z g ∈ maximalIdeal O := by
  refine Submodule.smul_induction_on hZ ?_ ?_
  · intro c hc X _
    rw [Derivation.smul_apply, smul_eq_mul]; exact Ideal.mul_mem_right _ _ hc
  · intro x y hx hy
    rw [Derivation.add_apply]; exact add_mem hx hy

theorem isSingularDerivationIn_of_mem_maximalIdeal_smul (TT : Submodule O (Derivation k O O)) {Z : Derivation k O O}
    (hZ : Z ∈ maximalIdeal O • TT) : IsSingularDerivationIn TT Z :=
  ⟨maximalIdeal_smul_derivations_le TT hZ, maximalIdeal_smul_derivations_apply_mem TT hZ⟩

theorem isInvariantCotangentElt_apply_of_isSingularDerivationIn (TT : Submodule O (Derivation k O O)) (hinv : IsInvolutive TT) {X : Derivation k O O}
    (hX : IsSingularDerivationIn TT X) {f : O} (hf : IsInvariantCotangentElt TT f) : IsInvariantCotangentElt TT (X f) := by
  refine ⟨hX.2 f, fun Y hY => ?_⟩
  have h1 : Y (X f) = ⁅Y, X⁆ f + X (Y f) := by rw [Derivation.commutator_apply]; ring
  rw [h1]
  exact add_mem (hf.2 _ (hinv Y hY X hX.1)) (hX.2 _)

theorem derivation_lie_smul_right (X Y : Derivation k O O) (c : O) : ⁅X, c • Y⁆ = c • ⁅X, Y⁆ + X c • Y := by
  ext a
  simp only [Derivation.commutator_apply, Derivation.smul_apply, Derivation.add_apply, smul_eq_mul,
    Derivation.leibniz]
  ring

theorem derivation_lie_smul_left (X Y : Derivation k O O) (c : O) : ⁅c • X, Y⁆ = c • ⁅X, Y⁆ - Y c • X := by
  ext a
  simp only [Derivation.commutator_apply, Derivation.smul_apply, Derivation.sub_apply, smul_eq_mul,
    Derivation.leibniz]
  ring

theorem lie_mem_maximalIdeal_smul_of_isSingularDerivationIn (TT : Submodule O (Derivation k O O)) (hinv : IsInvolutive TT) {X : Derivation k O O}
    (hX : IsSingularDerivationIn TT X) {Z : Derivation k O O} (hZ : Z ∈ maximalIdeal O • TT) :
    ⁅X, Z⁆ ∈ maximalIdeal O • TT := by
  refine Submodule.smul_induction_on hZ ?_ ?_
  · intro c hc Y hY
    rw [derivation_lie_smul_right]
    exact add_mem (Submodule.smul_mem_smul hc (hinv X hX.1 Y hY)) (Submodule.smul_mem_smul (hX.2 c) hY)
  · intro x y hx hy
    rw [lie_add]; exact add_mem hx hy

end Basic

theorem isInvariantCotangentElt_of_sq_and_boundary : InvariantCotangentContainsSqAndBoundary.{u,v,w} := by
  intro k _ O _ _ _ TT
  refine ⟨fun f hf => isInvariantCotangentElt_of_mem_sq TT hf, ?_⟩
  intro ι x hTT i hxi
  refine ⟨hxi, fun X hX => ?_⟩
  have h := hTT hX i
  exact (Ideal.span_singleton_le_iff_mem _).mpr hxi h

theorem isSingularDerivationIn_preserves_isInvariantCotangentElt : SingularDerivationActsOnInvariantCotangent.{u,v} := by
  intro k _ O _ _ _ TT hinv X hX hXm
  exact ⟨fun f hf => isInvariantCotangentElt_apply_of_isSingularDerivationIn TT hinv ⟨hX, hXm⟩ hf, fun f hf => derivation_mem_sq_of_mem_sq_of_maps_to_maximalIdeal X hXm hf,
    fun c f hf => derivation_mul_sub_mul_mem_sq X hXm c hf⟩

theorem maximalIdeal_smul_acts_trivially_on_isInvariantCotangentElt : MaximalIdealSmulActsTriviallyOnCotangent.{u,v} := by
  intro k _ O _ _ _ TT Z hZ f hf
  exact maximalIdeal_smul_apply_mem_sq_of_isInvariantCotangentElt TT hZ hf

theorem isSingularDerivationIn_lie_closed_and_action_hom : SingularActionIsLieHom.{u,v} := by
  intro k _ O _ _ _ TT hinv
  refine ⟨?_, fun X hX Z hZ => lie_mem_maximalIdeal_smul_of_isSingularDerivationIn TT hinv hX hZ, ?_, fun X Y f => Derivation.commutator_apply ..⟩
  · intro X Y hX hY
    refine ⟨hinv X hX.1 Y hY.1, fun f => ?_⟩
    rw [Derivation.commutator_apply]
    exact sub_mem (hX.2 _) (hY.2 _)
  · intro c X Y hX hY
    rw [derivation_lie_smul_left, sub_sub_cancel_left]
    exact neg_mem (Submodule.smul_mem_smul (hY.2 c) hX.1)

end Foliation.AllRanks.Local.GoodLocus

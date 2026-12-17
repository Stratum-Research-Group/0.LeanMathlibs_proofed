import Desingularization.SemistableReduction.ImmediateRadicialExtensions.RestrictionNorms
open scoped TensorProduct
open Polynomial

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.OpenFiniteFibers

open Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower Finset

section
variable {L Ω : Type u} [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
  [NormedField Ω]

theorem norm_eval₂_eq_of_irreducible_of_roots (i : L →+* Ω) (hi : ∀ c, ‖i c‖ = ‖c‖) {P : L[X]} (hP : Irreducible P) {a b : Ω}
    (ha : P.eval₂ i a = 0) (hb : P.eval₂ i b = 0) (Q : L[X]) :
    ‖Q.eval₂ i a‖ = ‖Q.eval₂ i b‖ := by
  haveI : Fact (Irreducible P) := ⟨hP⟩
  haveI : FiniteDimensional L (AdjoinRoot P) := (AdjoinRoot.powerBasis hP.ne_zero).finite
  haveI : Algebra.IsAlgebraic L (AdjoinRoot P) := Algebra.IsAlgebraic.of_finite L _
  have key : ∀ z : Ω, ∀ hz : P.eval₂ i z = 0,
      ‖Q.eval₂ i z‖ = spectralNorm L (AdjoinRoot P) (AdjoinRoot.mk P Q) := by
    intro z hz
    have h1 := spectralNorm_unique_field_norm_ext (K := L) (L := AdjoinRoot P)
      (f := (NormedField.toAbsoluteValue Ω).comp (AdjoinRoot.lift i z hz).injective)
      (fun c => by
        show ‖AdjoinRoot.lift i z hz (algebraMap L (AdjoinRoot P) c)‖ = ‖c‖
        rw [AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of, hi])
      (AdjoinRoot.mk P Q)
    rw [← h1]
    show ‖Q.eval₂ i z‖ = ‖AdjoinRoot.lift i z hz (AdjoinRoot.mk P Q)‖
    rw [AdjoinRoot.lift_mk]
  rw [key a ha, key b hb]

end

theorem exists_eq_div_of_mem_closure_range {R Ω : Type u} [CommRing R] [Field Ω] (ψ : R →+* Ω) {q : Ω}
    (hq : q ∈ Subfield.closure (Set.range ψ)) : ∃ a b, ψ b ≠ 0 ∧ q = ψ a / ψ b := by
  rw [Subfield.mem_closure_iff] at hq
  obtain ⟨y, hy, z, hz, rfl⟩ := hq
  have hr : Subring.closure (Set.range ψ) = ψ.range := by
    rw [← RingHom.coe_range, Subring.closure_eq]
  rw [hr] at hy hz
  obtain ⟨a, rfl⟩ := hy
  obtain ⟨b, rfl⟩ := hz
  by_cases hb : ψ b = 0
  · exact ⟨0, 1, by simp, by simp [hb]⟩
  · exact ⟨a, b, hb, rfl⟩

end Desingularization.SemistableReduction.AlgClosedValuedFields.OpenFiniteFibers

import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.ValuationRingResidueAlgHom
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TranscendenceDegree
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

theorem trdeg_fractionRing_of_forall_eq_div {k L : Type u} [Field k] [Field L] [Algebra k L] (B : Subalgebra k L)
    (hfr : ∀ z : L, ∃ a ∈ B, ∃ b ∈ B, z = a / b) :
    Algebra.trdeg k (FractionRing B) = Algebra.trdeg k L := by
  have : IsFractionRing B L := IsFractionRing.of_field B L (fun z => by
    obtain ⟨a, ha, b, hb, rfl⟩ := hfr z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩)
  let e : FractionRing B ≃ₐ[B] L := IsLocalization.algEquiv (nonZeroDivisors B) _ _
  exact (e.restrictScalars k).trdeg_eq

theorem trdeg_fractionRing_quotient_ker {k K' B : Type u} [Field k] [Field K'] [Algebra k K'] [CommRing B] [Algebra k B]
    (ψ : B →ₐ[k] K') [(RingHom.ker ψ).IsPrime] (hfr : ∀ z : K', ∃ a b : B, z = ψ a / ψ b) :
    Algebra.trdeg k (FractionRing (B ⧸ RingHom.ker ψ)) = Algebra.trdeg k K' := by
  let _ : Algebra (B ⧸ RingHom.ker ψ) K' := (Ideal.kerLiftAlg ψ).toRingHom.toAlgebra
  have : FaithfulSMul (B ⧸ RingHom.ker ψ) K' :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (Ideal.kerLiftAlg_injective ψ)
  have : IsFractionRing (B ⧸ RingHom.ker ψ) K' := IsFractionRing.of_field _ K' (fun z => by
    obtain ⟨a, b, rfl⟩ := hfr z
    exact ⟨Ideal.Quotient.mk _ a, Ideal.Quotient.mk _ b, rfl⟩)
  have : IsScalarTower k (B ⧸ RingHom.ker ψ) K' :=
    IsScalarTower.of_algebraMap_eq (fun c => ((Ideal.kerLiftAlg ψ).commutes c).symm)
  let e : FractionRing (B ⧸ RingHom.ker ψ) ≃ₐ[B ⧸ RingHom.ker ψ] K' :=
    IsLocalization.algEquiv (nonZeroDivisors (B ⧸ RingHom.ker ψ)) _ _
  exact (e.restrictScalars k).trdeg_eq

attribute [local instance] FractionRing.liftAlgebra

variable {Λ : Type u} [CommRing Λ] [IsDomain Λ] {L : Type u} [Field L] [Algebra Λ L] [FaithfulSMul Λ L]

theorem fg_adjoin_fractionRing {A : Subalgebra Λ L} (hA : A.FG) : (Algebra.adjoin (FractionRing Λ) (A : Set L)).FG := by
  obtain ⟨s, hs⟩ := hA
  refine ⟨s, le_antisymm (Algebra.adjoin_mono ?_) (Algebra.adjoin_le ?_)⟩
  · rw [← hs]; exact Algebra.subset_adjoin
  · intro x hx
    have h1 : ∀ x ∈ Algebra.adjoin Λ (s : Set L), x ∈ Algebra.adjoin (FractionRing Λ) (s : Set L) := by
      intro x hx
      induction hx using Algebra.adjoin_induction with
      | mem y hy => exact Algebra.subset_adjoin hy
      | algebraMap r =>
        rw [IsScalarTower.algebraMap_apply Λ (FractionRing Λ) L]; exact Subalgebra.algebraMap_mem _ _
      | add _ _ _ _ h1 h2 => exact add_mem h1 h2
      | mul _ _ _ _ h1 h2 => exact mul_mem h1 h2
    have hx' : x ∈ A := hx
    rw [← hs] at hx'
    exact h1 x hx'

theorem mem_of_mem_adjoin_fractionRing {K' : Type u} [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K'] {η : Subalgebra Λ L}
    {ρ : η →ₐ[Λ] K'} (hker : ∀ x : η, ρ x = 0 ↔ ¬ IsUnitIn η (x : L)) {A : Subalgebra Λ L}
    (hAη : ∀ x ∈ A, x ∈ η) : ∀ x ∈ Algebra.adjoin (FractionRing Λ) (A : Set L), x ∈ η :=
  fun x hx => (Algebra.adjoin_le (S := valuationRingOverFractionField hker) (fun y hy => hAη y hy) hx : x ∈ valuationRingOverFractionField hker)

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TranscendenceDegree

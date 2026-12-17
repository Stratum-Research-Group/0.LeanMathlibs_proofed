import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.FrobeniusConditions.Defs
open Algebra MvPolynomial
open scoped TensorProduct
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.AlgClosedReduction

theorem sub_mem_ker_sq {R S : Type u} {ι : Type u} [CommRing R] [CommRing S] [Algebra R S] (P : Generators R S ι) (θ : P.Hom P)
    (x : P.Ring) (hx : ∀ i, aeval P.val (pderiv i x) = 0) : θ.toAlgHom x - x ∈ P.ker ^ 2 := by
  have h0 : ((1 : S) ⊗ₜ[P.toExtension.Ring] KaehlerDifferential.D R P.toExtension.Ring x : P.toExtension.CotangentSpace) = 0 := by
    apply P.cotangentSpaceBasis.repr.injective
    ext i
    refine (P.cotangentSpaceBasis_repr_one_tmul x i).trans ?_
    rw [hx i]
    simp
  have h1 := Extension.Hom.sub_one_tmul θ.toExtensionHom (Extension.Hom.id P.toExtension) x
  rw [h0, map_zero] at h1
  exact (Extension.Cotangent.mk_eq_zero_iff _).1 h1.symm

theorem exists_pow_expand {p : ℕ} (hp : p.Prime) {O σ : Type*} [CommRing O] (hO : ∀ a : O, ∃ b c : O, a = b ^ p + p * c)
    (g : MvPolynomial σ O) : ∃ G : MvPolynomial σ O, (p : MvPolynomial σ O) ∣ expand p g - G ^ p := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨b, c, rfl⟩ := hO a
    exact ⟨C b, C c, by simp⟩
  | add f g hf hg =>
    obtain ⟨F, a, hF⟩ := hf
    obtain ⟨G, b, hG⟩ := hg
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp F G
    refine ⟨F + G, a + b - F * G * r, ?_⟩
    rw [map_add, hr]
    linear_combination hF + hG
  | mul_X f i hf =>
    obtain ⟨F, a, hF⟩ := hf
    refine ⟨F * X i, a * X i ^ p, ?_⟩
    rw [map_mul, expand_X, mul_pow]
    linear_combination X i ^ p * hF

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.AlgClosedReduction

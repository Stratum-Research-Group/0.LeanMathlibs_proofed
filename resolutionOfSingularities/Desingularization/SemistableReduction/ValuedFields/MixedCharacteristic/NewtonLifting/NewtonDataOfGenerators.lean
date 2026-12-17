import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.NewtonLifting.NewtonIteration
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.NewtonLifting

open MvPolynomial Algebra

variable {B : Type*} {V' : Type*} {ι : Type*} [CommRing B] [CommRing V'] [Algebra B V']

theorem newtonData_of_generators (P : Generators B V' ι) (ϖ : B)
    (hH : Subsingleton P.toExtension.H1Cotangent) (hΩ : ∀ x : Ω[V'⁄B], ϖ • x = 0) :
    ∃ hh : ι → MvPolynomial ι B,
      NewtonIterationData (RingHom.ker (aeval P.val : MvPolynomial ι B →ₐ[B] V')) ϖ hh := by
  classical
  rw [← P.ker_eq_ker_aeval_val]
  have hinj := (Extension.subsingleton_h1Cotangent _).1 hH
  have hmem : ∀ k : MvPolynomial ι B, k ∈ P.ker ↔ aeval P.val k = 0 := fun k => by
    rw [P.ker_eq_ker_aeval_val]; exact RingHom.mem_ker
  have hb : ∀ i, ∃ h : P.toExtension.ker, P.toExtension.cotangentComplex (.mk h) =
      algebraMap B V' ϖ • P.cotangentSpaceBasis i := fun i => by
    have h0 : P.toExtension.toKaehler (algebraMap B V' ϖ • P.cotangentSpaceBasis i) = 0 := by
      rw [map_smul, algebraMap_smul, hΩ]
    obtain ⟨y, hy⟩ := (P.toExtension.exact_cotangentComplex_toKaehler _).1 h0
    obtain ⟨h, rfl⟩ := Extension.Cotangent.mk_surjective y
    exact ⟨h, hy⟩
  choose hh hhs using hb
  have hrepr : ∀ i j, aeval P.val (pderiv j (hh i).1) =
      algebraMap B V' ϖ * (Finsupp.single i (1 : V')) j := fun i j => by
    have := congrArg (fun z => P.cotangentSpaceBasis.repr z j) (hhs i)
    rw [Extension.cotangentComplex_mk, Generators.cotangentSpaceBasis_repr_one_tmul, map_smul,
      Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul] at this
    exact this
  refine ⟨fun i => (hh i).1, ⟨fun k hk hd => ?_, fun i => (hh i).2, fun i => ?_, fun i j hij => ?_⟩⟩
  · have h0 : P.toExtension.cotangentComplex (.mk ⟨k, hk⟩) = 0 := by
      rw [Extension.cotangentComplex_mk]
      apply P.cotangentSpaceBasis.repr.injective
      ext i
      rw [Generators.cotangentSpaceBasis_repr_one_tmul, map_zero, Finsupp.zero_apply]
      exact (hmem _).1 (hd i)
    have h1 := hinj (h0.trans (map_zero _).symm)
    exact (Extension.Cotangent.mk_eq_zero_iff _).1 h1
  · rw [hmem, map_sub, hrepr, Finsupp.single_eq_same, mul_one, aeval_C, sub_self]
  · rw [hmem, hrepr, Finsupp.single_eq_of_ne (Ne.symm hij), mul_zero]

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.NewtonLifting

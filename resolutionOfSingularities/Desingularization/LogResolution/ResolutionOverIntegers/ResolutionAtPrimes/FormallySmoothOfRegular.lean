import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.CotangentSpaceBound
open IsLocalRing TensorProduct

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FormalSmoothnessOfRegular

lemma mem_ker_sq_of_one_tmul_D_eq_zero (k P κ : Type*) [CommRing k] [CommRing P] [CommRing κ] [Algebra k P]
    [Algebra P κ] [Algebra k κ] [IsScalarTower k P κ] [Algebra.FormallySmooth k P]
    [Algebra.FormallySmooth k κ] (hs : Function.Surjective (algebraMap P κ)) (x : P)
    (hx : x ∈ RingHom.ker (algebraMap P κ))
    (hD : (1 : κ) ⊗ₜ[P] KaehlerDifferential.D k P x = 0) :
    x ∈ RingHom.ker (algebraMap P κ) ^ 2 := by
  let E : Algebra.Extension k κ :=
    { Ring := P, σ := Function.surjInv hs, algebraMap_σ := Function.surjInv_eq hs }
  have : Algebra.FormallySmooth k E.Ring := inferInstanceAs (Algebra.FormallySmooth k P)
  have hs0 : Subsingleton (Algebra.H1Cotangent k κ) :=
    Algebra.FormallySmooth.subsingleton_h1Cotangent
  have hsub : Subsingleton E.H1Cotangent :=
    (Algebra.Extension.equivH1CotangentOfFormallySmooth E).toEquiv.subsingleton
  have hsub2 : Subsingleton ↥(LinearMap.ker E.cotangentComplex) := hsub
  have hbot : LinearMap.ker E.cotangentComplex = ⊥ := Submodule.eq_bot_of_subsingleton
  have hx2 : x ∈ E.ker := hx
  have h0 : E.cotangentComplex (Algebra.Extension.Cotangent.mk ⟨x, hx2⟩) = 0 := by
    rw [Algebra.Extension.cotangentComplex_mk]
    exact hD
  have h1 : Algebra.Extension.Cotangent.mk (⟨x, hx2⟩ : E.ker) = 0 :=
    LinearMap.ker_eq_bot.mp hbot (by rw [h0, map_zero])
  rw [Algebra.Extension.Cotangent.mk_eq_zero_iff] at h1
  exact h1

lemma exists_one_tmul_eq_of_surjective {P κ : Type*} [CommRing P] [CommRing κ] [Algebra P κ]
    (hs : Function.Surjective (algebraMap P κ)) (M : Type*) [AddCommGroup M] [Module P M]
    (z : κ ⊗[P] M) : ∃ x : M, (1 : κ) ⊗ₜ[P] x = z := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul a x =>
      obtain ⟨a₀, rfl⟩ := hs a
      refine ⟨a₀ • x, ?_⟩
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  | add x y hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨w, hw⟩ := hy
      exact ⟨u + w, by rw [TensorProduct.tmul_add, hu, hw]⟩

lemma one_tmul_eq_zero_of_mem_mul {P κ : Type*} [CommRing P] [CommRing κ] [Algebra P κ]
    (m J : Ideal P) (hm : ∀ a ∈ m, algebraMap P κ a = 0) (x : J) (hx : (x : P) ∈ m * J) :
    (1 : κ) ⊗ₜ[P] x = 0 := by
  have key : ∀ t : P, t ∈ m * J → t ∈ J ∧ ∀ ht : t ∈ J, (1 : κ) ⊗ₜ[P] (⟨t, ht⟩ : J) = 0 := by
    intro t ht
    refine Submodule.mul_induction_on ht ?_ ?_
    · intro a ha b hb
      refine ⟨Ideal.mul_mem_left _ _ hb, fun hab => ?_⟩
      have h2 : (⟨a * b, hab⟩ : J) = a • (⟨b, hb⟩ : J) := by ext; simp [smul_eq_mul]
      rw [h2, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, hm a ha,
        TensorProduct.zero_tmul]
    · rintro u w ⟨hu, hu2⟩ ⟨hw, hw2⟩
      refine ⟨Ideal.add_mem _ hu hw, fun huw => ?_⟩
      have h4 : (⟨u + w, huw⟩ : J) = (⟨u, hu⟩ : J) + ⟨w, hw⟩ := rfl
      rw [h4, TensorProduct.tmul_add, hu2, hw2, add_zero]
  exact (key x hx).2 x.2

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FormalSmoothnessOfRegular

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FormalSmoothnessOfRegular

open IsLocalRing TensorProduct

lemma injective_cotangentComplexBaseChange_of_surjective (k P S : Type*) [CommRing k] [CommRing P] [CommRing S] [Algebra k P]
    [Algebra P S] [Algebra k S] [IsScalarTower k P S] [IsRegularLocalRing P]
    [IsRegularLocalRing S] [Algebra.FormallySmooth k P]
    [Algebra.FormallySmooth k (ResidueField S)]
    (hsurj : Function.Surjective (algebraMap P S)) :
    Function.Injective (KaehlerDifferential.cotangentComplexBaseChange k S P (ResidueField S)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  have hκs : Function.Surjective (algebraMap P (ResidueField S)) := by
    rw [IsScalarTower.algebraMap_eq P S (ResidueField S)]
    exact residue_surjective.comp hsurj
  obtain ⟨x, rfl⟩ := exists_one_tmul_eq_of_surjective hκs (RingHom.ker (algebraMap P S)) z
  rw [KaehlerDifferential.cotangentComplexBaseChange_tmul, one_smul,
    KaehlerDifferential.kerToTensor_apply] at hz
  have hxm : (x : P) ∈ RingHom.ker (algebraMap P (ResidueField S)) := by
    rw [RingHom.mem_ker, IsScalarTower.algebraMap_apply P S (ResidueField S),
      RingHom.mem_ker.mp x.2, map_zero]
  have h2 := mem_ker_sq_of_one_tmul_D_eq_zero k P (ResidueField S) hκs x hxm hz
  have hker : RingHom.ker (algebraMap P (ResidueField S)) = maximalIdeal P := by
    have : (RingHom.ker (algebraMap P (ResidueField S))).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective _ hκs
    exact IsLocalRing.eq_maximalIdeal this
  rw [hker] at h2
  have h3 : (x : P) ∈ maximalIdeal P * RingHom.ker (algebraMap P S) :=
    ker_inf_maximalIdeal_sq_le_maximalIdeal_mul_ker (algebraMap P S) hsurj ⟨x.2, h2⟩
  refine one_tmul_eq_zero_of_mem_mul (maximalIdeal P) _ (fun a ha => ?_) x h3
  rw [← RingHom.mem_ker, hker]
  exact ha

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FormalSmoothnessOfRegular

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FormalSmoothnessOfRegular

open IsLocalRing TensorProduct

theorem formallySmooth_of_isRegularLocalRing (k A : Type*) [Field k] [CharZero k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (q : Ideal A) [q.IsPrime]
    (hreg : IsRegularLocalRing (Localization.AtPrime q)) :
    Algebra.FormallySmooth k (Localization.AtPrime q) := by
  obtain ⟨n, f₀, hf₀⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType k A)
  let S := Localization.AtPrime q
  let Q : Ideal (MvPolynomial (Fin n) k) := q.comap f₀
  let P := Localization.AtPrime Q
  let fP : P →ₐ[k] S := IsLocalization.liftAlgHom (M := Q.primeCompl)
      (f := (IsScalarTower.toAlgHom k A S).comp f₀) fun x ↦ by
    simpa using IsLocalization.map_units (M := q.primeCompl) S ⟨f₀ x.1, x.2⟩
  have hf₁ : Function.Surjective fP := by
    intro x
    obtain ⟨x, ⟨s, hs⟩, rfl⟩ := IsLocalization.exists_mk'_eq q.primeCompl x
    obtain ⟨x, rfl⟩ := hf₀ x
    obtain ⟨s, rfl⟩ := hf₀ s
    refine ⟨IsLocalization.mk' (M := Q.primeCompl) P x ⟨s, hs⟩, ?_⟩
    simp [fP, IsLocalization.lift_mk', Units.mul_inv_eq_iff_eq_mul, IsUnit.liftRight]
  algebraize [fP.toRingHom]
  have : IsScalarTower k P S := .of_algebraMap_eq' fP.comp_algebraMap.symm
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) k) P := .of_isLocalization Q.primeCompl
  have : Algebra.FormallySmooth k P := .comp _ (MvPolynomial (Fin n) k) _
  have : Module.Free P Ω[P⁄k] := .of_equiv
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (MvPolynomial (Fin n) k) P)
  have : IsNoetherianRing P := IsLocalization.isNoetherianRing Q.primeCompl P inferInstance
  have hker : (RingHom.ker (algebraMap P S)).FG := Ideal.fg_of_isNoetherianRing _
  have : IsRegularLocalRing P :=
    (isRegularRing_iff (R := MvPolynomial (Fin n) k)).mp inferInstance Q
  have : Algebra.EssFiniteType k (ResidueField S) :=
    inferInstanceAs (Algebra.EssFiniteType k (S ⧸ maximalIdeal S))
  have : Algebra.FormallySmooth k (ResidueField S) := inferInstance
  rw [Algebra.FormallySmooth.iff_injective_cotangentComplexBaseChange_residueField P hf₁ hker]
  exact injective_cotangentComplexBaseChange_of_surjective k P S hf₁

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FormalSmoothnessOfRegular

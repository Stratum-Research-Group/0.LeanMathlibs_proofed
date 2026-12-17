import Mathlib
open scoped TensorProduct
open Polynomial
namespace Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordIsNormal

section
variable {P B : Type*} [CommRing P] [IsDomain P] [CommRing B] [Algebra P B]

theorem exists_eq_one_tmul_of_isIntegralElem [IsIntegrallyClosed P] [Algebra.Smooth P B] (w : FractionRing P ⊗[P] B)
    (hw : (Algebra.TensorProduct.includeRight : B →ₐ[P] FractionRing P ⊗[P] B).toRingHom.IsIntegralElem w) :
    ∃ b : B, w = 1 ⊗ₜ b := by
  let e := Algebra.TensorProduct.comm P (FractionRing P) B
  have hw' : IsIntegral B (e w) := by
    obtain ⟨p, hp, hpw⟩ := hw
    refine ⟨p, hp, ?_⟩
    have h1 := congrArg e hpw
    rw [map_zero] at h1
    have h2 : (e.toRingHom.comp (Algebra.TensorProduct.includeRight : B →ₐ[P] FractionRing P ⊗[P] B).toRingHom)
        = algebraMap B (B ⊗[P] FractionRing P) := by
      ext b; simp [e, Algebra.TensorProduct.algebraMap_apply]
    rw [← h2]
    have := Polynomial.hom_eval₂ p (Algebra.TensorProduct.includeRight : B →ₐ[P] FractionRing P ⊗[P] B).toRingHom
      e.toRingHom w
    simpa using this.symm.trans h1
  obtain ⟨z, hz⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := P) (S := B)
    (B := FractionRing P)).2 ⟨e w, hw'⟩
  have key : ∀ z : B ⊗[P] integralClosure P (FractionRing P), ∃ b : B,
      ((TensorProduct.toIntegralClosure P B (FractionRing P) z : integralClosure B (B ⊗[P] FractionRing P)) :
        B ⊗[P] FractionRing P) = b ⊗ₜ 1 := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul b c =>
      obtain ⟨p, hp⟩ := IsIntegrallyClosed.isIntegral_iff.mp c.2
      refine ⟨p • b, ?_⟩
      simp only [TensorProduct.toIntegralClosure, AlgHom.coe_codRestrict, Algebra.TensorProduct.map_tmul,
        AlgHom.coe_id, id_eq, Subalgebra.coe_val]
      rw [← hp, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    | add x y hx hy =>
      obtain ⟨b₁, h₁⟩ := hx
      obtain ⟨b₂, h₂⟩ := hy
      exact ⟨b₁ + b₂, by rw [map_add, Subalgebra.coe_add, h₁, h₂, TensorProduct.add_tmul]⟩
  obtain ⟨b, hb⟩ := key z
  refine ⟨b, ?_⟩
  have : e w = b ⊗ₜ 1 := by rw [← hb, hz]
  have h3 := congrArg e.symm this
  rw [AlgEquiv.symm_apply_apply] at h3
  rw [h3]
  simp [e]
end

section
variable {P B : Type*} [CommRing P] [IsDomain P] [CommRing B] [Algebra P B]

theorem mem_range_of_isIntegral [IsIntegrallyClosed P] [Algebra.IsStandardEtale P B] {K : Type*} [Field K] [Algebra P K]
    (χ : B →ₐ[P] K) (hinj : Function.Injective (algebraMap P K))
    (hgen : ∀ x : K, ∃ a b : B, χ b ≠ 0 ∧ x = χ a / χ b) (x : K) (hx : IsIntegral χ.range x) :
    x ∈ χ.range := by
  classical
  let φ : FractionRing P →ₐ[P] K := IsFractionRing.liftAlgHom (g := Algebra.ofId P K) hinj
  let χT : FractionRing P ⊗[P] B →ₐ[P] K := Algebra.TensorProduct.lift φ χ (fun _ _ => Commute.all _ _)
  have hχT : ∀ b : B, χT (1 ⊗ₜ b) = χ b := by intro b; simp [χT]
  have : Algebra.Etale (FractionRing P) (FractionRing P ⊗[P] B) := inferInstance
  have : Module.Finite (FractionRing P) (FractionRing P ⊗[P] B) :=
    Algebra.FormallyUnramified.finite_of_free (FractionRing P) (FractionRing P ⊗[P] B)
  have : IsReduced (FractionRing P ⊗[P] B) :=
    Algebra.FormallyUnramified.isReduced_of_field (FractionRing P) (FractionRing P ⊗[P] B)
  have : IsArtinianRing (FractionRing P ⊗[P] B) := isArtinian_of_tower (FractionRing P) inferInstance
  set I := RingHom.ker χT.toRingHom with hI
  have : I.IsPrime := RingHom.ker_isPrime _
  have hmax : I.IsMaximal := IsArtinianRing.isMaximal_of_isPrime I
  have hsurj : Function.Surjective χT := by
    intro y
    obtain ⟨a, b, hb, rfl⟩ := hgen y
    have hb' : (1 ⊗ₜ b : FractionRing P ⊗[P] B) ∉ I := by
      rw [hI, RingHom.mem_ker]; simpa [hχT] using hb
    obtain ⟨v, i, hi, hv⟩ := hmax.exists_inv hb'
    have hi0 : χT i = 0 := by rw [hI, RingHom.mem_ker] at hi; simpa using hi
    have h1 : χT v * χ b = 1 := by
      have := congrArg χT hv
      rw [map_add, map_mul, hi0, add_zero, map_one, hχT] at this
      exact this
    refine ⟨(1 ⊗ₜ a) * v, ?_⟩
    rw [map_mul, hχT, eq_div_iff hb, mul_assoc, h1, mul_one]
  let E := IsArtinianRing.equivPi (FractionRing P ⊗[P] B)
  let m : MaximalSpectrum (FractionRing P ⊗[P] B) := ⟨I, hmax⟩
  let ε := E.symm (Pi.single m 1)
  have hEε : E ε = Pi.single m 1 := by simp [ε]
  have hε1 : χT ε = 1 := by
    have h := congrFun hEε m
    rw [IsArtinianRing.equivPi_apply, Pi.single_eq_same] at h
    have : ε - 1 ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one]
      exact sub_eq_zero.mpr h
    rw [hI, RingHom.mem_ker] at this
    simpa [sub_eq_zero] using this
  have hε0 : ∀ u ∈ I, ε * u = 0 := by
    intro u hu
    apply E.injective
    rw [map_mul, map_zero, hEε]
    funext n
    by_cases hn : n = m
    · subst hn
      simp only [Pi.mul_apply, Pi.single_eq_same, one_mul, Pi.zero_apply]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hu
    · simp [Pi.single_eq_of_ne hn]
  obtain ⟨F, hFm, hFx⟩ := hx
  obtain ⟨G, hLiftMap, -, hGm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective (f := χ.rangeRestrict.toRingHom) χ.rangeRestrict_surjective F) hFm
  obtain ⟨z, hz⟩ := hsurj x
  let iR : B →+* FractionRing P ⊗[P] B :=
    (Algebra.TensorProduct.includeRight : B →ₐ[P] FractionRing P ⊗[P] B).toRingHom
  have hcomp : χT.toRingHom.comp iR = χ.toRingHom := by
    ext b; simp [iR, hχT]
  have hχ : χ.toRingHom = (algebraMap χ.range K).comp χ.rangeRestrict.toRingHom := by
    ext b; rfl
  have hεz : χT (ε * z) = x := by rw [map_mul, hε1, hz, one_mul]
  have hev : Polynomial.eval₂ iR (ε * z) G ∈ I := by
    rw [hI, RingHom.mem_ker]
    have := Polynomial.hom_eval₂ G iR χT.toRingHom (ε * z)
    rw [hcomp] at this
    change χT (Polynomial.eval₂ iR (ε * z) G) = 0
    rw [show χT (Polynomial.eval₂ iR (ε * z) G) = χT.toRingHom (Polynomial.eval₂ iR (ε * z) G) from rfl, this]
    change Polynomial.eval₂ χ.toRingHom (χT (ε * z)) G = 0
    rw [hεz, hχ, ← Polynomial.eval₂_map, hLiftMap]
    exact hFx
  have hint : iR.IsIntegralElem (ε * z) := by
    refine ⟨Polynomial.X * G, Polynomial.monic_X.mul hGm, ?_⟩
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_X]
    have : ε * z * Polynomial.eval₂ iR (ε * z) G = z * (ε * Polynomial.eval₂ iR (ε * z) G) := by ring
    rw [this, hε0 _ hev, mul_zero]
  obtain ⟨b, hb⟩ := exists_eq_one_tmul_of_isIntegralElem (ε * z) hint
  refine ⟨b, ?_⟩
  rw [← hεz, hb, hχT]
  rfl
end

end Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordIsNormal

import Desingularization.SemistableReduction.SncBlowups.IntegralTensorProduct

open scoped TensorProduct
universe u
namespace Desingularization.SemistableReduction.LevelSubrings

section
variable {P B : Type*} [CommRing P] [IsDomain P] [CommRing B] [Algebra P B]

theorem mem_algHom_range_of_isIntegral_of_etale [IsIntegrallyClosed P] [Algebra.Etale P B] {K : Type*} [Field K] [Algebra P K]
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
  obtain ⟨b, hb⟩ := Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordIsNormal.exists_eq_one_tmul_of_isIntegralElem (ε * z) hint
  refine ⟨b, ?_⟩
  rw [← hεz, hb, hχT]
  rfl
end

section
attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem mvPolynomial_map_etale {R S : Type u} [CommRing R] [CommRing S] (σ : Type) (a : R →+* S) (ha : a.Etale) :
    (MvPolynomial.map a : MvPolynomial σ R →+* MvPolynomial σ S).Etale := by
  letI := a.toAlgebra
  have h1 : (algebraMap R S).Etale := ha
  exact RingHom.Etale.isStableUnderBaseChange R S (MvPolynomial σ R) (MvPolynomial σ S) h1
end

theorem exists_ringEquiv_of_range_eq {P Q K : Type*} [CommRing P] [CommRing Q] [CommRing K] (α : P →+* K) (γ : Q →+* K)
    (hα : Function.Injective α) (hγ : Function.Injective γ) (hr : ∀ z : K, z ∈ Set.range α ↔ z ∈ Set.range γ) :
    ∃ e : P ≃+* Q, ∀ p, γ (e p) = α p := by
  have h1 : ∀ p : P, ∃ q : Q, γ q = α p := fun p => (hr _).1 ⟨p, rfl⟩
  choose f hf using h1
  let F : P →+* Q :=
    { toFun := f
      map_one' := hγ (by rw [hf, map_one, map_one])
      map_mul' := fun a b => hγ (by rw [hf, map_mul, map_mul, hf, hf])
      map_zero' := hγ (by rw [hf, map_zero, map_zero])
      map_add' := fun a b => hγ (by rw [hf, map_add, map_add, hf, hf]) }
  have hF : Function.Bijective F := by
    constructor
    · intro a b hab
      apply hα
      rw [← hf a, ← hf b]
      exact congrArg γ hab
    · intro q
      obtain ⟨p, hp⟩ := (hr _).2 ⟨q, rfl⟩
      exact ⟨p, hγ (by rw [← hp]; exact hf p)⟩
  exact ⟨RingEquiv.ofBijective F hF, hf⟩

theorem inclusion_etale_of_etale_of_range_eq {kk F K : Type u} [Field kk] [Field F] [Algebra kk F] [CommRing K] (ι : F →+* K) (hι : Function.Injective ι)
    {P' Q' : Type u} [CommRing P'] [CommRing Q'] (h : P' →+* Q') (hh : h.Etale) (α : P' →+* K) (β : Q' →+* K)
    (hα : Function.Injective α) (hβ : Function.Injective β) (hc : β.comp h = α) (PA A2 : Subalgebra kk F)
    (hPA : ∀ z : K, z ∈ Set.range α ↔ ∃ a ∈ PA, ι a = z) (hA : ∀ z : K, z ∈ Set.range β ↔ ∃ a ∈ A2, ι a = z) (hle : PA ≤ A2) :
    (Subalgebra.inclusion hle).toRingHom.Etale := by
  let γ₁ : PA →+* K := ι.comp PA.val.toRingHom
  let γ₂ : A2 →+* K := ι.comp A2.val.toRingHom
  have hγ₁ : Function.Injective γ₁ := hι.comp Subtype.val_injective
  have hγ₂ : Function.Injective γ₂ := hι.comp Subtype.val_injective
  obtain ⟨e₁, he₁⟩ := exists_ringEquiv_of_range_eq α γ₁ hα hγ₁ fun z => by
    rw [hPA]
    exact ⟨fun ⟨a, ha, hz⟩ => ⟨⟨a, ha⟩, hz⟩, fun ⟨a, hz⟩ => ⟨a, a.2, hz⟩⟩
  obtain ⟨e₂, he₂⟩ := exists_ringEquiv_of_range_eq β γ₂ hβ hγ₂ fun z => by
    rw [hA]
    exact ⟨fun ⟨a, ha, hz⟩ => ⟨⟨a, ha⟩, hz⟩, fun ⟨a, hz⟩ => ⟨a, a.2, hz⟩⟩
  have heq : (Subalgebra.inclusion hle).toRingHom = (e₂.toRingHom.comp h).comp e₁.symm.toRingHom := by
    ext a
    apply hι
    have h1 : γ₂ (e₂ (h (e₁.symm a))) = γ₁ a := by
      rw [he₂, ← RingHom.comp_apply, hc, ← he₁, RingEquiv.apply_symm_apply]
    exact h1.symm
  rw [heq]
  exact RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective e₁.symm.bijective)
    (RingHom.Etale.stableUnderComposition _ _ hh (RingHom.Etale.of_bijective e₂.bijective))

end Desingularization.SemistableReduction.LevelSubrings

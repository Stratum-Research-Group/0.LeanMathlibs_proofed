import Mathlib
open TensorProduct

namespace Desingularization.FunctorialResolution.ClosedSubsetDescent

universe u

section

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

theorem exists_prime_tensor_comap_eq (q q' : Ideal B) [q.IsPrime] [q'.IsPrime]
    (h : q.comap (algebraMap A B) = q'.comap (algebraMap A B)) :
    ∃ P : Ideal (B ⊗[A] B), P.IsPrime ∧
      P.comap (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B) = q ∧
      P.comap (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B) = q' := by
  classical
  set p := q.comap (algebraMap A B) with hp
  let g₁ : A ⧸ p →+* q.ResidueField :=
    (algebraMap (B ⧸ q) q.ResidueField).comp (Ideal.quotientMap q (algebraMap A B) le_rfl)
  let g₂ : A ⧸ p →+* q'.ResidueField :=
    (algebraMap (B ⧸ q') q'.ResidueField).comp (Ideal.quotientMap q' (algebraMap A B) h.le)
  have hg₁ : Function.Injective g₁ :=
    q.injective_algebraMap_quotient_residueField.comp (Ideal.quotientMap_injective' le_rfl)
  have hg₂ : Function.Injective g₂ :=
    q'.injective_algebraMap_quotient_residueField.comp (Ideal.quotientMap_injective' h.ge)
  letI : Algebra (A ⧸ p) q.ResidueField := g₁.toAlgebra
  letI : Algebra (A ⧸ p) q'.ResidueField := g₂.toAlgebra
  haveI : Nontrivial (q.ResidueField ⊗[A ⧸ p] q'.ResidueField) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain _ _ _ hg₁ hg₂
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (q.ResidueField ⊗[A ⧸ p] q'.ResidueField)
  haveI := hM.isPrime
  letI : Algebra A (q.ResidueField ⊗[A ⧸ p] q'.ResidueField) :=
    ((algebraMap (A ⧸ p) _).comp (Ideal.Quotient.mk p)).toAlgebra
  let f₁ : B →ₐ[A] q.ResidueField ⊗[A ⧸ p] q'.ResidueField :=
    { (Algebra.TensorProduct.includeLeftRingHom).comp (algebraMap B q.ResidueField) with
      commutes' := fun a => rfl }
  let f₂ : B →ₐ[A] q.ResidueField ⊗[A ⧸ p] q'.ResidueField :=
    { (Algebra.TensorProduct.includeRight.toRingHom).comp (algebraMap B q'.ResidueField) with
      commutes' := fun a => by
        change _ = algebraMap (A ⧸ p) _ (Ideal.Quotient.mk p a)
        rw [Algebra.TensorProduct.algebraMap_apply']
        rfl }
  let φ := Algebra.TensorProduct.productMap f₁ f₂
  have hL : ∀ b : B, φ ((Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B) b) =
      Algebra.TensorProduct.includeLeftRingHom (algebraMap B q.ResidueField b) := by
    intro b
    simp only [φ, Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.productMap_apply_tmul,
      map_one, mul_one]
    rfl
  have hR : ∀ b : B, φ ((Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B) b) =
      Algebra.TensorProduct.includeRight (algebraMap B q'.ResidueField b) := by
    intro b
    simp [φ, f₁, f₂]
  have h₁ : M.comap (Algebra.TensorProduct.includeLeftRingHom :
      q.ResidueField →+* q.ResidueField ⊗[A ⧸ p] q'.ResidueField) = ⊥ := Ideal.eq_bot_of_prime _
  have h₂ : M.comap (Algebra.TensorProduct.includeRight.toRingHom :
      q'.ResidueField →+* q.ResidueField ⊗[A ⧸ p] q'.ResidueField) = ⊥ := Ideal.eq_bot_of_prime _
  refine ⟨M.comap φ.toRingHom, Ideal.comap_isPrime _ _, ?_, ?_⟩
  · ext b
    have e := congrArg (fun I : Ideal q.ResidueField => algebraMap B q.ResidueField b ∈ I) h₁
    simp only [Ideal.mem_comap, Ideal.mem_bot, Ideal.algebraMap_residueField_eq_zero] at e
    simp only [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.coe_coe, hL]
    exact Iff.of_eq e
  · ext b
    have e := congrArg (fun I : Ideal q'.ResidueField => algebraMap B q'.ResidueField b ∈ I) h₂
    simp only [Ideal.mem_comap, Ideal.mem_bot, Ideal.algebraMap_residueField_eq_zero] at e
    simp only [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.coe_coe, hR]
    exact Iff.of_eq e

theorem le_iff_le_of_comap_eq (J : Ideal B)
    (hJ : (J.map (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B)).radical =
      (J.map (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B)).radical)
    (q q' : Ideal B) [q.IsPrime] [q'.IsPrime]
    (h : q.comap (algebraMap A B) = q'.comap (algebraMap A B)) : J ≤ q ↔ J ≤ q' := by
  obtain ⟨P, hP, hl, hr⟩ := exists_prime_tensor_comap_eq q q' h
  constructor
  · intro hq
    have h1 : J.map (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B) ≤ P := by
      rw [Ideal.map_le_iff_le_comap, hl]
      exact hq
    have h2 := (hP.radical_le_iff).mpr h1
    rw [hJ] at h2
    have h3 := le_trans Ideal.le_radical h2
    rw [Ideal.map_le_iff_le_comap, hr] at h3
    exact h3
  · intro hq
    have h1 : J.map (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B) ≤ P := by
      rw [Ideal.map_le_iff_le_comap, hr]
      exact hq
    have h2 := (hP.radical_le_iff).mpr h1
    rw [← hJ] at h2
    have h3 := le_trans Ideal.le_radical h2
    rw [Ideal.map_le_iff_le_comap, hl] at h3
    exact h3

theorem exists_descended_ideal_of_radical_eq [Module.Flat A B] [Algebra.FinitePresentation A B]
    (J : Ideal B)
    (hJ : (J.map (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B)).radical =
      (J.map (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B)).radical) :
    ∃ J₀ : Ideal A,
      (J₀.map (algebraMap A B)).radical = J.radical ∧
      PrimeSpectrum.comap (algebraMap A B) ⁻¹' PrimeSpectrum.zeroLocus (J₀ : Set A) =
        PrimeSpectrum.zeroLocus (J : Set B) ∧
      PrimeSpectrum.comap (algebraMap A B) ⁻¹' (PrimeSpectrum.zeroLocus (J₀ : Set A))ᶜ =
        (PrimeSpectrum.zeroLocus (J : Set B))ᶜ := by
  classical
  set U : Set (PrimeSpectrum B) := (PrimeSpectrum.zeroLocus (J : Set B))ᶜ with hUdef
  have hU : IsOpen U := (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl
  have hW : IsOpen (PrimeSpectrum.comap (algebraMap A B) '' U) :=
    (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation (R := A) (S := B)) U hU
  have hpre : PrimeSpectrum.comap (algebraMap A B) ⁻¹' (PrimeSpectrum.comap (algebraMap A B) '' U) = U := by
    ext x
    constructor
    · rintro ⟨y, hy, hxy⟩
      simp only [hUdef, Set.mem_compl_iff, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe] at hy ⊢
      intro hx
      exact hy ((le_iff_le_of_comap_eq J hJ y.asIdeal x.asIdeal
        (congrArg PrimeSpectrum.asIdeal hxy)).mpr hx)
    · intro hx
      exact ⟨x, hx, rfl⟩
  set J₀ : Ideal A := PrimeSpectrum.vanishingIdeal (PrimeSpectrum.comap (algebraMap A B) '' U)ᶜ
  have hZ : PrimeSpectrum.zeroLocus (J₀ : Set A) = (PrimeSpectrum.comap (algebraMap A B) '' U)ᶜ := by
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hW.isClosed_compl.closure_eq]
  have h2 : PrimeSpectrum.comap (algebraMap A B) ⁻¹' PrimeSpectrum.zeroLocus (J₀ : Set A) =
      PrimeSpectrum.zeroLocus (J : Set B) := by
    rw [hZ, Set.preimage_compl, hpre, hUdef, compl_compl]
  refine ⟨J₀, ?_, h2, by rw [Set.preimage_compl, h2]⟩
  have e : PrimeSpectrum.zeroLocus ((J₀.map (algebraMap A B) : Ideal B) : Set B) =
      PrimeSpectrum.zeroLocus (J : Set B) := by
    rw [← h2, PrimeSpectrum.preimage_comap_zeroLocus, Ideal.map, PrimeSpectrum.zeroLocus_span]
  rw [← PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, e,
    PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical]

end

private lemma le_of_forall_localRing_ker_imp {R : Type u} [CommRing R] (J₁ J₂ : Ideal R)
    (h : ∀ (D : Type u) [CommRing D] [IsLocalRing D] (g : R →+* D),
      J₁ ≤ RingHom.ker g → J₂ ≤ RingHom.ker g) : J₂ ≤ J₁ := by
  intro x hx
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  refine eq_zero_of_localization _ fun m hm => ?_
  haveI := hm.isPrime
  have key := h (Localization.AtPrime m)
    ((algebraMap (R ⧸ J₁) (Localization.AtPrime m)).comp (Ideal.Quotient.mk J₁)) ?_ hx
  · simpa using key
  · intro y hy
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hy, map_zero]

theorem ideal_eq_of_forall_localRing_ker {R : Type u} [CommRing R] (J₁ J₂ : Ideal R)
    (h : ∀ (D : Type u) [CommRing D] [IsLocalRing D] (g : R →+* D),
      J₁ ≤ RingHom.ker g ↔ J₂ ≤ RingHom.ker g) : J₁ = J₂ := by
  exact le_antisymm (le_of_forall_localRing_ker_imp J₂ J₁ fun D _ _ g => (h D g).mpr)
    (le_of_forall_localRing_ker_imp J₁ J₂ fun D _ _ g => (h D g).mp)

end Desingularization.FunctorialResolution.ClosedSubsetDescent

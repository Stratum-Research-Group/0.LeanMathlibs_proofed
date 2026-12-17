import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PartialRegularSystemOfParameters
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LocalizationAwayQuotientEquiv
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace LocalTiltPresentation

open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient MvPolynomial

universe u

theorem spanRange_eq_of_mul_isUnit {B : Type*} [CommRing B] {k : ℕ} (a b : Fin k → B) (u : Fin k → B)
    (hu : ∀ j, IsUnit (u j)) (hab : ∀ j, a j * u j = b j) : spanRange a = spanRange b := by
  apply le_antisymm
  · rw [spanRange, Ideal.span_le]; rintro _ ⟨j, rfl⟩
    obtain ⟨v, hv⟩ := (hu j).exists_right_inv
    have : a j = b j * v := by rw [← hab j, mul_assoc, hv, mul_one]
    rw [SetLike.mem_coe, this]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩)
  · rw [spanRange, Ideal.span_le]; rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, ← hab j]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩)

variable {κ : Type u} [Field κ] {C : Type u} [CommRing C] [Algebra κ C] [Algebra.FiniteType κ C]
  {R0 : Type u} [CommRing R0] [IsRegularLocalRing R0] {n : ℕ}

theorem exists_mvPolynomial_presentation_ker_sup_prod_pow (hn : 0 < n) (xR : Fin n → R0) (αS : Fin n → ℕ) (hx : IsPartRegularSystemOfParameters xR) (hα : ∀ j, 1 ≤ αS j)
    [Algebra κ (R0 ⧸ Ideal.span {∏ j, xR j ^ αS j})]
    (CM : C →ₐ[κ] R0 ⧸ Ideal.span {∏ j, xR j ^ αS j}) (xC : Fin n → C)
    (hxC : ∀ j, CM (xC j) = Ideal.Quotient.mk _ (xR j))
    (hloc : ∀ m, ∃ c u : C, IsUnit (CM u) ∧ CM c = m * CM u) :
    ∃ (N : ℕ) (ψ : MvPolynomial (Fin n ⊕ Fin N) κ →ₐ[κ] C) (k : ℕ) (g : Fin k → MvPolynomial (Fin n ⊕ Fin N) κ)
      (s : MvPolynomial (Fin n ⊕ Fin N) κ),
      Function.Surjective ψ ∧ (∀ j, ψ (X (Sum.inl j)) = xC j) ∧ IsUnit (CM (ψ s)) ∧
      (∀ j, CM (ψ (g j)) = 0) ∧
      (∀ G, CM (ψ G) = 0 → s * G ∈ spanRange g ⊔ Ideal.span {∏ j, X (Sum.inl j) ^ αS j}) ∧
      (∀ G, G * (∏ j, X (Sum.inl j) ^ αS j) ∈ spanRange g → s * G ∈ spanRange g) := by
  classical
  obtain ⟨N, f0, hf0⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹Algebra.FiniteType κ C›
  set ψ : MvPolynomial (Fin n ⊕ Fin N) κ →ₐ[κ] C := aeval (Sum.elim xC fun k => f0 (X k)) with hψ
  have hψs : Function.Surjective ψ := by
    intro c
    obtain ⟨p, rfl⟩ := hf0 c
    refine ⟨rename Sum.inr p, ?_⟩
    rw [hψ, aeval_rename]
    conv_rhs => rw [aeval_unique f0]
    rfl
  have hψX : ∀ j, ψ (X (Sum.inl j)) = xC j := fun j => by rw [hψ, aeval_X]; rfl
  have hyR : Ideal.span {∏ j, xR j ^ αS j} ≤ maximalIdeal R0 := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    have i0 : Fin n := ⟨0, hn⟩
    obtain ⟨c, hc⟩ := dvd_trans (dvd_pow_self (xR i0) (by have := hα i0; omega))
      (Finset.dvd_prod_of_mem (fun j => xR j ^ αS j) (Finset.mem_univ i0))
    rw [SetLike.mem_coe, hc]; exact Ideal.mul_mem_right _ _ (hx.1 i0)
  letI : IsLocalRing (R0 ⧸ Ideal.span {∏ j, xR j ^ αS j}) := isLocalRing_quotient_of_le_maximalIdeal _ hyR
  set φM : MvPolynomial (Fin n ⊕ Fin N) κ →ₐ[κ] R0 ⧸ Ideal.span {∏ j, xR j ^ αS j} := CM.comp ψ with hφM
  set z : Ideal (MvPolynomial (Fin n ⊕ Fin N) κ) := (maximalIdeal _).comap φM.toRingHom with hz
  haveI : z.IsPrime := Ideal.comap_isPrime _ _
  have hzu : ∀ T, T ∉ z ↔ IsUnit (φM T) := fun T => by
    rw [hz, Ideal.mem_comap]; exact notMem_maximalIdeal
  have hunits : ∀ y : z.primeCompl, IsUnit (φM y) := fun y => (hzu y).mp y.2
  set πB := IsLocalization.liftAlgHom (S := Localization.AtPrime z) hunits with hπBdef
  have hπB : ∀ G, πB (algebraMap (MvPolynomial (Fin n ⊕ Fin N) κ) (Localization.AtPrime z) G) = φM G := fun G =>
    IsLocalization.lift_eq _ _
  have hπBs : Function.Surjective πB := by
    intro m
    obtain ⟨c, u, hu, hcu⟩ := hloc m
    obtain ⟨G, rfl⟩ := hψs c
    obtain ⟨T, rfl⟩ := hψs u
    have hT : T ∈ z.primeCompl := (hzu T).mpr hu
    refine ⟨IsLocalization.mk' (Localization.AtPrime z) G ⟨T, hT⟩, ?_⟩
    have hspec := congrArg πB (IsLocalization.mk'_spec (Localization.AtPrime z) G ⟨T, hT⟩)
    rw [map_mul, hπB, hπB] at hspec
    exact hu.mul_left_inj.mp (hspec.trans hcu)
  have hXz : ∀ j, X (Sum.inl j) ∈ z := fun j => by
    rw [hz, Ideal.mem_comap]
    show φM (X (Sum.inl j)) ∈ _
    rw [hφM, AlgHom.comp_apply, hψX, hxC]
    exact mk_mem_maximalIdeal_quotient _ hyR (hx.1 j)
  have hXB := isPartRegularSystemOfParameters_X (κ := κ) z Sum.inl Sum.inl_injective hXz
  obtain ⟨k, a, ha0, hker, hreg⟩ := exists_ker_eq_sup_span_prod_pow_isSMulRegular (κ := κ) xR αS hx hα hn πB hπBs
    (fun j => algebraMap (MvPolynomial (Fin n ⊕ Fin N) κ) (Localization.AtPrime z) (X (Sum.inl j))) hXB (fun j => by
      rw [hπB, hφM, AlgHom.comp_apply, hψX, hxC])
  choose gt hgt using fun j => IsLocalization.mk'_surjective z.primeCompl (a j)
  set g : Fin k → MvPolynomial (Fin n ⊕ Fin N) κ := fun j => (gt j).1
  have hga : ∀ j, a j * algebraMap (MvPolynomial (Fin n ⊕ Fin N) κ) (Localization.AtPrime z) (gt j).2.1 =
      algebraMap (MvPolynomial (Fin n ⊕ Fin N) κ) (Localization.AtPrime z) (g j) := fun j => by
    rw [← hgt j]; exact IsLocalization.mk'_spec _ _ _
  have hspan : spanRange a = spanRange (fun j => algebraMap (MvPolynomial (Fin n ⊕ Fin N) κ) (Localization.AtPrime z) (g j)) :=
    spanRange_eq_of_mul_isUnit a _ _ (fun j => IsLocalization.map_units (Localization.AtPrime z) (gt j).2) hga
  have hw : (∏ j, algebraMap (MvPolynomial (Fin n ⊕ Fin N) κ) (Localization.AtPrime z) (X (Sum.inl j)) ^ αS j) =
      algebraMap (MvPolynomial (Fin n ⊕ Fin N) κ) (Localization.AtPrime z) (∏ j, X (Sum.inl j) ^ αS j) := by
    rw [map_prod]; simp only [map_pow]
  rw [hspan, hw] at hker hreg
  obtain ⟨s, hsz, h1, h2⟩ := exists_mul_mem_of_ker_localizationAtPrime_eq_sup z πB.toRingHom g (∏ j, X (Sum.inl j) ^ αS j) hker hreg
  refine ⟨N, ψ, k, g, s, hψs, hψX, (hzu s).mp hsz, fun j => ?_, fun G hG => h1 G ?_, h2⟩
  · have := congrArg πB (hga j)
    rw [map_mul, ha0 j, zero_mul, hπB] at this
    exact this.symm
  · show πB (algebraMap _ _ G) = 0
    rw [hπB]; exact hG

end LocalTiltPresentation
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.AdicCompletion.Algebra

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.RegularChartPrimeAtUnitLocus

open AdicCompletion

universe u v

theorem eq_of_mk_pow_eq {B : Type v} [CommRing B] (J : Ideal B) [IsHausdorff J B] {x y : B}
    (h : ∀ n, Ideal.Quotient.mk (J ^ n) x = Ideal.Quotient.mk (J ^ n) y) : x = y := by
  refine sub_eq_zero.mp (IsHausdorff.haus (inferInstance : IsHausdorff J B) (x - y) (fun n => ?_))
  rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
  exact Ideal.Quotient.eq.mp (h n)

section
variable {R : Type u} {B : Type v} [CommRing R] [CommRing B] [Algebra R B] (I : Ideal R)

theorem pow_le_comap_map_pow (n : ℕ) : I ^ n ≤ ((I.map (algebraMap R B)) ^ n).comap (algebraMap R B) := by
  rw [← Ideal.map_pow]
  exact Ideal.le_comap_map

noncomputable def toQuotientMapPow (n : ℕ) : AdicCompletion I R →+* B ⧸ (I.map (algebraMap R B)) ^ n :=
  (Ideal.quotientMap _ (algebraMap R B) (pow_le_comap_map_pow I n)).comp (evalₐ I n : AdicCompletion I R →+* R ⧸ I ^ n)

theorem toQuotientMapPow_apply (n : ℕ) (x : AdicCompletion I R) (c : R) (hc : evalₐ I n x = Ideal.Quotient.mk _ c) :
    toQuotientMapPow I n x = Ideal.Quotient.mk _ (algebraMap R B c) := by
  simp only [toQuotientMapPow, RingHom.coe_comp, Function.comp_apply]
  rw [show ((evalₐ I n : AdicCompletion I R →+* R ⧸ I ^ n) x) = evalₐ I n x from rfl, hc,
    Ideal.quotientMap_mk]

theorem factorPow_comp_toQuotientMapPow {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (I.map (algebraMap R B)) hle).comp (toQuotientMapPow I n) = toQuotientMapPow I m := by
  ext x
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (evalₐ I n x)
  have hm : evalₐ I m x = Ideal.Quotient.mk _ c := by
    obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective I R x
    rw [evalₐ_mk] at hc ⊢
    rw [Ideal.Quotient.eq]
    have h1 := s.property hle
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h1
    have h2 : s.val n - c ∈ I ^ n := Ideal.Quotient.eq.mp hc.symm
    have h3 : s.val n - c ∈ I ^ m := Ideal.pow_le_pow_right hle h2
    have := add_mem h1 h3
    simpa using this
  rw [RingHom.comp_apply, toQuotientMapPow_apply I n x c hc.symm, toQuotientMapPow_apply I m x c hm, Ideal.Quotient.factorPow,
    Ideal.Quotient.factor_mk]

end

theorem exists_ringEquiv_adicCompletion {R : Type u} {B : Type v} [CommRing R] [CommRing B] [Algebra R B] (I : Ideal R)
    [hB : IsAdicComplete (I.map (algebraMap R B)) B]
    (hs : ∀ (n : ℕ) (b : B), ∃ a : R, b - algebraMap R B a ∈ (I.map (algebraMap R B)) ^ n)
    (hi : ∀ (n : ℕ) (a : R), algebraMap R B a ∈ (I.map (algebraMap R B)) ^ n → a ∈ I ^ n) :
    ∃ e : AdicCompletion I R ≃+* B, ∀ a : R, e (algebraMap R (AdicCompletion I R) a) = algebraMap R B a := by
  set J := I.map (algebraMap R B) with hJ
  let F : AdicCompletion I R →+* B := IsAdicComplete.liftRingHom J (toQuotientMapPow I) (fun hle => factorPow_comp_toQuotientMapPow I hle)
  have hF : ∀ n x, Ideal.Quotient.mk (J ^ n) (F x) = toQuotientMapPow I n x := fun n x =>
    IsAdicComplete.mk_liftRingHom J (toQuotientMapPow I) (fun hle => factorPow_comp_toQuotientMapPow I hle) n x
  have hinjn : ∀ n, Function.Injective (Ideal.quotientMap (J ^ n) (algebraMap R B) (pow_le_comap_map_pow I n)) :=
    fun n => Ideal.quotientMap_injective' (fun a ha => hi n a ha)
  have hinj : Function.Injective F := by
    intro x y h
    refine AdicCompletion.ext_evalₐ (fun n => hinjn n ?_)
    have h1 := hF n x
    rw [h, hF n y] at h1
    exact h1.symm
  have hsurj : Function.Surjective F := by
    intro b
    choose a ha using fun n => hs n b
    have hcau : ∀ {m n : ℕ}, m ≤ n → a m ≡ a n [SMOD (I ^ m • ⊤ : Submodule R R)] := by
      intro m n hmn
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      apply hi m
      have h1 : b - algebraMap R B (a n) ∈ J ^ m := Ideal.pow_le_pow_right hmn (ha n)
      have := sub_mem h1 (ha m)
      rw [map_sub]
      convert this using 1
      ring
    let s : AdicCauchySequence I R := ⟨a, fun hmn => hcau hmn⟩
    refine ⟨AdicCompletion.mk I R s, eq_of_mk_pow_eq J (fun n => ?_)⟩
    rw [hF n, toQuotientMapPow_apply I n _ (a n) (evalₐ_mk I n s)]
    exact (Ideal.Quotient.eq.mpr (ha n)).symm
  refine ⟨RingEquiv.ofBijective F ⟨hinj, hsurj⟩, fun a => ?_⟩
  show F _ = _
  refine eq_of_mk_pow_eq J (fun n => ?_)
  rw [hF n, toQuotientMapPow_apply I n _ a]
  rw [AdicCompletion.algebraMap_apply, evalₐ_of]
  rfl

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.RegularChartPrimeAtUnitLocus

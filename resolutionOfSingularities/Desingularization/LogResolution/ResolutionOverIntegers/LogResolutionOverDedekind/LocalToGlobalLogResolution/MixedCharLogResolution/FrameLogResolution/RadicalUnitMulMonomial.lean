import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.RestrictResidueMap
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.RestrictResidueMap

theorem mem_radicalIn_unit_mul_monomial {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R : Subalgebra k K} {πR : Set K}
    (C : LogCoordinates R πR) (hS : IsPositiveOrthant C) (γ : Fin C.r → ℕ) (u : R) (hu : IsUnit u) {z : K}
    (hz : z ∈ radicalIn R πR) :
    z ∈ radicalIn R {((u * ∏ l, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.maximalIdealGenerators C (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.boundaryEquation_mem C hS) (Sum.inl l) ^ γ l : R) : K)} := by
  obtain ⟨a0, ha0, hcof, hrad⟩ := C.bdry
  rw [hrad] at hz
  obtain ⟨hzR, n, hn⟩ := hz
  have hnn := (hS a0).1 ha0
  have hb1 : ∀ l, 1 ≤ (a0 l).toNat := by
    intro l
    obtain ⟨kk, hk⟩ := hcof _ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.single_mem_monoid C hS l)
    have h1 := (hS _).1 hk l
    have h2 : (kk • a0 - (Pi.single l 1 : Fin C.r → ℤ)) l = (kk : ℤ) * a0 l - 1 := by simp
    rw [h2] at h1
    have ha : a0 l ≠ 0 := fun h0 => by rw [h0, mul_zero] at h1; norm_num at h1
    have := hnn l
    omega
  obtain ⟨b0, hab⟩ : ∃ b0 : Fin C.r → ℕ, a0 = fun l => ((b0 l : ℕ) : ℤ) :=
    ⟨fun l => (a0 l).toNat, funext fun l => (Int.toNat_of_nonneg (hnn l)).symm⟩
  have hb1' : ∀ l, 1 ≤ b0 l := fun l => by have := hb1 l; rw [hab] at this; simpa using this
  rw [hab, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.coe_prod_chartUnits_zpow] at hn
  set xB := fun l => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.maximalIdealGenerators C (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.boundaryEquation_mem C hS) (Sum.inl l) with hxB
  have he : monomial C.boundaryEquation b0 = ((∏ l, xB l ^ b0 l : R) : K) := by
    simp [monomial, xB, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.maximalIdealGenerators, LogCoordinates.boundaryEquation]
  rw [he] at hn
  obtain ⟨r, hr, hzr⟩ := mem_spanIn_singleton_iff.1 hn
  set Kk := ∑ l, γ l
  have hdvd : (u * ∏ l, xB l ^ γ l) ∣ (∏ l, xB l ^ b0 l) ^ Kk := by
    rw [hu.mul_left_dvd, ← Finset.prod_pow]
    apply Finset.prod_dvd_prod_of_dvd
    intro l _
    rw [← pow_mul]
    apply pow_dvd_pow
    calc γ l ≤ Kk := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
      _ ≤ b0 l * Kk := Nat.le_mul_of_pos_left _ (hb1' l)
  obtain ⟨w, hw⟩ := hdvd
  have hcast : ((∏ l, xB l ^ b0 l : R) : K) ^ Kk = ((u * ∏ l, xB l ^ γ l : R) : K) * (w : K) := by
    rw [← SubmonoidClass.coe_pow, hw, MulMemClass.coe_mul]
  refine ⟨hzR, n * Kk, mem_spanIn_singleton_iff.2 ⟨r ^ Kk * w, R.mul_mem (R.pow_mem hr _) w.2, ?_⟩⟩
  rw [pow_mul, hzr, mul_pow, hcast]
  ring

theorem prod_erase_mem_radical_of_pow_mem {S : Type*} [CommRing S] {r : ℕ} (i : Fin r) (x : Fin r → S) (bn : Fin r → ℕ) (hbi : bn i = 0)
    (v mb : S) (hv : IsUnit v) (n : ℕ)
    (ht : (v * (∏ l, x l ^ bn l) * ∏ l ∈ Finset.univ.erase i, x l) ^ n ∈ Ideal.span {mb}) :
    ∏ l ∈ Finset.univ.erase i, x l ∈ (Ideal.span {mb}).radical := by
  set P := ∏ l ∈ Finset.univ.erase i, x l
  set M := ∑ l, bn l
  have h1 : ∏ l, x l ^ bn l = ∏ l ∈ Finset.univ.erase i, x l ^ bn l :=
    (Finset.prod_erase _ (by simp [hbi])).symm
  have hd1 : ∏ l ∈ Finset.univ.erase i, x l ^ bn l ∣ P ^ M := by
    rw [← Finset.prod_pow]
    apply Finset.prod_dvd_prod_of_dvd
    intro l _
    exact pow_dvd_pow _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
  have hd : v * (∏ l, x l ^ bn l) * P ∣ P ^ (M + 1) := by
    rw [mul_assoc, hv.mul_left_dvd, h1, pow_succ]
    exact mul_dvd_mul_right hd1 P
  refine ⟨(M + 1) * n, ?_⟩
  rw [pow_mul]
  exact Ideal.mem_span_singleton.2 ((Ideal.mem_span_singleton.1 ht).trans (pow_dvd_pow_of_dvd hd n))

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.RestrictResidueMap

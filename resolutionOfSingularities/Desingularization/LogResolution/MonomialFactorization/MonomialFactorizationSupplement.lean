import Mathlib
import Desingularization.AlgebraicIndependence.RegularLocalRingQuotient
import Desingularization.LogResolution.MonomialFactorization.MonomialFactorization

namespace Desingularization.LogResolution.RegularSystemMonomials
universe u

open IsLocalRing in
theorem _root_.Desingularization.SemistableReduction.RegularSystemMonomials.linearIndependent_toCotangent_of_span_eq_maximalIdeal {R : Type u} [CommRing R] [IsRegularLocalRing R] {m : ℕ} (z : Fin m → R)
    (hz : Ideal.span (Set.range z) = IsLocalRing.maximalIdeal R) (hdim : ringKrullDim R = m)
    (hzm : ∀ i, z i ∈ maximalIdeal R) :
    LinearIndependent (ResidueField R)
      (fun j => (maximalIdeal R).toCotangent ⟨z j, hzm j⟩ : Fin m → CotangentSpace R) := by
  have hfr : Module.finrank (ResidueField R) (CotangentSpace R) = m := by
    have h := (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance
    rw [hdim] at h
    exact_mod_cast h
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · rw [top_le_iff]
    have hr : Set.range (fun j => (maximalIdeal R).toCotangent ⟨z j, hzm j⟩) =
        (maximalIdeal R).toCotangent '' Set.range (fun j => (⟨z j, hzm j⟩ : maximalIdeal R)) := by
      rw [← Set.range_comp]; rfl
    rw [hr, IsLocalRing.CotangentSpace.span_image_eq_top_iff]
    apply Submodule.map_injective_of_injective (maximalIdeal R).injective_subtype
    rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp]
    exact hz
  · rw [Fintype.card_fin, hfr]

theorem _root_.Desingularization.SemistableReduction.RegularSystemMonomials.exists_eq_prod_pow_mul_of_forall_not_dvd {R : Type u} [CommRing R] [IsDomain R] [WfDvdMonoid R] {m : ℕ} (z : Fin m → R)
    (hzu : ∀ i, ¬ IsUnit (z i)) :
    ∀ g : R, g ≠ 0 → ∃ (e : Fin m → ℕ) (h : R), g = (∏ i, z i ^ e i) * h ∧ ∀ i, ¬ z i ∣ h := by
  intro g
  induction g using (wellFounded_dvdNotUnit (α := R)).induction with
  | _ g IH =>
  intro hg
  by_cases hd : ∃ i, z i ∣ g
  · obtain ⟨i, g', rfl⟩ := hd
    have hg' : g' ≠ 0 := by rintro rfl; simp at hg
    obtain ⟨e, h, he, hh⟩ := IH g' ⟨hg', z i, hzu i, by ring⟩ hg'
    refine ⟨(e + Pi.single i 1 : Fin m → ℕ), h, ?_, hh⟩
    have hp : (∏ j, z j ^ ((e + Pi.single i 1 : Fin m → ℕ) j)) = (∏ j, z j ^ e j) * z i := by
      simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_eq_single i]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    rw [hp, he]; ring
  · push Not at hd
    exact ⟨0, g, by simp, hd⟩

open IsLocalRing in
theorem exists_eq_unit_mul_prod_pow_of_radical_eq {R : Type u} [CommRing R] [IsRegularLocalRing R] {m : ℕ} (z : Fin m → R)
    (hz : Ideal.span (Set.range z) = IsLocalRing.maximalIdeal R) (hdim : ringKrullDim R = m)
    (S : Finset (Fin m)) (g : R) (hg : g ≠ 0)
    (hrad : (Ideal.span {g}).radical = (Ideal.span {∏ i ∈ S, z i}).radical) :
    ∃ (e : Fin m → ℕ) (c : Rˣ), g = c * ∏ i, z i ^ e i := by
  have : IsDomain R := Desingularization.LocalCoordinates.RegularAndNormalCrossings.RegularLocalRing.isDomain R
  have hzm : ∀ i, z i ∈ maximalIdeal R := fun i => hz ▸ Ideal.subset_span ⟨i, rfl⟩
  have hli := _root_.Desingularization.SemistableReduction.RegularSystemMonomials.linearIndependent_toCotangent_of_span_eq_maximalIdeal z hz hdim hzm
  have hsq : ∀ i, z i ∉ maximalIdeal R ^ 2 :=
    Desingularization.LocalCoordinates.RegularAndNormalCrossings.RegularLocalRing.notMem_maximalIdeal_sq z hzm hli
  have hpr : ∀ i, (Ideal.span ({z i} : Set R)).IsPrime :=
    Desingularization.LocalCoordinates.RegularAndNormalCrossings.RegularLocalRing.isPrime_span_singleton z hzm hli
  have hz0 : ∀ i, z i ≠ 0 := fun i h0 => hsq i (h0 ▸ Ideal.zero_mem _)
  have hzu : ∀ i, ¬ IsUnit (z i) := fun i => (IsLocalRing.mem_maximalIdeal _).mp (hzm i)
  obtain ⟨e, h, he, hh⟩ := _root_.Desingularization.SemistableReduction.RegularSystemMonomials.exists_eq_prod_pow_mul_of_forall_not_dvd z hzu g hg
  have hh0 : h ≠ 0 := by rintro rfl; simp at he; exact hg he
  suffices hu : IsUnit h by
    obtain ⟨c, rfl⟩ := hu
    exact ⟨e, c, by rw [he, mul_comm]⟩
  by_contra hnu
  have hne : Ideal.span ({h} : Set R) ≠ ⊤ := by
    rwa [Ne, Ideal.span_singleton_eq_top]
  obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes hne
  have hPp : P.IsPrime := hP.isPrime
  have hhP : h ∈ P := hP.1.2 (Ideal.mem_span_singleton_self h)
  have hgP : g ∈ P := he ▸ P.mul_mem_left _ hhP
  have hprodP : ∏ i ∈ S, z i ∈ P := by
    have h1 : ∏ i ∈ S, z i ∈ (Ideal.span {∏ i ∈ S, z i}).radical :=
      Ideal.le_radical (Ideal.mem_span_singleton_self _)
    rw [← hrad] at h1
    have h2 : (Ideal.span {g}).radical ≤ P :=
      (Ideal.IsPrime.radical_le_iff hPp).mpr ((Ideal.span_singleton_le_iff_mem P).mpr hgP)
    exact h2 h1
  obtain ⟨i, -, hiP⟩ := (Ideal.IsPrime.prod_mem_iff (p := P)).mp hprodP
  have := hpr i
  have hle : Ideal.span ({z i} : Set R) ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr hiP
  have hPh : P.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P hP
  have hzh : 1 ≤ (Ideal.span ({z i} : Set R)).height :=
    Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero (hz0 i))
  have heq : Ideal.span ({z i} : Set R) = P := Ideal.eq_of_le_of_height_le _ hle (hPh.trans hzh)
  exact hh i (Ideal.mem_span_singleton.mp (heq ▸ hhP))

end Desingularization.LogResolution.RegularSystemMonomials


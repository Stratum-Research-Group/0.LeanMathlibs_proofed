import Mathlib
import Desingularization.AlgebraicIndependence.RegularLocalRingQuotient

namespace Desingularization.LogResolution.RegularSystemMonomials
universe u

open IsLocalRing in
theorem linearIndependent_toCotangent_of_span_eq_maximalIdeal {R : Type u} [CommRing R] [IsRegularLocalRing R] {m : ℕ} (z : Fin m → R)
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

theorem exists_eq_prod_pow_mul_of_forall_not_dvd {R : Type u} [CommRing R] [IsDomain R] [WfDvdMonoid R] {m : ℕ} (z : Fin m → R)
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

end Desingularization.LogResolution.RegularSystemMonomials

import Desingularization.AlgebraicIndependence.RegularLocalRingQuotient
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.MaximalIdealSquare
open IsLocalRing

theorem comap_maximalIdeal_of_surjective {R R' : Type*} [CommRing R] [CommRing R'] [IsLocalRing R] [IsLocalRing R'] (f : R →+* R')
    (hf : Function.Surjective f) : (maximalIdeal R').comap f = maximalIdeal R :=
  IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective f hf)

theorem ker_le_maximalIdeal_of_surjective {R R' : Type*} [CommRing R] [CommRing R'] [IsLocalRing R] [IsLocalRing R'] (f : R →+* R')
    (hf : Function.Surjective f) : RingHom.ker f ≤ maximalIdeal R := by
  rw [← comap_maximalIdeal_of_surjective f hf]
  intro x hx
  rw [Ideal.mem_comap, (RingHom.mem_ker).1 hx]
  exact Ideal.zero_mem _

theorem spanFinrank_maximalIdeal_le_of_ker_le_sq {R R' : Type*} [CommRing R] [CommRing R'] [IsLocalRing R] [IsNoetherianRing R]
    [IsLocalRing R'] [IsNoetherianRing R'] (f : R →+* R') (hf : Function.Surjective f)
    (hk : RingHom.ker f ≤ maximalIdeal R ^ 2) :
    (maximalIdeal R).spanFinrank ≤ (maximalIdeal R').spanFinrank := by
  classical
  have hfg : (maximalIdeal R').FG := IsNoetherian.noetherian _
  obtain ⟨s, hs, hsp⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank hfg
  set g := Function.surjInv hf
  have hg : ∀ z, f (g z) = z := Function.surjInv_eq hf
  have himg : maximalIdeal R' = (Ideal.span ((s.image g : Finset R) : Set R)).map f := by
    rw [Ideal.map_span, Finset.coe_image, Set.image_image]
    simp only [hg, Set.image_id']
    exact hsp.symm
  have hle : maximalIdeal R ≤ Ideal.span ((s.image g : Finset R) : Set R) := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _) (maximalIdeal_le_jacobson _) ?_
    intro a ha
    have hfa : f a ∈ maximalIdeal R' := by
      rw [← comap_maximalIdeal_of_surjective f hf] at ha
      exact ha
    rw [himg, Ideal.mem_map_iff_of_surjective _ hf] at hfa
    obtain ⟨b, hb, hba⟩ := hfa
    have hab : a - b ∈ maximalIdeal R ^ 2 := hk ((RingHom.mem_ker).2 (by rw [map_sub, hba, sub_self]))
    rw [pow_two, ← Ideal.smul_eq_mul] at hab
    have : a = b + (a - b) := by ring
    rw [this]
    exact Submodule.add_mem_sup hb hab
  have hge : Ideal.span ((s.image g : Finset R) : Set R) ≤ maximalIdeal R := by
    rw [Ideal.span_le, Finset.coe_image]
    rintro _ ⟨z, hz, rfl⟩
    rw [← comap_maximalIdeal_of_surjective f hf, SetLike.mem_coe, Ideal.mem_comap, hg, ← hsp]
    exact Ideal.subset_span hz
  rw [le_antisymm hle hge]
  refine le_trans (Submodule.spanFinrank_span_le_ncard_of_finite (Finset.finite_toSet _)) ?_
  rw [Set.ncard_coe_finset, ← hs]
  exact Finset.card_image_le

theorem ker_eq_bot_of_le_maximalIdeal_sq {R R' : Type*} [CommRing R] [CommRing R'] [IsRegularLocalRing R]
    [IsRegularLocalRing R'] (f : R →+* R') (hf : Function.Surjective f)
    (hk : RingHom.ker f ≤ maximalIdeal R ^ 2) : RingHom.ker f = ⊥ := by
  by_contra hne
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have := Desingularization.LocalCoordinates.RegularAndNormalCrossings.RegularLocalRing.isDomain R
  have hxm : x ∈ maximalIdeal R := ker_le_maximalIdeal_of_surjective f hf hx
  have hnz : x ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero hx0
  have h1 := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors hnz hxm
  have hsp : Ideal.span {x} ≤ RingHom.ker f := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hx
  have h2 := ringKrullDim_le_of_surjective (Ideal.Quotient.lift _ f hsp)
    (Ideal.Quotient.lift_surjective_of_surjective _ hsp hf)
  have h3 := spanFinrank_maximalIdeal_le_of_ker_le_sq f hf hk
  have e1 := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
  have e2 := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R')
  rw [← e1] at h1
  rw [← e2] at h2
  have h4 : ((maximalIdeal R').spanFinrank : WithBot ℕ∞) + 1 ≤ (maximalIdeal R).spanFinrank := by
    rw [← h1]
    exact add_le_add_left h2 1
  have h5 : (maximalIdeal R').spanFinrank + 1 ≤ (maximalIdeal R).spanFinrank := by exact_mod_cast h4
  omega

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.MaximalIdealSquare

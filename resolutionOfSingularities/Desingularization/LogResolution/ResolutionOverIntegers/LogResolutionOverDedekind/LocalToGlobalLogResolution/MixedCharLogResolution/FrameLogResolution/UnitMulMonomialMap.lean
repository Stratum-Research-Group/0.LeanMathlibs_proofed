import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BoundaryEquationCenter
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.UnitMulMonomialOfVanishingLocus
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open IsLocalRing

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.RestrictResidueMap

universe v

theorem card_ne_eq_sub_one {r : ℕ} (i : Fin r) : Fintype.card {l : Fin r // l ≠ i} = r - 1 := by
  rw [Fintype.card_of_subtype (Finset.univ.erase i) (fun x => by simp),
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

theorem prod_erase_eq_prod_equiv {M : Type*} [CommMonoid M] {r : ℕ} (i : Fin r) (σ : Fin (r - 1) ≃ {l : Fin r // l ≠ i})
    (g : Fin r → M) : ∏ l ∈ Finset.univ.erase i, g l = ∏ k, g (σ k) := by
  rw [Equiv.prod_comp σ (fun l => g l)]
  exact Finset.prod_subtype _ (fun x => by simp) g

section
variable {B S : Type v} [CommRing B] [IsLocalRing B] [CommRing S]

theorem not_isUnit_map_of_mem_maximalIdeal (φ : B →+* S) (hφ : Function.Surjective φ) {x : B} (hx : x ∈ maximalIdeal B)
    (hker : RingHom.ker φ = Ideal.span {x}) {b : B} (hb : b ∈ maximalIdeal B) : ¬ IsUnit (φ b) := by
  rintro ⟨w, hw⟩
  obtain ⟨b', hb'⟩ := hφ (↑w⁻¹)
  have h1 : φ (b * b' - 1) = 0 := by
    rw [map_sub, map_mul, hb', ← hw, Units.mul_inv, map_one, sub_self]
  have h2 : b * b' - 1 ∈ maximalIdeal B := by
    have h : b * b' - 1 ∈ RingHom.ker φ := h1
    rw [hker] at h
    exact (Ideal.span_le.2 (Set.singleton_subset_iff.2 hx)) h
  have h3 : b * b' ∈ maximalIdeal B := Ideal.mul_mem_right _ _ hb
  have h4 := (maximalIdeal B).sub_mem h3 h2
  have e : b * b' - (b * b' - 1) = 1 := by ring
  rw [e] at h4
  exact (maximalIdeal.isMaximal B).ne_top ((Ideal.eq_top_iff_one _).2 h4)

theorem isUnit_of_isUnit_map_of_ker_eq_span (φ : B →+* S) (hφ : Function.Surjective φ) {x : B} (hx : x ∈ maximalIdeal B)
    (hker : RingHom.ker φ = Ideal.span {x}) {u : B} (hu : IsUnit (φ u)) : IsUnit u := by
  by_contra hn
  exact not_isUnit_map_of_mem_maximalIdeal φ hφ hx hker ((mem_maximalIdeal _).2 hn) hu

theorem maximalIdeal_eq_map_maximalIdeal [IsLocalRing S] (φ : B →+* S) (hφ : Function.Surjective φ) {x : B} (hx : x ∈ maximalIdeal B)
    (hker : RingHom.ker φ = Ideal.span {x}) : maximalIdeal S = Ideal.map φ (maximalIdeal B) := by
  apply le_antisymm
  · intro s hs
    obtain ⟨b, rfl⟩ := hφ s
    have hb : b ∈ maximalIdeal B := by
      by_contra hn
      have hu : IsUnit b := by
        by_contra hn'
        exact hn ((mem_maximalIdeal _).2 hn')
      exact (mem_maximalIdeal _).1 hs (hu.map φ)
    exact Ideal.mem_map_of_mem φ hb
  · rw [Ideal.map_le_iff_le_comap]
    intro b hb
    exact (mem_maximalIdeal _).2 (not_isUnit_map_of_mem_maximalIdeal φ hφ hx hker hb)

theorem exists_unit_mul_monomial_map_eq [IsNoetherianRing B] {r c : ℕ} (f : Fin r ⊕ Fin c → B) (hf : ∀ j, f j ∈ maximalIdeal B)
    (hspan : Ideal.span (Set.range f) = maximalIdeal B) (hdim : ringKrullDim B = ((r + c : ℕ) : WithBot ℕ∞))
    (φ : B →+* S) (hφ : Function.Surjective φ) (i : Fin r) (hker : RingHom.ker φ = Ideal.span {f (Sum.inl i)})
    (mb : S) (hmb : mb ≠ 0)
    (hP : ∏ l ∈ Finset.univ.erase i, φ (f (Sum.inl l)) ∈ (Ideal.span {mb}).radical) :
    ∃ (γ : Fin r → ℕ) (u : B), IsUnit u ∧ γ i = 0 ∧ φ (u * ∏ l, f (Sum.inl l) ^ γ l) = mb := by
  haveI hB : IsRegularLocalRing B := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.isRegularLocalRing f hf hspan hdim
  have hx2 := IsRegularLocalRing.notMem_maximalIdeal_sq f hf
    (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.linearIndependent_toCotangent f hf hspan hdim) (Sum.inl i)
  haveI hA : IsRegularLocalRing (B ⧸ Ideal.span {f (Sum.inl i)}) :=
    IsRegularLocalRing.isRegularLocalRing_quotient_span_singleton (hf _) hx2
  have hdA := IsRegularLocalRing.ringKrullDim_quotient_span_singleton_add_one (hf _) hx2
  let e : (B ⧸ Ideal.span {f (Sum.inl i)}) ≃+* S :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hφ)
  haveI hS : IsRegularLocalRing S := IsRegularLocalRing.of_ringEquiv e
  have hdS : ringKrullDim S = ringKrullDim (B ⧸ Ideal.span {f (Sum.inl i)}) :=
    (ringKrullDim_eq_of_ringEquiv e).symm
  have hmax := maximalIdeal_eq_map_maximalIdeal φ hφ (hf _) hker
  have hmemS : ∀ j, φ (f j) ∈ maximalIdeal S := fun j => hmax ▸ Ideal.mem_map_of_mem φ (hf j)
  have hxi0 : φ (f (Sum.inl i)) = 0 := by
    have h : f (Sum.inl i) ∈ RingHom.ker φ := by
      rw [hker]
      exact Ideal.subset_span rfl
    exact h
  let σ : Fin (r - 1) ≃ {l : Fin r // l ≠ i} := (Fintype.equivFinOfCardEq (card_ne_eq_sub_one i)).symm
  let xs : Fin (r - 1) → S := fun k => φ (f (Sum.inl (σ k).1))
  let t : Fin c → S := fun j => φ (f (Sum.inr j))
  have hrsp : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem S (r - 1 + c) (Fin.append xs t) := by
    refine ⟨le_antisymm ?_ ?_, ?_⟩
    · rw [Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      refine Fin.addCases (fun k => ?_) (fun j => ?_) k
      · rw [Fin.append_left]
        exact hmemS _
      · rw [Fin.append_right]
        exact hmemS _
    · rw [hmax, ← hspan, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      rcases j with l | j
      · by_cases hl : l = i
        · subst hl
          rw [SetLike.mem_coe, hxi0]
          exact Ideal.zero_mem _
        · refine Ideal.subset_span ⟨Fin.castAdd c (σ.symm ⟨l, hl⟩), ?_⟩
          rw [Fin.append_left]
          simp [xs]
      · refine Ideal.subset_span ⟨Fin.natAdd (r - 1) j, ?_⟩
        rw [Fin.append_right]
    · have hn := (IsRegularLocalRing.spanFinrank_maximalIdeal (R := B ⧸ Ideal.span {f (Sum.inl i)}))
      rw [hdS, ← hn]
      rw [← hn, hdim] at hdA
      have hnat : (maximalIdeal (B ⧸ Ideal.span {f (Sum.inl i)})).spanFinrank + 1 = r + c := by
        exact_mod_cast hdA
      have hr : 1 ≤ r := by
        rcases Nat.eq_zero_or_pos r with h | h
        · subst h
          exact i.elim0
        · exact h
      have h' : r - 1 + c = (maximalIdeal (B ⧸ Ideal.span {f (Sum.inl i)})).spanFinrank := by omega
      rw [h']
  have hprod : ∏ l ∈ Finset.univ.erase i, φ (f (Sum.inl l)) = ∏ k, xs k :=
    prod_erase_eq_prod_equiv i σ (fun l => φ (f (Sum.inl l)))
  obtain ⟨γ, cu, hg⟩ := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties.unitMulMonomialOfVanishingLocusInParameters.{v} S hS xs ⟨c, t, hrsp⟩ mb hmb (hprod ▸ hP)
  obtain ⟨u, hu⟩ := hφ (cu : S)
  have hunit : IsUnit u := isUnit_of_isUnit_map_of_ker_eq_span φ hφ (hf _) hker (by rw [hu]; exact cu.isUnit)
  let γ' : Fin r → ℕ := fun l => if h : l = i then 0 else γ (σ.symm ⟨l, h⟩)
  refine ⟨γ', u, hunit, dif_pos rfl, ?_⟩
  rw [map_mul, hu, map_prod, hg]
  congr 1
  simp_rw [map_pow]
  rw [← Finset.prod_erase Finset.univ (a := i) (f := fun l => φ (f (Sum.inl l)) ^ γ' l) (by simp [γ'])]
  rw [prod_erase_eq_prod_equiv i σ]
  apply Finset.prod_congr rfl
  intro k _
  have hk : (σ k).1 ≠ i := (σ k).2
  simp only [γ', xs, dif_neg hk]
  simp

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.RestrictResidueMap

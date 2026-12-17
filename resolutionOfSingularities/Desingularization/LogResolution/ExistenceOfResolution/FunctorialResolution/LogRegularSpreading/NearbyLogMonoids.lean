import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoids.MonoidRule
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.GenerizationDivisibility
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.GenerizationMap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.LogMonoidSpreading
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.NearbyLogMonoids
section

universe u

variable {A : Type u} [CommRing A] (g : A)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.exists_logMonoid_equiv_nearby [IsNoetherianRing A] {P : Ideal A} [P.IsPrime] (R0 : Type u) [CommRing R0] [Algebra A R0]
    [IsLocalization.AtPrime R0 P] (h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsLogRegularRing R0 (algebraMap A R0 g)) :
    ∃ s : A, s ∉ P ∧ ∀ (p : Ideal A) [p.IsPrime] (R1 : Type u) [CommRing R1] [Algebra A R1]
      [IsLocalization.AtPrime R1 p], P ≤ p → s ∉ p → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsLogRegularRing R1 (algebraMap A R1 g) →
        algebraMap A R1 g ≠ 0 → Nonempty (↥(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoids.divisorMonoid (algebraMap A R1 g)) ≃* ↥(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoids.divisorMonoid (algebraMap A R0 g))) := by
  obtain ⟨r, m, α, σ, β, σ', τ, n, hgen, hmσ, hnot, hrel⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.exists_logMonoid_spread g (P := P) R0 h0
  obtain ⟨s2, hs2, ht⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.exists_avoiding_minimalPrimes g P
  refine ⟨(∏ i, σ i * σ' i * τ i) * s2, ?_, ?_⟩
  · exact P.primeCompl.mul_mem (Submonoid.prod_mem _ fun i _ =>
      P.primeCompl.mul_mem (P.primeCompl.mul_mem (hnot i).1 (hnot i).2.1) (hnot i).2.2) hs2
  intro p _ R1 _ _ _ hPp hs hlog1 hg1
  have : IsDomain R1 := hlog1.1
  have : IsIntegrallyClosed R1 := hlog1.2.1
  have : IsNoetherianRing R1 := IsLocalization.isNoetherianRing p.primeCompl R1 inferInstance
  have mem_s : ∀ x, x ∣ (∏ i, σ i * σ' i * τ i) * s2 → x ∈ p → (∏ i, σ i * σ' i * τ i) * s2 ∈ p :=
    fun x ⟨c, hc⟩ hx => hc ▸ p.mul_mem_right c hx
  have hfac : ∀ i, σ i ∉ p ∧ σ' i ∉ p ∧ τ i ∉ p := by
    intro i
    have hd : σ i * σ' i * τ i ∣ (∏ j, σ j * σ' j * τ j) * s2 :=
      Dvd.dvd.mul_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) s2
    refine ⟨fun hm => hs (mem_s _ ((dvd_mul_of_dvd_left (dvd_mul_right _ _) _).trans hd) hm),
      fun hm => hs (mem_s _ ((dvd_mul_of_dvd_left (dvd_mul_left _ _) _).trans hd) hm),
      fun hm => hs (mem_s _ ((dvd_mul_left _ _).trans hd) hm)⟩
  have hmin : ∀ Q ∈ (Ideal.span {g}).minimalPrimes, Q ≤ p → Q ≤ P := by
    intro Q hQ hQp
    by_contra hQP
    obtain ⟨t, htQ, hts⟩ := ht Q hQ hQP
    exact hs (mem_s t (dvd_mul_of_dvd_right hts _) (hQp htQ))
  obtain ⟨m', hm'L, hφ⟩ : ∃ m' : Fin r → R1, (∀ i, m' i ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.logMonoid (algebraMap A R1 g)) ∧
      ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.generizationMap R0 R1 hPp (m' i) = m i := by
    refine ⟨fun i => IsLocalization.mk' R1 (α i) (⟨σ i, (hfac i).1⟩ : p.primeCompl), fun i => ?_, fun i => ?_⟩
    · refine ⟨n i, IsLocalization.mk' R1 (β i) (⟨σ' i, (hfac i).2.1⟩ : p.primeCompl), ?_⟩
      rw [← IsLocalization.mk'_mul, eq_comm, IsLocalization.mk'_eq_iff_eq_mul]
      have hu : IsUnit (algebraMap A R1 (τ i)) :=
        IsLocalization.map_units R1 (⟨τ i, (hfac i).2.2⟩ : p.primeCompl)
      have hrel' := congrArg (algebraMap A R1) (hrel i)
      simp only [Submonoid.coe_mul, map_mul, map_pow] at hrel' ⊢
      apply hu.mul_left_cancel
      linear_combination hrel'
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.generizationMap_mk', eq_comm, IsLocalization.eq_mk'_iff_mul_eq]
      exact hmσ i
  have hφg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.generizationMap R0 R1 hPp (algebraMap A R1 g) = algebraMap A R0 g := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.generizationMap_algebraMap R0 R1 hPp g
  let F : ↥(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoids.divisorMonoid (algebraMap A R1 g)) →* ↥(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoids.divisorMonoid (algebraMap A R0 g)) :=
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.associatesMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.generizationMap R0 R1 hPp)).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoids.divisorMonoid (algebraMap A R1 g)).subtype).codRestrict _ (by
      rintro ⟨_, a, ha, rfl⟩
      refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.generizationMap R0 R1 hPp a, ?_, rfl⟩
      rw [← hφg]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.map_mem_logMonoid _ ha)
  refine ⟨MulEquiv.ofBijective F ⟨?_, ?_⟩⟩
  · rintro ⟨_, a1, ha1, rfl⟩ ⟨_, a2, ha2, rfl⟩ heq
    have heq' : Associates.mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.generizationMap R0 R1 hPp a1) = Associates.mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.generizationMap R0 R1 hPp a2) :=
      congrArg Subtype.val heq
    rw [Associates.mk_eq_mk_iff_associated] at heq'
    apply Subtype.ext
    show Associates.mk a1 = Associates.mk a2
    rw [Associates.mk_eq_mk_iff_associated]
    exact associated_of_dvd_dvd (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.dvd_of_generizationMap_dvd g R0 R1 hPp hg1 hmin ha1 heq'.dvd)
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.dvd_of_generizationMap_dvd g R0 R1 hPp hg1 hmin ha2 heq'.symm.dvd)
  · rintro ⟨_, a0, ha0, rfl⟩
    obtain ⟨k, v, hv⟩ := hgen a0 ha0
    let c : Fin r → ↥(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoids.divisorMonoid (algebraMap A R1 g)) := fun i => ⟨Associates.mk (m' i), m' i, hm'L i, rfl⟩
    refine ⟨∏ i, c i ^ k i, ?_⟩
    have hFc : ∀ i, ((F (c i)) : Associates R0) = Associates.mk (m i) := fun i => by
      show Associates.mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.generizationMap R0 R1 hPp (m' i)) = _
      rw [hφ i]
    apply Subtype.ext
    rw [map_prod]
    simp only [map_pow, Submonoid.coe_finsetProd, SubmonoidClass.coe_pow, hFc]
    rw [hv, Associates.mk_eq_mk_iff_associated.mpr (associated_unit_mul_left _ _ v.isUnit)]
    simp only [← Associates.mkMonoidHom_apply, map_prod, map_pow]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.NearbyLogMonoids

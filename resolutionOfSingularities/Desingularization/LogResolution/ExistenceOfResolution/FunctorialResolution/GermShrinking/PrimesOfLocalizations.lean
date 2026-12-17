import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.PrimesOfLocalizations
section

variable {R : Type*} [CommRing R]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.exists_mul_mem_of_algebraMap_mem_map (P : Ideal R) [P.IsPrime] (I : Ideal R) (a : R)
    (ha : algebraMap R (Localization.AtPrime P) a ∈ I.map (algebraMap R (Localization.AtPrime P))) :
    ∃ s, s ∉ P ∧ s * a ∈ I := by
  obtain ⟨⟨x, s⟩, hx⟩ := (IsLocalization.mem_map_algebraMap_iff P.primeCompl _).1 ha
  rw [← map_mul] at hx
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists P.primeCompl _).1 hx
  refine ⟨c * s, P.primeCompl.mul_mem c.2 s.2, ?_⟩
  have e : (c : R) * s * a = c * x := by rw [← hc]; ring
  rw [e]
  exact I.mul_mem_left _ x.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.map_le_of_map_atPrime_le [IsNoetherianRing R] (P : Ideal R) [P.IsPrime] (I J : Ideal R)
    (hIJ : I.map (algebraMap R (Localization.AtPrime P)) ≤ J.map (algebraMap R (Localization.AtPrime P))) :
    ∃ h, h ∉ P ∧ ∀ {R' : Type*} [CommRing R'] (f : R →+* R'), IsUnit (f h) → I.map f ≤ J.map f := by
  classical
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian I : I.FG)
  have key : ∀ a ∈ G, ∃ s, s ∉ P ∧ s * a ∈ J := by
    intro a ha
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.exists_mul_mem_of_algebraMap_mem_map P J a
    apply hIJ
    apply Ideal.mem_map_of_mem
    rw [← hG]
    exact Submodule.subset_span ha
  choose! s hsP hsJ using key
  refine ⟨∏ a ∈ G, s a, ?_, ?_⟩
  · intro hmem
    have hc : (∏ a ∈ G, s a) ∈ P.primeCompl := P.primeCompl.prod_mem (fun a ha => hsP a ha)
    exact hc hmem
  · intro R' _ f hu
    rw [← hG, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨c, hc⟩ : s a ∣ ∏ a ∈ G, s a := Finset.dvd_prod_of_mem _ ha
    have h1 : f (∏ a ∈ G, s a) * f a ∈ J.map f := by
      rw [← map_mul, hc, mul_comm (s a) c, mul_assoc]
      exact Ideal.mem_map_of_mem _ (J.mul_mem_left _ (hsJ a ha))
    exact (Ideal.unit_mul_mem_iff_mem _ hu).1 h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.map_eq_of_map_atPrime_eq [IsNoetherianRing R] (P : Ideal R) [P.IsPrime] (I J : Ideal R)
    (hIJ : I.map (algebraMap R (Localization.AtPrime P)) = J.map (algebraMap R (Localization.AtPrime P))) :
    ∃ h, h ∉ P ∧ ∀ {R' : Type*} [CommRing R'] (f : R →+* R'), IsUnit (f h) → I.map f = J.map f := by
  obtain ⟨h1, h1P, H1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.map_le_of_map_atPrime_le P I J hIJ.le
  obtain ⟨h2, h2P, H2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.map_le_of_map_atPrime_le P J I hIJ.ge
  refine ⟨h1 * h2, fun hm => (Ideal.IsPrime.mem_or_mem inferInstance hm).elim h1P h2P, ?_⟩
  intro R' _ f hu
  rw [map_mul] at hu
  exact le_antisymm (H1 f (isUnit_of_mul_isUnit_left hu)) (H2 f (isUnit_of_mul_isUnit_right hu))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.isPrime_map_away_of_isPrime_atPrime [IsNoetherianRing R] (P : Ideal R) [P.IsPrime] (I : Ideal R)
    (hI : (I.map (algebraMap R (Localization.AtPrime P))).IsPrime) :
    ∃ h, h ∉ P ∧ ∀ g : R, h ∣ g → g ∉ P → ∀ (R' : Type*) [CommRing R'] [Algebra R R']
      [IsLocalization.Away g R'], (I.map (algebraMap R R')).IsPrime := by
  set K := I.map (algebraMap R (Localization.AtPrime P))
  set Q := K.comap (algebraMap R (Localization.AtPrime P))
  have hQ : Q.IsPrime := Ideal.comap_isPrime _ _
  have hQP : Q ≤ P := by
    intro x hx
    by_contra hxP
    have hu : IsUnit (algebraMap R (Localization.AtPrime P) x) :=
      IsLocalization.map_units (Localization.AtPrime P) (⟨x, hxP⟩ : P.primeCompl)
    exact hI.ne_top (Ideal.eq_top_of_isUnit_mem _ hx hu)
  obtain ⟨h, hP, H⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.map_le_of_map_atPrime_le P Q I (Ideal.map_comap_le)
  refine ⟨h, hP, ?_⟩
  intro g hg gP R' _ _ _
  have hu : IsUnit (algebraMap R R' h) :=
    isUnit_of_dvd_unit (map_dvd _ hg) (IsLocalization.Away.algebraMap_isUnit g)
  have heq : I.map (algebraMap R R') = Q.map (algebraMap R R') :=
    le_antisymm (Ideal.map_mono Ideal.le_comap_map) (H _ hu)
  rw [heq]
  apply IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers g) R' Q hQ
  rw [Set.disjoint_left]
  rintro _ ⟨k, rfl⟩ hk
  exact gP (hQP (hQ.mem_of_pow_mem k hk))

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.PrimesOfLocalizations

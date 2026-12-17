import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.ColonIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.GenerizationMap
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.GenerizationDivisibility
section

universe u

variable {A : Type u} [CommRing A] (g : A)
  {P p : Ideal A} [P.IsPrime] [p.IsPrime] (R0 R1 : Type u) [CommRing R0] [CommRing R1]
  [Algebra A R0] [Algebra A R1] [IsLocalization.AtPrime R0 P] [IsLocalization.AtPrime R1 p] (h : P ≤ p)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.dvd_of_generizationMap_dvd [IsDomain R1] [IsIntegrallyClosed R1] [IsNoetherianRing R1]
    (hg : algebraMap A R1 g ≠ 0)
    (hmin : ∀ Q ∈ (Ideal.span {g}).minimalPrimes, Q ≤ p → Q ≤ P)
    {a a' : R1} (ha' : a' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.logMonoid (algebraMap A R1 g)) (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.generizationMap R0 R1 h a' ∣ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.generizationMap R0 R1 h a) : a' ∣ a := by
  by_contra hna
  obtain ⟨y, hy, hcol, hq⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.exists_colonIdeal_isPrime hna
  have := hq
  obtain ⟨n, hn⟩ := ha'
  have ha0 : a' ≠ 0 := by
    rintro rfl
    exact pow_ne_zero n hg (zero_dvd_iff.mp hn)
  have ha'q : a' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.colonIdeal a' y := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.mem_colonIdeal.mpr (dvd_mul_right a' y)
  have hgq : algebraMap A R1 g ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.colonIdeal a' y := by
    apply hq.mem_of_pow_mem n
    obtain ⟨c, hc⟩ := hn
    rw [hc]
    exact Ideal.mul_mem_right c _ ha'q
  set Q := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.colonIdeal a' y).comap (algebraMap A R1) with hQdef
  have hQp : Q ≤ p := by
    intro t ht
    by_contra htp
    exact hq.ne_top (Ideal.eq_top_of_isUnit_mem _ ht
      (IsLocalization.map_units R1 (⟨t, htp⟩ : p.primeCompl)))
  have hQmin : Q ∈ (Ideal.span {g}).minimalPrimes := by
    refine ⟨⟨Ideal.comap_isPrime _ _, (Ideal.span_singleton_le_iff_mem _).mpr hgq⟩, ?_⟩
    rintro Q' ⟨hQ'p, hQ'g⟩ hQ'Q
    have hdisj : Disjoint (p.primeCompl : Set A) Q' :=
      Set.disjoint_left.mpr fun t ht htQ => ht (hQp (hQ'Q htQ))
    have := IsLocalization.isPrime_of_isPrime_disjoint p.primeCompl R1 Q' hQ'p hdisj
    have hcomap : (Q'.map (algebraMap A R1)).comap (algebraMap A R1) = Q' :=
      IsLocalization.under_map_of_isPrime_disjoint p.primeCompl R1 hQ'p hdisj
    have hle : Q'.map (algebraMap A R1) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.colonIdeal a' y := Ideal.map_le_iff_le_comap.mpr hQ'Q
    have hne : Q'.map (algebraMap A R1) ≠ ⊥ := by
      intro hb
      apply hg
      have : algebraMap A R1 g ∈ Q'.map (algebraMap A R1) :=
        Ideal.mem_map_of_mem _ (hQ'g (Ideal.mem_span_singleton_self g))
      rwa [hb, Ideal.mem_bot] at this
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.colonIdeal_le_of_isPrime ha0 hy (Q'.map (algebraMap A R1)) hne hle
    intro t ht
    rw [← hcomap]
    exact this ht
  have hQP : Q ≤ P := hmin Q hQmin hQp
  obtain ⟨w, hw⟩ := hd
  obtain ⟨⟨ω, ρ⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl w
  dsimp only at hw
  have key : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.generizationMap R0 R1 h (a * algebraMap A R1 ρ - a' * algebraMap A R1 ω) = 0 := by
    rw [map_sub, map_mul, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.generizationMap_algebraMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.generizationMap_algebraMap, hw, mul_assoc,
      IsLocalization.mk'_spec, sub_self]
  obtain ⟨τ, hτ, hτu⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.exists_mul_eq_zero_of_generizationMap_eq_zero R0 R1 h key
  have hmem : algebraMap A R1 (τ * ρ) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.colonIdeal a' a := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.mem_colonIdeal]
    refine ⟨algebraMap A R1 τ * algebraMap A R1 ω, ?_⟩
    rw [map_mul]
    linear_combination hτu
  have : τ * ρ ∈ Q := hcol hmem
  rcases (Ideal.IsPrime.mem_or_mem inferInstance (hQP this)) with h1 | h1
  · exact hτ h1
  · exact ρ.2 h1

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.GenerizationDivisibility

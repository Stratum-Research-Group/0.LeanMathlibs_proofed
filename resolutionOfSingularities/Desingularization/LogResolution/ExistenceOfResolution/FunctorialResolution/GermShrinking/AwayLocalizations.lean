import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.PrimesOfLocalizations
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.AwayLocalizations
section

variable {R : Type*} [CommRing R]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.exists_mul_pow_mem_of_primes (P : Ideal R) [P.IsPrime] (K : Ideal R) (a : R)
    (H : ∀ q : Ideal R, q.IsPrime → q ≤ P → K ≤ q → a ∈ q) : ∃ s, s ∉ P ∧ ∃ N : ℕ, s * a ^ N ∈ K := by
  by_contra hne
  push_neg at hne
  have hdis : Disjoint (K : Set R) (P.primeCompl ⊔ Submonoid.powers a : Submonoid R) := by
    rw [Set.disjoint_left]
    intro x hxK hxM
    obtain ⟨y, hy, z, ⟨N, rfl⟩, rfl⟩ := Submonoid.mem_sup.1 hxM
    exact hne y (Ideal.mem_primeCompl_iff.1 hy) N hxK
  obtain ⟨q, hq, hKq, hqd⟩ := Ideal.exists_le_prime_disjoint (I := K) _ hdis
  have hqP : q ≤ P := by
    intro x hx
    by_contra hxP
    exact Set.disjoint_left.1 hqd hx (Submonoid.mem_sup_left (show x ∈ P.primeCompl from hxP))
  exact Set.disjoint_left.1 hqd (H q hq hqP hKq) (Submonoid.mem_sup_right (Submonoid.mem_powers a))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.exists_spread_prime_iff [IsNoetherianRing R] (P : Ideal R) [P.IsPrime] (I : Ideal R) (j : R)
    (hP : ∀ q : Ideal R, q.IsPrime → q ≤ P → (I ≤ q ↔ j ∈ q)) :
    ∃ h, h ∉ P ∧ ∀ q : Ideal R, q.IsPrime → h ∉ q → (I ≤ q ↔ j ∈ q) := by
  classical
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian I : I.FG)
  obtain ⟨s0, hs0P, N0, hs0⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.exists_mul_pow_mem_of_primes P I j (fun q hq hqP hIq => (hP q hq hqP).1 hIq)
  have key : ∀ a ∈ G, ∃ s, s ∉ P ∧ ∃ N : ℕ, s * a ^ N ∈ Ideal.span {j} := by
    intro a ha
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.exists_mul_pow_mem_of_primes P _ a
    intro q hq hqP hjq
    have hj : j ∈ q := hjq (Ideal.mem_span_singleton_self j)
    have haI : a ∈ I := by rw [← hG]; exact Submodule.subset_span ha
    exact (hP q hq hqP).2 hj haI
  choose! s hsP N hsN using key
  refine ⟨s0 * ∏ a ∈ G, s a, ?_, ?_⟩
  · intro hm
    rcases Ideal.IsPrime.mem_or_mem inferInstance hm with h | h
    · exact hs0P h
    · exact (P.primeCompl.prod_mem (fun a ha => hsP a ha)) h
  · intro q hq hhq
    have hs0q : s0 ∉ q := fun h => hhq (q.mul_mem_right _ h)
    have hsq : ∀ a ∈ G, s a ∉ q := by
      intro a ha h
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem s ha
      apply hhq
      apply q.mul_mem_left s0
      rw [hc]; exact q.mul_mem_right c h
    constructor
    · intro hIq
      have h1 := hIq hs0
      exact hq.mem_of_pow_mem N0 ((hq.mem_or_mem h1).resolve_left hs0q)
    · intro hj
      rw [← hG]
      show Submodule.span R (G : Set R) ≤ q
      rw [Submodule.span_le]
      intro a ha
      have h1 := (Ideal.span_singleton_le_iff_mem q).2 hj (hsN a ha)
      exact hq.mem_of_pow_mem (N a) ((hq.mem_or_mem h1).resolve_left (hsq a ha))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.exists_away_to_atPrime (P : Ideal R) [P.IsPrime] (g : R) (gP : g ∉ P) (R' : Type*) [CommRing R'] [Algebra R R']
    [IsLocalization.Away g R'] :
    ∃ ψ : R' →+* Localization.AtPrime P, ∀ x, ψ (algebraMap R R' x) = algebraMap R _ x := by
  have hg : ∀ y : Submonoid.powers g, IsUnit (algebraMap R (Localization.AtPrime P) y) := by
    rintro ⟨y, k, rfl⟩
    exact IsLocalization.map_units (Localization.AtPrime P)
      (⟨g ^ k, fun hm => gP (Ideal.IsPrime.mem_of_pow_mem inferInstance k hm)⟩ : P.primeCompl)
  exact ⟨IsLocalization.lift hg, fun x => IsLocalization.lift_eq hg x⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.prime_away_of_prime_atPrime [IsNoetherianRing R] (P : Ideal R) [P.IsPrime] (x : R)
    (hx : Prime (algebraMap R (Localization.AtPrime P) x)) :
    ∃ h, h ∉ P ∧ ∀ g : R, h ∣ g → g ∉ P → ∀ (R' : Type*) [CommRing R'] [Algebra R R']
      [IsLocalization.Away g R'], Prime (algebraMap R R' x) := by
  have hI : ((Ideal.span {x}).map (algebraMap R (Localization.AtPrime P))).IsPrime := by
    rw [Ideal.map_span, Set.image_singleton]
    exact (Ideal.span_singleton_prime hx.ne_zero).2 hx
  obtain ⟨h, hP, H⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.isPrime_map_away_of_isPrime_atPrime P _ hI
  refine ⟨h, hP, fun g hg gP R' _ _ _ => ?_⟩
  have hp := H g hg gP R'
  rw [Ideal.map_span, Set.image_singleton] at hp
  refine (Ideal.span_singleton_prime ?_).1 hp
  intro h0
  obtain ⟨ψ, hψ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.exists_away_to_atPrime P g gP R'
  apply hx.ne_zero
  rw [← hψ, h0, map_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.not_dvd_away_of_not_dvd_atPrime (P : Ideal R) [P.IsPrime] (g : R) (gP : g ∉ P) (R' : Type*) [CommRing R'] [Algebra R R']
    [IsLocalization.Away g R'] (x y : R)
    (hxy : ¬ algebraMap R (Localization.AtPrime P) x ∣ algebraMap R (Localization.AtPrime P) y) :
    ¬ algebraMap R R' x ∣ algebraMap R R' y := by
  obtain ⟨ψ, hψ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.exists_away_to_atPrime P g gP R'
  intro hd
  apply hxy
  rw [← hψ, ← hψ]
  exact map_dvd ψ hd

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.isLocalization_away_quotient {S S' : Type*} [CommRing S] [CommRing S'] (h F : S) (φ : S →+* S')
    (hφ : @IsLocalization.Away _ _ h S' _ φ.toAlgebra) (F' : S') (hF : F' = φ F)
    (φq : S ⧸ Ideal.span {F} →+* S' ⧸ Ideal.span {F'})
    (hq : φq.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp φ) :
    @IsLocalization.Away _ _ (Ideal.Quotient.mk (Ideal.span {F}) h) _ _ φq.toAlgebra := by
  subst hF
  letI := φ.toAlgebra
  letI := φq.toAlgebra
  have := IsLocalization.of_surjective (M := Submonoid.powers h) (S := S')
    (Ideal.Quotient.mk (Ideal.span {F})) Ideal.Quotient.mk_surjective
    (Ideal.Quotient.mk (Ideal.span {φ F})) Ideal.Quotient.mk_surjective hq.symm ?_
  · rwa [Submonoid.map_powers] at this
  · rw [Ideal.mk_ker, Ideal.mk_ker, Ideal.map_span, Set.image_singleton]
    exact le_rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.AwayLocalizations

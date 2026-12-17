import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.Domains
universe u

section

open SetLike

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.exists_homogeneous_mem_minimalPrime_not_mem {A : Type*} [CommRing A] (𝒜 : ℤ → AddSubgroup A) [GradedRing 𝒜]
    (Q : Ideal A) {P : Ideal A} (hP : P ∈ minimalPrimes A) (hPQ : ¬ P ≤ Q) :
    ∃ l : ℤ, ∃ s ∈ 𝒜 l, s ∈ P ∧ s ∉ Q := by
  classical
  have hPp : P.IsPrime := hP.1.1
  have hc : (P.homogeneousCore 𝒜).toIdeal.IsPrime := hPp.homogeneousCore
  have heq : P ≤ (P.homogeneousCore 𝒜).toIdeal :=
    hP.2 ⟨hc, bot_le⟩ (Ideal.toIdeal_homogeneousCore_le 𝒜 P)
  by_contra hne
  push Not at hne
  apply hPQ
  refine heq.trans ?_
  show Ideal.homogeneousCore' 𝒜 P ≤ Q
  refine Ideal.span_le.2 ?_
  rintro _ ⟨⟨x, ⟨l, hx⟩⟩, hxP, rfl⟩
  exact hne l x hx hxP

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.exists_homogeneous_not_mem_annihilating_zero_divisors {A : Type*} [CommRing A] [IsNoetherianRing A] [IsReduced A] (𝒜 : ℤ → AddSubgroup A)
    (hI : DirectSum.IsInternal 𝒜) [SetLike.GradedMonoid 𝒜] (Q : Ideal A) [hQp : Q.IsPrime]
    (hQ : ∀ a b : A, a * b = 0 → ∃ t ∉ Q, t * a = 0 ∨ t * b = 0) :
    ∃ l : ℤ, ∃ s ∈ 𝒜 l, s ∉ Q ∧ ∀ a b : A, a * b = 0 → s * a = 0 ∨ s * b = 0 := by
  classical
  let _ : DirectSum.Decomposition 𝒜 := hI.chooseDecomposition
  let _ : GradedRing 𝒜 := {}
  have key : ∀ P : Ideal A, ∃ l : ℤ, ∃ s ∈ 𝒜 l, (P ∈ minimalPrimes A → ¬ P ≤ Q → s ∈ P) ∧ s ∉ Q := by
    intro P
    by_cases h : P ∈ minimalPrimes A ∧ ¬ P ≤ Q
    · obtain ⟨l, s, hs, hsP, hsQ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.exists_homogeneous_mem_minimalPrime_not_mem 𝒜 Q h.1 h.2
      exact ⟨l, s, hs, fun _ _ => hsP, hsQ⟩
    · refine ⟨0, 1, SetLike.GradedOne.one_mem, fun h1 h2 => absurd ⟨h1, h2⟩ h, ?_⟩
      exact fun h1 => hQp.ne_top ((Ideal.eq_top_iff_one Q).2 h1)
  choose d g hg hgP hgQ using key
  let F : Finset (Ideal A) := (minimalPrimes.finite_of_isNoetherianRing A).toFinset
  refine ⟨∑ P ∈ F, d P, ∏ P ∈ F, g P, SetLike.prod_mem_graded 𝒜 d g (fun P _ => hg P), ?_, ?_⟩
  · have : ∏ P ∈ F, g P ∈ Q.primeCompl := Submonoid.prod_mem _ (fun P _ => hgQ P)
    exact this
  · intro a b hab
    have hsP : ∀ P ∈ minimalPrimes A, ¬ P ≤ Q → ∏ P ∈ F, g P ∈ P := by
      intro P hP hPQ
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem g ((Set.Finite.mem_toFinset _).2 hP)
      rw [hc]
      exact Ideal.mul_mem_right _ _ (hgP P hP hPQ)
    have main : ∀ x : A, (∃ t ∉ Q, t * x = 0) → (∏ P ∈ F, g P) * x = 0 := by
      rintro x ⟨t, htQ, htx⟩
      have hmem : (∏ P ∈ F, g P) * x ∈ sInf (minimalPrimes A) := by
        refine Ideal.mem_sInf.2 (fun {P} hP => ?_)
        by_cases hPQ : P ≤ Q
        · have hPp : P.IsPrime := hP.1.1
          have htP : t ∉ P := fun h => htQ (hPQ h)
          have : t * x ∈ P := by rw [htx]; exact P.zero_mem
          exact Ideal.mul_mem_left _ _ ((hPp.mem_or_mem this).resolve_left htP)
        · exact Ideal.mul_mem_right _ _ (hsP P hP hPQ)
      have h2 : (∏ P ∈ F, g P) * x ∈ (⊥ : Ideal A).radical := by
        rw [← Ideal.sInf_minimalPrimes]; exact hmem
      obtain ⟨n, hn⟩ := h2
      exact IsReduced.eq_zero _ ⟨n, (Ideal.mem_bot).1 hn⟩
    obtain ⟨t, htQ, ht | ht⟩ := hQ a b hab
    · exact Or.inl (main a ⟨t, htQ, ht⟩)
    · exact Or.inr (main b ⟨t, htQ, ht⟩)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.isDomain_of_isLocalization_away {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] (s : A)
    [IsLocalization.Away s B] (hs : ¬ IsNilpotent s)
    (h : ∀ a b : A, a * b = 0 → s * a = 0 ∨ s * b = 0) : IsDomain B := by
  have hnt : Nontrivial B := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    have h1 : algebraMap A B 1 = 0 := Subsingleton.elim _ _
    obtain ⟨⟨_, n, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers s) B 1).1 h1
    exact hs ⟨n, by simpa using hm⟩
  have hnz : NoZeroDivisors B := by
    refine ⟨fun {x y} hxy => ?_⟩
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers s) x
    obtain ⟨⟨b, ⟨_, m, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers s) y
    rw [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_zero_iff] at hxy
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := hxy
    have hk' : (s ^ k * a) * b = 0 := by simpa [mul_assoc] using hk
    rcases h _ _ hk' with h1 | h1
    · left
      rw [IsLocalization.mk'_eq_zero_iff]
      exact ⟨⟨s ^ (k + 1), k + 1, rfl⟩, by simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using h1⟩
    · right
      rw [IsLocalization.mk'_eq_zero_iff]
      exact ⟨⟨s, 1, pow_one s⟩, h1⟩
  exact NoZeroDivisors.to_isDomain B

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.Domains

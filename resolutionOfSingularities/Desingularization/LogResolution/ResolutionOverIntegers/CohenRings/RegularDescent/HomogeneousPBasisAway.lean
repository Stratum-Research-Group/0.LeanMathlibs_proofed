import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.GradedPBasisConductor
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace HomogeneousChartData
namespace HomogeneousPBasis

open DirectSum

section

variable (p : ℕ) [hp : Fact p.Prime] {C : Type*} [CommRing C] [CharP C p] {D : ℕ} (t : Fin D → C)

theorem exists_notMem_mem_conductor (hF : (frobenius C p).Finite) (P : Ideal C) [P.IsPrime]
    (hP : NilpotentLifting.IsPBasis p (fun i => algebraMap C (Localization.AtPrime P) (t i))) : ∃ s ∉ P, s ∈ conductor p t := by
  classical
  obtain ⟨G, hG⟩ := CompletedCoordinateChart.PBasisLocalization.exists_finset_sum_pow_mul_of_frobenius_finite p hF
  set L := Localization.AtPrime P
  have key : ∀ g : C, ∃ s, s ∉ P ∧ s ∈ conductorAt p t g := by
    intro g
    obtain ⟨c, hc, -⟩ := (isPBasis_iff_existsUnique_pBasisSum p _).1 hP (algebraMap C L g)
    obtain ⟨⟨b, hb⟩, hint⟩ := IsLocalization.exist_integer_multiples_of_finite (M := P.primeCompl) (S := L) c
    choose u hu using hint
    have e1 : (fun a => algebraMap C L (u a)) = algebraMap C L b • c := by
      funext a; rw [hu a]; simp [Algebra.smul_def]
    have h2 : algebraMap C L (b ^ p * g - pBasisSum p t u) = 0 := by
      rw [map_sub, ← pBasisSum_map, e1, pBasisSum_smul, map_mul, map_pow, ← hc, sub_self]
    obtain ⟨⟨m, hm⟩, hm0⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl L _).1 h2
    have hm1 : m * (b ^ p * g) = m * pBasisSum p t u := by
      have hm0' : m * (b ^ p * g - pBasisSum p t u) = 0 := hm0
      rw [mul_sub, sub_eq_zero] at hm0'; exact hm0'
    have hp1 : m ^ p = m ^ (p - 1) * m := by rw [← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le]
    refine ⟨m * b, fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim hm hb, m • u, ?_⟩
    rw [pBasisSum_smul]
    calc (m * b) ^ p * g = m ^ (p - 1) * (m * (b ^ p * g)) := by rw [mul_pow, hp1]; ring
      _ = m ^ (p - 1) * (m * pBasisSum p t u) := by rw [hm1]
      _ = m ^ p * pBasisSum p t u := by rw [hp1]; ring
  choose s hs using key
  refine ⟨∏ g ∈ G, s g, fun h => Submonoid.prod_mem P.primeCompl (fun g _ => (hs g).1) h, ?_⟩
  have hG' : ∀ g ∈ G, (∏ g ∈ G, s g) ∈ conductorAt p t g := by
    intro g hg
    rw [← Finset.mul_prod_erase G s hg]
    exact Ideal.mul_mem_right _ _ (hs g).2
  refine (Submodule.mem_iInf _).2 fun y => ?_
  obtain ⟨c, hc⟩ := hG y
  have hy : y ∈ imageMulPowSubmonoid p t (∏ g ∈ G, s g) := by
    rw [hc]
    refine AddSubmonoid.sum_mem _ fun g hg => ?_
    obtain ⟨u, hu⟩ := hG' g hg
    refine ⟨c g • u, ?_⟩
    rw [pBasisSum_smul, ← hu]; ring
  exact hy

theorem exists_notMem_mem_annihilator_pBasisKernel [IsNoetherianRing C] (P : Ideal C) [P.IsPrime]
    (hP : NilpotentLifting.IsPBasis p (fun i => algebraMap C (Localization.AtPrime P) (t i))) :
    ∃ v ∉ P, v ∈ (pBasisKernel p t).annihilator := by
  classical
  set L := Localization.AtPrime P
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian (pBasisKernel p t)
  have key : ∀ c : (Fin D → Fin p) → C, ∃ v, (c ∈ pBasisKernel p t → v ∉ P ∧ v • c = 0) := by
    intro c
    by_cases hc : c ∈ pBasisKernel p t
    · obtain ⟨c0, -, huniq⟩ := (isPBasis_iff_existsUnique_pBasisSum p _).1 hP 0
      have hc' : pBasisSum p t c = 0 := hc
      have h1 : (fun a => algebraMap C L (c a)) = c0 := huniq _ (by beta_reduce; rw [pBasisSum_map, hc', map_zero])
      have h2 : (0 : (Fin D → Fin p) → L) = c0 := huniq _ (pBasisSum_zero p _).symm
      have h3 : ∀ a, algebraMap C L (c a) = 0 := fun a => by
        have := congrFun (h1.trans h2.symm) a
        simpa using this
      choose v hv using fun a => (IsLocalization.map_eq_zero_iff P.primeCompl L (c a)).1 (h3 a)
      refine ⟨∏ a, (v a : C), fun _ => ⟨fun h => Submonoid.prod_mem P.primeCompl (fun a _ => (v a).2) h, ?_⟩⟩
      funext a
      show (∏ a', (v a' : C)) * c a = 0
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), mul_comm (v a : C), mul_assoc, hv a, mul_zero]
    · exact ⟨0, fun h => absurd h hc⟩
  choose vf hvf using key
  refine ⟨∏ c ∈ S, vf c, ?_, ?_⟩
  · intro h
    refine Submonoid.prod_mem P.primeCompl (fun c hc => ?_) h
    exact (hvf c (hS ▸ Submodule.subset_span hc)).1
  · rw [← hS, Submodule.mem_annihilator_span]
    rintro ⟨n, hn⟩
    have hn' : n ∈ S := hn
    have hk : n ∈ pBasisKernel p t := hS ▸ Submodule.subset_span hn
    show (∏ c ∈ S, vf c) • n = 0
    rw [← Finset.mul_prod_erase S vf hn', mul_comm, mul_smul, (hvf n hk).2, smul_zero]

end

theorem exists_homogeneous_isPBasisOfRing_away (p : ℕ) [Fact p.Prime] {C : Type u} [CommRing C] [CharP C p] [IsNoetherianRing C]
    (hF : (frobenius C p).Finite) {j : ℕ} {σ : Type*} [SetLike σ C] [AddSubgroupClass σ C]
    (𝒞 : (Fin j → ℤ) → σ) [GradedRing 𝒞] (P : Ideal C) [P.IsPrime] {D : ℕ} (t : Fin D → C)
    (w : Fin D → Fin j → ℤ) (ht : ∀ i, t i ∈ 𝒞 (w i))
    (hP : IsPBasisOfRing p (fun i => algebraMap C (Localization.AtPrime P) (t i))) :
    ∃ g : C, g ∉ P ∧ (∃ l, g ∈ 𝒞 l) ∧ IsPBasisOfRing p (fun i => algebraMap C (Localization.Away g) (t i)) := by
  classical
  obtain ⟨s, hsP, hs⟩ := exists_notMem_mem_conductor p t hF P hP
  obtain ⟨v, hvP, hv⟩ := exists_notMem_mem_annihilator_pBasisKernel p t P hP
  have hI : (conductor p t * (pBasisKernel p t).annihilator).IsHomogeneous 𝒞 :=
    (conductor_isHomogeneous p t 𝒞 w ht).mul (annihilator_pBasisKernel_isHomogeneous p t 𝒞 w ht)
  have hsv : s * v ∈ conductor p t * (pBasisKernel p t).annihilator := Ideal.mul_mem_mul hs hv
  have hsvP : s * v ∉ P := fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim hsP hvP
  obtain ⟨l, hl⟩ : ∃ l, (decompose 𝒞 (s * v) l : C) ∉ P := by
    by_contra hall
    push Not at hall
    apply hsvP
    rw [← sum_support_decompose 𝒞 (s * v)]
    exact Ideal.sum_mem _ fun l _ => hall l
  have hgI := Submodule.mem_inf.1 (Ideal.mul_le_inf (hI l hsv))
  exact ⟨_, hl, ⟨l, SetLike.coe_mem _⟩, isPBasis_away_of_mem_conductor_of_mem_annihilator p t _ hgI.1 hgI.2⟩

end HomogeneousPBasis
end HomogeneousChartData
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

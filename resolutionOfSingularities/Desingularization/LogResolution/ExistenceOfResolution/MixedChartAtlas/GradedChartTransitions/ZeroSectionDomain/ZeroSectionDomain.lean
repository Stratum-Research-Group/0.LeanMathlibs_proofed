import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRegularityDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionDomain.ZeroSectionDomain
section

universe u

section

open DirectSum

variable {O : Type*} [CommRing O]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionDomain.exists_not_mem_mul_eq_zero_of_isDomain_localization (K P : Ideal O) [K.IsPrime] [P.IsPrime] (hKP : K ≤ P)
    (hd : IsDomain (Localization.AtPrime P)) (x s : O) (hs : s ∉ K) (hsx : s * x = 0) :
    ∃ t ∉ P, t * x = 0 := by
  have h1 : algebraMap O (Localization.AtPrime P) s ≠ 0 := by
    intro h0
    obtain ⟨⟨t, ht⟩, h⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl _ s).1 h0
    have hts : t * s ∈ K := by rw [h]; exact K.zero_mem
    rcases Ideal.IsPrime.mem_or_mem ‹K.IsPrime› hts with h2 | h2
    · exact ht (hKP h2)
    · exact hs h2
  have h2 : algebraMap O (Localization.AtPrime P) x = 0 := by
    have := congrArg (algebraMap O (Localization.AtPrime P)) hsx
    rw [map_mul, map_zero] at this
    exact (mul_eq_zero.1 this).resolve_left h1
  obtain ⟨⟨t, ht⟩, h⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl _ x).1 h2
  exact ⟨t, ht, h⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionDomain.exists_not_mem_annihilates_of_fg (m : Ideal O) [m.IsPrime] (N : Ideal O) (hN : N.FG) :
    (∀ x ∈ N, ∃ t ∉ m, t * x = 0) → ∃ t ∉ m, ∀ x ∈ N, t * x = 0 := by
  induction N, hN using Submodule.fg_induction with
  | singleton x =>
    intro h
    obtain ⟨t, ht, htx⟩ := h x (Submodule.mem_span_singleton_self x)
    refine ⟨t, ht, fun y hy => ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [smul_eq_mul]
    linear_combination a * htx
  | sup N₁ N₂ _ _ ih₁ ih₂ =>
    intro h
    obtain ⟨t₁, ht₁, h₁⟩ := ih₁ fun x hx => h x (Submodule.mem_sup_left hx)
    obtain ⟨t₂, ht₂, h₂⟩ := ih₂ fun x hx => h x (Submodule.mem_sup_right hx)
    refine ⟨t₁ * t₂, fun hm => (Ideal.IsPrime.mem_or_mem ‹m.IsPrime› hm).elim ht₁ ht₂, fun x hx => ?_⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    linear_combination t₂ * h₁ y hy + t₁ * h₂ z hz

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionDomain.exists_annihilator_add_eq_one (K Q : Ideal O) (hQ : Q.FG)
    (H : ∀ m : Ideal O, m.IsMaximal → K ≤ m → ∀ x ∈ Q, ∃ t ∉ m, t * x = 0) :
    ∃ w k : O, (∀ x ∈ Q, w * x = 0) ∧ k ∈ K ∧ w + k = 1 := by
  have hJ : (Submodule.annihilator Q ⊔ K : Ideal O) = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal _ hne
    have hKm : K ≤ m := le_trans le_sup_right hJm
    obtain ⟨t, ht, htQ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionDomain.exists_not_mem_annihilates_of_fg m Q hQ (H m hm hKm)
    apply ht
    apply hJm
    apply Submodule.mem_sup_left
    rw [Submodule.mem_annihilator]
    intro n hn
    exact htQ n hn
  have h1 : (1 : O) ∈ (Submodule.annihilator Q ⊔ K : Ideal O) := by rw [hJ]; trivial
  obtain ⟨w, hw, k, hk, hwk⟩ := Submodule.mem_sup.1 h1
  refine ⟨w, k, fun x hx => ?_, hk, hwk⟩
  have := Submodule.mem_annihilator.1 hw x hx
  rwa [smul_eq_mul] at this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionDomain.isDomain_away_of_annihilates (Q : Ideal O) [hQ : Q.IsPrime] (g : O) (hg : g ∉ Q) (hgQ : ∀ x ∈ Q, g * x = 0) :
    IsDomain (Localization.Away g) := by
  have hd : Disjoint ((Submonoid.powers g : Submonoid O) : Set O) (Q : Set O) := by
    refine Set.disjoint_left.2 fun y hy hyQ => ?_
    obtain ⟨n, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.1 hy
    exact hg (hQ.mem_of_pow_mem n hyQ)
  have hp := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers g) (Localization.Away g) Q hQ hd
  have hb : Q.map (algebraMap O (Localization.Away g)) = ⊥ := by
    refine (Ideal.map_eq_bot_iff_le_ker _).2 fun x hx => ?_
    rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff (Submonoid.powers g)]
    exact ⟨⟨g, Submonoid.mem_powers g⟩, hgQ x hx⟩
  rw [hb] at hp
  exact IsDomain.of_bot_isPrime _

section
variable {l : ℕ} (𝒜 : (Fin l → ℤ) → AddSubgroup O) [GradedRing 𝒜]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionDomain.lexGrading : Lex (Fin l → ℤ) → AddSubgroup O := fun i => 𝒜 (ofLex i)

@[instance_reducible] def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionDomain.gradedRingOfDecidableEq {ι A σ : Type*} [AddMonoid ι] [Semiring A] [SetLike σ A] [AddSubmonoidClass σ A] (ℬ : ι → σ)
    (d₁ d₂ : DecidableEq ι) (h : @GradedRing ι A σ d₁ _ _ _ _ ℬ) : @GradedRing ι A σ d₂ _ _ _ _ ℬ :=
  (Subsingleton.elim d₁ d₂) ▸ h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionDomain.decompose_congr_decidableEq {ι A σ : Type*} [AddMonoid ι] [Semiring A] [SetLike σ A] [AddSubmonoidClass σ A]
    (ℬ : ι → σ) (d₁ d₂ : DecidableEq ι) (h : @GradedRing ι A σ d₁ _ _ _ _ ℬ) (x : A) (i : ι) :
    ((@decompose ι A σ d₁ _ _ _ ℬ h.toDecomposition x) i : A) =
      ((@decompose ι A σ d₂ _ _ _ ℬ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionDomain.gradedRingOfDecidableEq ℬ d₁ d₂ h).toDecomposition x) i : A) := by
  obtain rfl : d₁ = d₂ := Subsingleton.elim _ _
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionDomain.exists_homogeneous_prime_le (P : Ideal O) (hP : P.IsPrime) :
    ∃ Q : Ideal O, Q ≤ P ∧ Q.IsPrime ∧ ∀ x ∈ Q, ∀ d, (decompose 𝒜 x d : O) ∈ Q := by
  let _ : DecidableEq (Lex (Fin l → ℤ)) := LinearOrder.toDecidableEq
  let _ : @GradedRing _ _ _ LinearOrder.toDecidableEq _ _ _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionDomain.lexGrading 𝒜) := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionDomain.gradedRingOfDecidableEq (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionDomain.lexGrading 𝒜) _
    LinearOrder.toDecidableEq ‹GradedRing 𝒜›
  refine ⟨(P.homogeneousCore (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionDomain.lexGrading 𝒜)).toIdeal, Ideal.toIdeal_homogeneousCore_le _ _, hP.homogeneousCore, ?_⟩
  intro x hx d
  have := (P.homogeneousCore (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionDomain.lexGrading 𝒜)).isHomogeneous (toLex d) hx
  have e := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionDomain.decompose_congr_decidableEq (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionDomain.lexGrading 𝒜) _ LinearOrder.toDecidableEq
    ‹GradedRing 𝒜› x (toLex d)
  have e' : (decompose 𝒜 x d : O) = (decompose (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionDomain.lexGrading 𝒜) x (toLex d) : O) := e
  rw [e']
  exact this

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionDomain.decompose_mul_eq_zero_of_annihilates {l : ℕ} (𝒜 : (Fin l → ℤ) → AddSubgroup O) [GradedRing 𝒜] (Q : Ideal O)
    (hQh : ∀ x ∈ Q, ∀ d, (decompose 𝒜 x d : O) ∈ Q) (w : O) (hw : ∀ x ∈ Q, w * x = 0) :
    ∀ x ∈ Q, (decompose 𝒜 w 0 : O) * x = 0 := by
  classical
  intro x hx
  have hc : ∀ d, (decompose 𝒜 w 0 : O) * (decompose 𝒜 x d : O) = 0 := by
    intro d
    have h := coe_decompose_mul_add_of_right_mem 𝒜 (i := 0) (a := w) (decompose 𝒜 x d).2
    rw [hw _ (hQh x hx d), decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero] at h
    exact h.symm
  rw [← sum_support_decompose 𝒜 x, Finset.mul_sum]
  exact Finset.sum_eq_zero fun d _ => hc d

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionDomain.isDomain_zeroSection_of_surjective {l : ℕ} (O T : Type*) [CommRing O] [CommRing T] [IsNoetherianRing O] [IsDomain T]
    (𝒜 : (Fin l → ℤ) → AddSubgroup O) [GradedRing 𝒜] (e : O →+* T) (he : Function.Surjective e)
    (hker : ∀ x ∈ RingHom.ker e, ∀ w, (GradedRing.proj 𝒜 w x : O) ∈ RingHom.ker e)
    (hloc : ∀ (u : Ideal T) [u.IsPrime], IsDomain (Localization.AtPrime (u.comap e))) :
    ∃ g₀ ∈ 𝒜 0, e g₀ = 1 ∧ IsDomain (Localization.Away g₀) := by
  obtain ⟨K, hKdef⟩ : ∃ K : Ideal O, K = RingHom.ker e := ⟨_, rfl⟩
  have hKp : K.IsPrime := hKdef ▸ RingHom.ker_isPrime e
  have hKd : IsDomain (Localization.AtPrime K) := by subst hKdef; exact hloc ⊥
  have hmemK : ∀ x, x ∈ K ↔ e x = 0 := fun x => by rw [hKdef, RingHom.mem_ker]
  obtain ⟨Q, hQdef⟩ : ∃ Q : Ideal O, Q = RingHom.ker (algebraMap O (Localization.AtPrime K)) := ⟨_, rfl⟩
  have hQp : Q.IsPrime := hQdef ▸ RingHom.ker_isPrime _
  have hQk : ∀ x ∈ Q, ∃ s ∉ K, s * x = 0 := by
    intro x hx
    rw [hQdef, RingHom.mem_ker] at hx
    obtain ⟨⟨s, hs⟩, h⟩ := (IsLocalization.map_eq_zero_iff K.primeCompl _ x).1 hx
    exact ⟨s, hs, h⟩
  have hQK : Q ≤ K := by
    intro x hx
    obtain ⟨s, hs, h⟩ := hQk x hx
    rcases hKp.mem_or_mem (h ▸ K.zero_mem : s * x ∈ K) with h1 | h1
    · exact absurd h1 hs
    · exact h1
  obtain ⟨Q', hQ'Q, hQ'p, hQ'h⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionDomain.exists_homogeneous_prime_le 𝒜 Q hQp
  have hQQ' : Q ≤ Q' := by
    intro x hx
    obtain ⟨s, hs, h⟩ := hQk x hx
    rcases hQ'p.mem_or_mem (h ▸ Q'.zero_mem : s * x ∈ Q') with h1 | h1
    · exact absurd (hQK (hQ'Q h1)) hs
    · exact h1
  have hQh : ∀ x ∈ Q, ∀ d, (decompose 𝒜 x d : O) ∈ Q := fun x hx d => hQ'Q (hQ'h x (hQQ' hx) d)
  have H : ∀ m : Ideal O, m.IsMaximal → K ≤ m → ∀ x ∈ Q, ∃ t ∉ m, t * x = 0 := by
    intro m hm hKm x hx
    have hkm : RingHom.ker e ≤ m := hKdef ▸ hKm
    have : (m.map e).IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le he hkm
    have hPm : (m.map e).comap e = m := by
      rw [Ideal.comap_map_of_surjective e he]
      exact sup_eq_left.2 hkm
    have hKP : K ≤ (m.map e).comap e := by rw [hPm]; exact hKm
    obtain ⟨s, hs, hsx⟩ := hQk x hx
    obtain ⟨t, ht, htx⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionDomain.exists_not_mem_mul_eq_zero_of_isDomain_localization K ((m.map e).comap e) hKP (hloc (m.map e)) x s hs hsx
    exact ⟨t, by rwa [hPm] at ht, htx⟩
  obtain ⟨w, k, hw, hk, hwk⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionDomain.exists_annihilator_add_eq_one K Q (IsNoetherian.noetherian Q) H
  have he0 : e (decompose 𝒜 w 0 : O) = 1 := by
    have h1 : (decompose 𝒜 (1 : O) 0 : O) = 1 := decompose_of_mem_same 𝒜 SetLike.GradedOne.one_mem
    rw [← hwk, decompose_add, DirectSum.add_apply, AddSubgroup.coe_add] at h1
    have hk0 : e (decompose 𝒜 k 0 : O) = 0 := by
      have := hker k (by rw [← hKdef]; exact hk) 0
      rwa [GradedRing.proj_apply, RingHom.mem_ker] at this
    rw [eq_sub_of_add_eq h1, map_sub, hwk, map_one, hk0, sub_zero]
  refine ⟨(decompose 𝒜 w 0 : O), (decompose 𝒜 w 0).2, he0, ?_⟩
  have hg : (decompose 𝒜 w 0 : O) ∉ Q := by
    intro hQ
    have := (hmemK _).1 (hQK hQ)
    rw [he0] at this
    exact one_ne_zero this
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionDomain.isDomain_away_of_annihilates Q _ hg (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionDomain.decompose_mul_eq_zero_of_annihilates 𝒜 Q hQh w hw)

end

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionDomain.ZeroSectionDomain

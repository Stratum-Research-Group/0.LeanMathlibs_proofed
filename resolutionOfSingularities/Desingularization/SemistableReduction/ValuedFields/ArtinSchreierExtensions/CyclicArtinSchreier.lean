import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.LagrangeResolvent
namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.GaloisPGroup

theorem isCyclic_quotient {G Q : Type*} [Group G] [Group Q] [Finite G] {p : ℕ} [hpf : Fact p.Prime]
    (hPG : IsPGroup p G) (ρ : G →* Q) (hsurj : Function.Surjective ρ) (N : Subgroup G)
    (hN : IsCoatom N) (hker : ρ.ker = N) :
    ∃ τ : Q, orderOf τ = p ∧ ∀ σ : Q, ∃ n, n < p ∧ τ ^ n = σ := by
  haveI : Finite Q := Finite.of_surjective ρ hsurj
  obtain ⟨g, hg⟩ : ∃ g, g ∉ N := by
    by_contra h
    push Not at h
    exact hN.1 (eq_top_iff.mpr fun x _ => h x)
  have hρg : ρ g ≠ 1 := by
    intro h
    exact hg (hker ▸ (MonoidHom.mem_ker.mpr h))
  have hPQ : IsPGroup p Q := hPG.of_surjective ρ hsurj
  have hd : p ∣ orderOf (ρ g) := hPQ.dvd_orderOf hρg
  set τ := ρ g ^ (orderOf (ρ g) / p) with hτ
  have hτo : orderOf τ = p := orderOf_pow_orderOf_div (orderOf_pos _).ne' hd
  have hτ1 : τ ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hτo
    exact hpf.out.one_lt.ne hτo
  have hall : ∀ σ : Q, σ ∈ Subgroup.zpowers τ := by
    have hle : N ≤ (Subgroup.zpowers τ).comap ρ := hker ▸ MonoidHom.ker_le_comap ρ _
    have hne : N ≠ (Subgroup.zpowers τ).comap ρ := by
      intro h
      obtain ⟨g', hg'⟩ := hsurj τ
      have : g' ∈ N := by
        rw [h, Subgroup.mem_comap, hg']
        exact Subgroup.mem_zpowers τ
      rw [← hker, MonoidHom.mem_ker, hg'] at this
      exact hτ1 this
    have htop := hN.2 _ (lt_of_le_of_ne hle hne)
    intro σ
    obtain ⟨g'', rfl⟩ := hsurj σ
    have : g'' ∈ (Subgroup.zpowers τ).comap ρ := htop ▸ Subgroup.mem_top g''
    exact this
  refine ⟨τ, hτo, fun σ => ?_⟩
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (hall σ)
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hpf.out.pos
  have hnn : 0 ≤ i % (p : ℤ) := Int.emod_nonneg _ hp0.ne'
  refine ⟨(i % (p : ℤ)).toNat, ?_, ?_⟩
  · have := Int.emod_lt_of_pos i hp0
    omega
  · rw [← hi, ← zpow_natCast, Int.toNat_of_nonneg hnn, ← hτo, zpow_mod_orderOf]

theorem artinSchreier_sum {R : Type*} [CommRing R] (q : ℕ) (hq : (q : R) + 1 = 0) (g : ℕ → R)
    (hg : g (q + 1) = g 0) :
    ∑ i ∈ Finset.range (q + 1), (i : R) * g i - ∑ i ∈ Finset.range (q + 1), (i : R) * g (i + 1) =
      ∑ i ∈ Finset.range (q + 1), g i := by
  rw [Finset.sum_range_succ' (fun i => (i : R) * g i),
    Finset.sum_range_succ (fun i => (i : R) * g (i + 1)),
    Finset.sum_range_succ' g, hg]
  have h : ∑ i ∈ Finset.range q, ((i + 1 : ℕ) : R) * g (i + 1) =
      ∑ i ∈ Finset.range q, (i : R) * g (i + 1) + ∑ i ∈ Finset.range q, g (i + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring
  simp only [Nat.cast_zero, zero_mul, add_zero]
  linear_combination h - g 0 * hq

theorem artinSchreier_approx {F K : Type*} [Field F] [Field K] [Algebra F K] {p : ℕ} [hpf : Fact p.Prime]
    [CharP K p] (τ : K ≃ₐ[F] K) (hτ : τ ^ p = 1) (θ : K)
    (hsum : ∑ n ∈ Finset.range p, (τ ^ n) θ = 1) :
    ∃ y : K, τ y = y + 1 ∧ τ (y ^ p - y) = y ^ p - y := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hpf.out.pos; omega⟩
  have hqc : (q : K) + 1 = 0 := by
    have := CharP.cast_eq_zero K p
    rw [hq] at this
    push_cast at this
    exact this
  set g : ℕ → K := fun n => (τ ^ n) θ with hg
  have hgp : g (q + 1) = g 0 := by
    simp only [hg]
    rw [← hq, hτ, pow_zero]
  set S : K := ∑ i ∈ Finset.range p, (i : K) * g i with hS
  have hτS : τ S = ∑ i ∈ Finset.range p, (i : K) * g (i + 1) := by
    rw [hS, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_natCast]
    simp only [hg]
    rw [pow_succ', AlgEquiv.mul_apply]
  have hdiff : S - τ S = 1 := by
    have key := artinSchreier_sum q hqc g hgp
    rw [← hq] at key
    rw [hτS, hS, key]
    exact hsum
  refine ⟨-S, ?_, ?_⟩
  · rw [map_neg]
    linear_combination hdiff
  · have h1 : τ (-S) = -S + 1 := by
      rw [map_neg]
      linear_combination hdiff
    rw [map_sub, map_pow, h1, add_pow_char, one_pow]
    ring

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.GaloisPGroup

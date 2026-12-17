import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IntegralClosedness
namespace Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.PrimeLocalMembership
universe u

section

open AddMonoidAlgebra

section

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mem_of_pow_smul_mem_of_sum_eq_one {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (N : Submodule R M)
    {n : ℕ} (e a : Fin n → R) (h1 : ∑ i, a i * e i = 1) (z : M) (hz : ∀ i, ∃ m : ℕ, e i ^ m • z ∈ N) :
    z ∈ N := by
  classical
  choose m hm using hz
  let J : Ideal R := N.comap (LinearMap.toSpanSingleton R M z)
  have hJ : ∀ x, x ∈ J ↔ x • z ∈ N := fun x => by
    simp only [J, Submodule.mem_comap, LinearMap.toSpanSingleton_apply]
  have hsp : Ideal.span (Set.range e) = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← h1]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  have hpow : Ideal.span ((fun x => x ^ (∑ i, m i)) '' Set.range e) = ⊤ :=
    Ideal.span_pow_eq_top _ hsp _
  have hle : Ideal.span ((fun x => x ^ (∑ i, m i)) '' Set.range e) ≤ J := by
    rw [Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    show e i ^ (∑ i, m i) ∈ J
    rw [hJ]
    have hmi : m i ≤ ∑ i, m i :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)
    rw [← Nat.sub_add_cancel hmi, pow_add, mul_smul]
    exact N.smul_mem _ (hm i)
  have h1J : (1 : R) ∈ J := hle (hpow ▸ Submodule.mem_top)
  rw [hJ, one_smul] at h1J
  exact h1J

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_smul_mem_of_forall_prime {B L : Type*} [CommRing B] [CommRing L] [Algebra B L] {P : Ideal B}
    [hP : P.IsPrime] (T : Subalgebra B L) (N : Submodule T L) (a : L)
    (h : ∀ Q : Ideal T, Q.IsPrime → Q.comap (algebraMap B T) ≤ P → ∃ m : T, m ∉ Q ∧ m • a ∈ N) :
    ∃ b : B, b ∉ P ∧ b • a ∈ N.restrictScalars B := by
  classical
  let J : Ideal T := N.comap (LinearMap.toSpanSingleton T L a)
  have hJ : ∀ x, x ∈ J ↔ x • a ∈ N := fun x => by
    simp only [J, Submodule.mem_comap, LinearMap.toSpanSingleton_apply]
  by_contra hne
  push Not at hne
  have hdis : Disjoint (J : Set T) (P.primeCompl.map (algebraMap B T) : Submonoid T) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨b, hb, rfl⟩
    apply hne b hb
    rw [Submodule.restrictScalars_mem, ← algebraMap_smul T b a]
    exact (hJ _).1 hx
  obtain ⟨Q, hQ, hJQ, hdisQ⟩ := Ideal.exists_le_prime_disjoint J _ hdis
  have hc : Q.comap (algebraMap B T) ≤ P := by
    intro x hx
    by_contra hxP
    exact Set.disjoint_left.1 hdisQ hx ⟨x, hxP, rfl⟩
  obtain ⟨m, hmQ, hm⟩ := h Q hQ hc
  exact hmQ (hJQ ((hJ m).2 hm))

end

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.adjoinLaurentChart_le_normalizedLaurentChart (O : Subalgebra k K) (l : Fin r → K) : _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l := by
  intro x hx
  show x ∈ (integralClosure (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)).restrictScalars k
  rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
  exact isIntegral_algebraMap (x := (⟨x, hx⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l))

end

end

end Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.PrimeLocalMembership

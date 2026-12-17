import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousElements
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialCharts
namespace Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousSubideal.HomogeneousSubidealPrime
open IsLocalRing AddMonoidAlgebra

universe u

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

section

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousSubideal.coeff_mul_add_of_lex_le (x y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (N M : Fin r → ℤ) (hx : ∀ i ∈ x.coeff.support, toLex i ≤ toLex N)
    (hy : ∀ j ∈ y.coeff.support, toLex j ≤ toLex M) : (x * y).coeff (N + M) = x.coeff N * y.coeff M := by
  classical
  rw [coeff_mul]
  unfold Finsupp.sum
  beta_reduce
  rw [Finset.sum_eq_single N]
  · rw [Finset.sum_eq_single M]
    · simp
    · intro j _ hjM
      rw [if_neg]
      intro h
      exact hjM (add_left_cancel h)
    · intro hM
      simp [Finsupp.notMem_support_iff.1 hM]
  · intro i hi hiN
    apply Finset.sum_eq_zero
    intro j hj
    rw [if_neg]
    intro h
    have hi' : toLex i < toLex N := lt_of_le_of_ne (hx i hi) (fun e => hiN (toLex.injective e))
    have h2 : toLex i + toLex j < toLex N + toLex M := add_lt_add_of_lt_of_le hi' (hy j hj)
    rw [← toLex_add, ← toLex_add, h] at h2
    exact lt_irrefl _ h2
  · intro hN
    apply Finset.sum_eq_zero
    intro j _
    simp [Finsupp.notMem_support_iff.1 hN]

variable (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousSubideal.mem_homogeneousSubideal_iff (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (p : Ideal R) (x : R) :
    x ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.homogeneousSubideal R p ↔ ∀ n, (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) n, hR x x.2 n⟩ : R) ∈ p := by
  constructor
  · intro hx n
    exact _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.homogeneousSubideal_le R p (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneousIdeal_homogeneousSubideal R hR p x hx n _)
  · intro h
    refine _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousSubideal.mem_of_components_mem R hR x (fun n => Ideal.subset_span ⟨h n, n, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.homogeneous_component _ n⟩)

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousSubideal.exists_leading_component_notMem (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (p : Ideal R) (x : R) (hx : x ∉ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.homogeneousSubideal R p) :
    ∃ N, (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) N, hR x x.2 N⟩ : R) ∉ p ∧ ∃ x' : R, x - x' ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.homogeneousSubideal R p ∧
      (∀ i ∈ (x' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff.support, toLex i ≤ toLex N) ∧ (x' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff N = (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff N := by
  classical
  have hex : ∃ n, (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) n, hR x x.2 n⟩ : R) ∉ p := by
    by_contra h
    push Not at h
    exact hx ((_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousSubideal.mem_homogeneousSubideal_iff R hR p x).2 h)
  set A := (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff.support.filter (fun i => (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) i, hR x x.2 i⟩ : R) ∉ p) with hA
  have hAne : A.Nonempty := by
    obtain ⟨n, hn⟩ := hex
    refine ⟨n, Finset.mem_filter.2 ⟨?_, hn⟩⟩
    by_contra hs
    apply hn
    have e : (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) n, hR x x.2 n⟩ : R) = 0 := by
      apply Subtype.ext
      show single n ((x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff n) = 0
      rw [Finsupp.notMem_support_iff.1 hs, single_zero]
    rw [e]; exact p.zero_mem
  obtain ⟨N, hNA, hNmax⟩ := Finset.exists_max_image A toLex hAne
  set F := (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff.support.filter (fun i => toLex N < toLex i) with hF
  let x'' : R := ∑ i ∈ F, ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) i, hR x x.2 i⟩
  have hx'' : ((x'' : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = ∑ i ∈ F, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) i := by
    simp only [x'', AddSubmonoidClass.coe_finsetSum]
  have hc : ∀ j, ((x - x'' : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff j = if j ∈ F then 0 else (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff j := by
    intro j
    have h1 : ((x - x'' : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) - ∑ i ∈ F, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) i := by
      rw [← hx'']; rfl
    rw [h1, coeff_sub, Finsupp.sub_apply, coeff_sum, Finsupp.finsetSum_apply]
    simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component, coeff_single, Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    split_ifs <;> simp
  refine ⟨N, (Finset.mem_filter.1 hNA).2, x - x'', ?_, ?_, ?_⟩
  · rw [sub_sub_cancel]
    refine Ideal.sum_mem _ (fun i hi => Ideal.subset_span ⟨?_, i, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.homogeneous_component _ i⟩)
    by_contra h
    have hiA : i ∈ A := Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hi).1, h⟩
    exact absurd (hNmax i hiA) (not_le.2 (Finset.mem_filter.1 hi).2)
  · intro i hi
    rw [Finsupp.mem_support_iff, hc] at hi
    by_cases hiF : i ∈ F
    · rw [if_pos hiF] at hi; exact absurd rfl hi
    · rw [if_neg hiF] at hi
      have hs : i ∈ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff.support := Finsupp.mem_support_iff.2 hi
      exact not_lt.1 (fun h => hiF (Finset.mem_filter.2 ⟨hs, h⟩))
  · rw [hc]
    have hNF : N ∉ F := fun h => lt_irrefl (toLex N) (Finset.mem_filter.1 h).2
    exact if_neg hNF

end

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isPrime_homogeneousSubideal (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (p : Ideal R) [hp : p.IsPrime] :
    (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.homogeneousSubideal R p).IsPrime := by
  classical
  refine ⟨fun h => ?_, fun {a b} hab => ?_⟩
  · have h1 : (1 : R) ∈ p := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.homogeneousSubideal_le R p (h ▸ Submodule.mem_top)
    exact hp.ne_top ((Ideal.eq_top_iff_one p).2 h1)
  · by_contra hcon
    push Not at hcon
    obtain ⟨Na, hNa, a', ha', hsa, hca⟩ := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousSubideal.exists_leading_component_notMem R hR p a hcon.1
    obtain ⟨Nb, hNb, b', hb', hsb, hcb⟩ := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousSubideal.exists_leading_component_notMem R hR p b hcon.2
    have hab' : a' * b' ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.homogeneousSubideal R p := by
      have e : a' * b' = a * b - ((a - a') * b + a' * (b - b')) := by ring
      rw [e]
      exact sub_mem hab (add_mem (Ideal.mul_mem_right _ _ ha') (Ideal.mul_mem_left _ _ hb'))
    have hm := (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousSubideal.mem_homogeneousSubideal_iff R hR p (a' * b')).1 hab' (Na + Nb)
    have e : (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component ((a' * b' : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (Na + Nb), hR (a' * b') (a' * b').2 (Na + Nb)⟩ : R) =
        ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) Na, hR a a.2 Na⟩ * ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (b : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) Nb, hR b b.2 Nb⟩ := by
      apply Subtype.ext
      show _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component ((a' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (b' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Na + Nb) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) Na * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (b : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) Nb
      unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component
      rw [single_mul_single, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousSubideal.coeff_mul_add_of_lex_le _ _ _ _ hsa hsb, hca, hcb]
    rw [e] at hm
    rcases hp.mem_or_mem hm with h | h
    · exact hNa h
    · exact hNb h

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.exists_homogeneous_prime_le (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) {I : Ideal R} (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R I)
    (hne : I ≠ ⊤) : ∃ P : Ideal R, P.IsPrime ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P ∧ I ≤ P := by
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hne
  have := hM.isPrime
  exact ⟨_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.homogeneousSubideal R M, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isPrime_homogeneousSubideal R hR M, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneousIdeal_homogeneousSubideal R hR M, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.le_homogeneousSubideal R hR hI hIM⟩

end

end Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousSubideal.HomogeneousSubidealPrime

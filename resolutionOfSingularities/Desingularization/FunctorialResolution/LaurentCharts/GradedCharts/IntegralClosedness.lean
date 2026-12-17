import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInverseBasics
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.FiniteGeneration
namespace Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IntegralClosedness
universe u

section

open AddMonoidAlgebra

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ}

def _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsIntegrallyClosedIn (B : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) : Prop := ∀ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r, IsIntegral B x → x ∈ B

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.integrallyClosedIn_integralClosure (S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsIntegrallyClosedIn ((integralClosure S (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)).restrictScalars k) := fun x hx =>
  isIntegral_trans (R := S) (A := integralClosure S (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) x hx

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.normalizedLaurentChart_integrallyClosedIn (O : Subalgebra k K) (l : Fin r → K) : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsIntegrallyClosedIn (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.integrallyClosedIn_integralClosure _

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.normalizedGradedBlowup_integrallyClosedIn (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (c : K) (n : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsIntegrallyClosedIn (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R G c n) :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.integrallyClosedIn_integralClosure _

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.isIntegral_of_le {R B : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (h : R ≤ B) {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hx : IsIntegral R x) :
    IsIntegral B x :=
  hx.map_of_comp_eq (Subalgebra.inclusion h : R →+* B) (RingHom.id (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) rfl

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.exists_pow_mul_mem_of_mem_awayFromMonomial {B : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {c : K} {n : Fin r → ℤ} (hc : c ≠ 0)
    (hπ : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ B) :
    ∀ y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted B c n, ∃ N : ℕ, (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N * y ∈ B := by
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    refine hx.elim (fun hxR => ⟨0, ?_⟩) (fun hxi => ⟨1, ?_⟩)
    · rw [pow_zero, one_mul]; exact hxR
    · rw [Set.mem_singleton_iff.mp hxi, pow_one, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.single_mul_monomialInverse hc]; exact B.one_mem
  | algebraMap a => exact ⟨0, by rw [pow_zero, one_mul]; exact B.algebraMap_mem a⟩
  | add x y _ _ hx hy =>
    refine hx.elim fun N hN => hy.elim fun M hM => ⟨N + M, ?_⟩
    rw [mul_add]
    refine B.add_mem ?_ ?_
    · rw [pow_add, mul_comm (_ ^ N) (_ ^ M), mul_assoc]; exact B.mul_mem (B.pow_mem hπ M) hN
    · rw [pow_add, mul_assoc]; exact B.mul_mem (B.pow_mem hπ N) hM
  | mul x y _ _ hx hy =>
    refine hx.elim fun N hN => hy.elim fun M hM => ⟨N + M, ?_⟩
    rw [pow_add, mul_mul_mul_comm]; exact B.mul_mem hN hM

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.monomialInv_pow_mul {c : K} (hc : c ≠ 0) (n : Fin r → ℤ) (N : ℕ) (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ^ N * ((single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N * y) = y := by
  rw [← mul_assoc, ← mul_pow, mul_comm (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.single_mul_monomialInverse hc, one_pow, one_mul]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.mem_awayFromMonomial_of_pow_mul_mem {B : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {c : K} {n : Fin r → ℤ} (hc : c ≠ 0) {y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (N : ℕ)
    (h : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N * y ∈ B) : y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted B c n := by
  rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.monomialInv_pow_mul hc n N y]
  exact (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted B c n).mul_mem ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted B c n).pow_mem (Algebra.subset_adjoin (Or.inr rfl)) N)
    (Algebra.subset_adjoin (Or.inl h))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.awayFromMonomial_integrallyClosedIn {B : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hB : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsIntegrallyClosedIn B) {c : K} {n : Fin r → ℤ} (hc : c ≠ 0)
    (hπ : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ B) : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsIntegrallyClosedIn (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted B c n) := by
  classical
  intro x hx
  obtain ⟨p, hpm, hp⟩ := hx
  set d := p.natDegree
  set π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r := single n c
  have hcl : ∀ i, ∃ N : ℕ, π ^ N * ((p.coeff i : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted B c n) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ B :=
    fun i => _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.exists_pow_mul_mem_of_mem_awayFromMonomial hc hπ _ (p.coeff i).2
  choose Ni hNi using hcl
  set M := ∑ i ∈ Finset.range d, Ni i
  have hM : ∀ i ∈ Finset.range d, ∀ e : ℕ, 1 ≤ e →
      π ^ (M * e) * ((p.coeff i : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted B c n) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ B := by
    intro i hi e he
    have hle : Ni i ≤ M * e :=
      (Finset.single_le_sum (fun j _ => Nat.zero_le (Ni j)) hi).trans (Nat.le_mul_of_pos_right M he)
    rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc]
    exact B.mul_mem (B.pow_mem hπ _) (hNi i)
  let b : ℕ → B := fun i => if h : i ∈ Finset.range d then
    ⟨π ^ (M * (d - i)) * ((p.coeff i : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted B c n) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r),
      hM i h (d - i) (Nat.one_le_iff_ne_zero.2 (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 h)))⟩ else 0
  let q : Polynomial B := Polynomial.X ^ d + ∑ i ∈ Finset.range d, Polynomial.C (b i) * Polynomial.X ^ i
  have hqm : q.Monic := Polynomial.monic_X_pow_add (by
    rw [← Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (b i) * Polynomial.X ^ i)]
    exact Polynomial.degree_sum_fin_lt (fun i : Fin d => b i))
  have hpx : x ^ d + ∑ i ∈ Finset.range d, ((p.coeff i : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted B c n) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * x ^ i = 0 := by
    have h := hp
    rw [hpm.as_sum, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum] at h
    simp_rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow] at h
    exact h
  have hq : Polynomial.eval₂ (algebraMap B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (π ^ M * x) q = 0 := by
    simp only [q, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
      Polynomial.eval₂_mul, Polynomial.eval₂_C]
    have e : ∀ i ∈ Finset.range d, (algebraMap B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (b i) * (π ^ M * x) ^ i =
        π ^ (M * d) * (((p.coeff i : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted B c n) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * x ^ i) := by
      intro i hi
      simp only [b, dif_pos hi]
      change (π ^ (M * (d - i)) * ((p.coeff i : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted B c n) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) * (π ^ M * x) ^ i = _
      rw [mul_pow, ← pow_mul]
      have hid : M * d = M * (d - i) + M * i := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (Finset.mem_range.1 hi).le]
      rw [hid, pow_add]; ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, mul_pow, ← pow_mul, ← mul_add, hpx, mul_zero]
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.mem_awayFromMonomial_of_pow_mul_mem hc M (hB _ ⟨q, hqm, hq⟩)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.normalizedGradedBlowup_le_awayFromMonomial {R B : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hRB : R ≤ B) {G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hGB : G ⊆ B) {c : K}
    {n : Fin r → ℤ} (hB : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsIntegrallyClosedIn (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted B c n)) : _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R G c n ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted B c n := by
  intro x hx
  have hle : Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ (fun g => g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) '' G) ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted B c n := by
    refine Algebra.adjoin_le (fun y hy => hy.elim (fun hyR => Algebra.subset_adjoin (Or.inl (hRB hyR)))
      (fun hyG => hyG.elim fun g hg => ?_))
    rw [← hg.2]
    exact (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted B c n).mul_mem (Algebra.subset_adjoin (Or.inl (hGB hg.1))) (Algebra.subset_adjoin (Or.inr rfl))
  exact hB x (_root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.isIntegral_of_le hle hx)

end

end Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IntegralClosedness

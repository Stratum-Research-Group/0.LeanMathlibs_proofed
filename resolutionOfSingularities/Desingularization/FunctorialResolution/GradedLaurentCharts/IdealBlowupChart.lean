import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInverseBasics
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.IdealBlowupChart
universe u

section

open AddMonoidAlgebra

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (J : Ideal R) (c : K) (n : Fin r → ℤ) : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :=
  Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ (fun x : R => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) '' {x : R | x ∈ J})

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart_eq_idealBlowupChart (D : Fin r) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (c : K) (n : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) c n := rfl

variable {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {J : Ideal R} {c : K} {n : Fin r → ℤ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart : R ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n := fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.mul_monomialInverse_mem_idealBlowupChart {x : R} (hx : x ∈ J) : (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n :=
  Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse_mul_single (hc : c ≠ 0) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = 1 := by
  rw [mul_comm]
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.single_mul_monomialInverse hc n

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.exists_mul_pow_mem_of_mem_idealBlowupChart (hc : c ≠ 0) (hz : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hx : x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n) :
    ∃ N : ℕ, x * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N ∈ R := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨f, -, rfl⟩
    · exact ⟨0, by simpa using hx⟩
    · exact ⟨1, by rw [pow_one, mul_assoc, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse_mul_single hc, mul_one]; exact f.2⟩
  | algebraMap a => exact ⟨0, by simpa using Subalgebra.algebraMap_mem R a⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨M, hM⟩ := hy
    refine ⟨N + M, ?_⟩
    rw [add_mul, pow_add]
    have e1 : x * ((single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N * (single n c) ^ M) =
        (x * (single n c) ^ N) * (single n c) ^ M := by ring
    have e2 : y * ((single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N * (single n c) ^ M) =
        (y * (single n c) ^ M) * (single n c) ^ N := by ring
    rw [e1, e2]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ hN (Subalgebra.pow_mem _ hz _))
      (Subalgebra.mul_mem _ hM (Subalgebra.pow_mem _ hz _))
  | mul x y _ _ hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨M, hM⟩ := hy
    refine ⟨N + M, ?_⟩
    have e : x * y * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ (N + M) =
        (x * (single n c) ^ N) * (y * (single n c) ^ M) := by ring
    rw [e]
    exact Subalgebra.mul_mem _ hN hM

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.isGradedSubalgebra_idealBlowupChart (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (hJ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R J) (c : K) (n : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n) := by
  classical
  apply _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.adjoin_graded
  rintro x (hx | ⟨f, hf, rfl⟩) a
  · exact Algebra.subset_adjoin (Or.inl (hR x hx a))
  · have hfa : (single (a + n) ((f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff (a + n)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R := hR f f.2 (a + n)
    have hmem := hJ f hf (a + n) hfa
    have hcomp : (single a (((f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n).coeff a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) =
        single (a + n) ((f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff (a + n)) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n := by
      rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, single_mul_single, add_neg_cancel_right]
      congr 1
      rw [coeff_mul_single_apply, neg_neg]
    rw [hcomp]
    exact Algebra.subset_adjoin (Or.inr ⟨_, hmem, rfl⟩)

end

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.IdealBlowupChart

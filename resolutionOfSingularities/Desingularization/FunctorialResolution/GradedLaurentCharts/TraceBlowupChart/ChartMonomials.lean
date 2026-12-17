import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartProperties
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInverseBasics
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.EvenPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.DivisorIdealMembership
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.ChartMonomials
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {D : Fin r} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {c : K} {n : Fin r → ℤ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart : R ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n := fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.mul_monomialInverse_mem {x : R} (hx : x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) : (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n :=
  Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.exists_mul_pow_mem_of_mem (hc : c ≠ 0) (hs : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) {y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r}
    (hy : y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) : ∃ N : ℕ, y * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N ∈ R := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨0, by simpa using hx⟩
    · refine hx.elim fun z hz => ⟨1, ?_⟩
      rw [← hz.2, pow_one, mul_assoc, mul_comm (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.single_mul_monomialInverse hc, mul_one]
      exact z.2
  | algebraMap a => exact ⟨0, by simpa using R.algebraMap_mem a⟩
  | add x y _ _ hx hy =>
    refine hx.elim fun m1 h1 => hy.elim fun m2 h2 => ⟨m1 + m2, ?_⟩
    have e : (x + y) * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ (m1 + m2) =
        (x * (single n c) ^ m1) * (single n c) ^ m2 + (y * (single n c) ^ m2) * (single n c) ^ m1 := by ring
    rw [e]
    exact R.add_mem (R.mul_mem h1 (R.pow_mem hs _)) (R.mul_mem h2 (R.pow_mem hs _))
  | mul x y _ _ hx hy =>
    refine hx.elim fun m1 h1 => hy.elim fun m2 h2 => ⟨m1 + m2, ?_⟩
    have e : (x * y) * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ (m1 + m2) =
        (x * (single n c) ^ m1) * (y * (single n c) ^ m2) := by ring
    rw [e]
    exact R.mul_mem h1 h2

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.exists_forall_ge_mul_pow_mem (hc : c ≠ 0) (hs : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) {y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r}
    (hy : y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) : ∃ N : ℕ, ∀ M, N ≤ M → y * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ M ∈ R := by
  obtain ⟨N, hN⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.exists_mul_pow_mem_of_mem hc hs hy
  refine ⟨N, fun M hM => ?_⟩
  have e : y * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ M = (y * (single n c) ^ N) * (single n c) ^ (M - N) := by
    rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hM]
  rw [e]
  exact R.mul_mem hN (R.pow_mem hs _)

variable {cπ : K} {nπ : Fin r → ℤ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.single_add_eq_mul : (single (nπ + n) (cπ * c) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = single nπ cπ * single n c := by
  rw [single_mul_single]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.single_add_mem (hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (hs : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) :
    (single (nπ + n) (cπ * c) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.single_add_eq_mul]
  exact (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n).mul_mem (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart hπ) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart hs)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.monomialInverse_generator_eq (hcπ : cπ ≠ 0) (hc : c ≠ 0) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n = (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (cπ * c) (nπ + n) := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, single_mul_single]
  congr 1
  · abel
  · field_simp

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.monomialInverse_principal_eq (hcπ : cπ ≠ 0) (hc : c ≠ 0) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ = (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (cπ * c) (nπ + n) := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, single_mul_single]
  congr 1
  · abel
  · field_simp

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.monomialInverse_generator_mem_piInverted (hcπ : cπ ≠ 0) (hc : c ≠ 0) (hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) (cπ * c) (nπ + n) := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.monomialInverse_generator_eq (nπ := nπ) hcπ hc]
  exact Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.le_piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart hπ)) _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.monomialInverse_mem_piInverted

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.monomialInverse_principal_mem_piInverted (hcπ : cπ ≠ 0) (hc : c ≠ 0) (hs : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) (cπ * c) (nπ + n) := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.monomialInverse_principal_eq (n := n) hcπ hc]
  exact Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.le_piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart hs)) _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.monomialInverse_mem_piInverted

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.piInverted_le_piInverted (hcπ : cπ ≠ 0) (hc : c ≠ 0) (hs : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) (cπ * c) (nπ + n) := by
  refine Algebra.adjoin_le ?_
  rintro x (hx | hx)
  · exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.le_piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart hx)
  · rw [Set.mem_singleton_iff.mp hx]
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.monomialInverse_principal_mem_piInverted hcπ hc hs

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.ChartMonomials

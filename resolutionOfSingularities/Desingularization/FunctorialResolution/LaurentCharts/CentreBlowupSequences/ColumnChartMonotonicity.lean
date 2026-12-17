import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInverseBasics
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.EvenPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.DivisorIdealMembership
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.ContractionSpans
import Desingularization.FunctorialResolution.LaurentCharts.ColumnChartDefinitions
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GradedCentre
namespace Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.ColumnChartMonotonicity
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.le_centreBlowupChart {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} {s : ℕ} {c : K} {n : Fin r → ℤ} :
    R ≤ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart R π s c n := fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.exists_mul_pow_mem_of_mem_centreBlowupChart {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} {s : ℕ} {c : K} {n : Fin r → ℤ}
    (hc : c ≠ 0) (hs : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) {y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r}
    (hy : y ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart R π s c n) : ∃ N : ℕ, y * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N ∈ R := by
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
    rw [e]; exact R.mul_mem h1 h2

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.piInverted_mono {R R' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cπ : K} {nπ : Fin r → ℤ} (h : R ≤ R') :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R' cπ nπ := by
  refine Algebra.adjoin_le ?_
  rintro x (hx | hx)
  · exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.le_piInverted (h hx)
  · rw [Set.mem_singleton_iff.mp hx]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.monomialInverse_mem_piInverted

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.hasParityFactorization_of_le {R R' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cπ c : K} {nπ n : Fin r → ℤ} {Dset : Finset (Fin r)}
    (hRR : R ≤ R') (hc : c ≠ 0) (hs : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R)
    (hpow : ∀ y ∈ R', ∃ N : ℕ, y * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N ∈ R)
    (hinv : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R' cπ nπ) (hRoot : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasParityFactorization R cπ nπ Dset) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasParityFactorization R' cπ nπ Dset := by
  intro f hf lam hl
  obtain ⟨N, hN⟩ := hpow f hf
  have ha : f * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ (2 * N) ∈ R := by
    rw [two_mul, pow_add, ← mul_assoc]; exact R.mul_mem hN (R.pow_mem hs _)
  have hla := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.homogeneous_mul_pow (c := c) (m := n) hl (2 * N)
  obtain ⟨v, hv, v', hv', w, hw, hvv, hvh, hwW, hae⟩ := hRoot _ ha _ hla
  have hpar : ∀ E, Int.toNat ((lam + ((2 * N : ℕ) : ℤ) • n) E % 2) = Int.toNat (lam E % 2) := by
    intro E
    congr 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [show (2 : ℤ) * N * n E = 2 * (N * n E) by ring]
    exact Int.add_mul_emod_self_left _ _ _
  rw [Finset.prod_congr rfl (fun E _ => by rw [hpar E])] at hae
  have hoff := _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.piInverted_mono (cπ := cπ) (nπ := nπ) hRR
  refine ⟨v * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ^ (2 * N), Subalgebra.mul_mem _ (hoff hv) (Subalgebra.pow_mem _ hinv _),
    v' * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ (2 * N), Subalgebra.mul_mem _ (hoff hv')
      (Subalgebra.pow_mem _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.le_piInverted (hRR hs)) _),
    w, hoff hw, ?_, ?_, hwW, ?_⟩
  · calc v * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ^ (2 * N) * (v' * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ (2 * N))
        = v * v' * ((single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) ^ (2 * N) := by ring
      _ = 1 := by rw [hvv, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.single_mul_monomialInverse hc, one_pow, one_mul]
  · refine hvh.elim fun m hm => ⟨m + (2 * N) • (-n), ?_⟩
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, single_pow]
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.homogeneous_mul hm (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.homogeneous_single _ _)
  · calc f = f * ((single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) ^ (2 * N) := by
          rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.single_mul_monomialInverse hc, one_pow, mul_one]
      _ = (f * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ (2 * N)) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ^ (2 * N) := by ring
      _ = _ := by rw [hae]; ring

end

end Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.ColumnChartMonotonicity

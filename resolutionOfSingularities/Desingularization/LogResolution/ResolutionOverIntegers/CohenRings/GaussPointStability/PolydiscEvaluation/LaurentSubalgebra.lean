import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.PolydiscPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ChartPolynomialEvaluation
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
open scoped BigOperators
open NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.evalLaurent_zero {n l : ℕ} (q : PolydiscPoint p O n l) : evalLaurent (0 : LaurentPowerSeries p O n l) q = 0 := by
  simp [evalLaurent]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.evalLaurent_add {n l : ℕ} (F G : LaurentPowerSeries p O n l) (q : PolydiscPoint p O n l) :
    evalLaurent (F + G) q = evalLaurent F q + evalLaurent G q := by
  unfold evalLaurent
  exact Finsupp.sum_add_index' (by intro J; simp) (by intro J a b; rw [map_add, add_mul])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.evalLaurent_single {n l : ℕ} (J : Fin l →₀ ℤ) (g : MvPowerSeries (Fin n) (WittVector p O))
    (q : PolydiscPoint p O n l) : evalLaurent (Finsupp.single J g) q = q.2.1 g *
      ((∏ i, (Units.map (WittVector.teichmuller p) (q.2.2 i)) ^ (J i) : (WittVector p O)ˣ) : WittVector p O) := by
  unfold evalLaurent
  rw [Finsupp.sum_single_index]
  simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.evalLaurent_sum {n l : ℕ} {ι : Type*} (s : Finset ι) (F : ι → LaurentPowerSeries p O n l) (q : PolydiscPoint p O n l) :
    evalLaurent (∑ i ∈ s, F i) q = ∑ i ∈ s, evalLaurent (F i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalLaurent_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, evalLaurent_add, ih]

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} {π : IdealSheaf k K} {U : PointSpace k K}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.chartAlgebraMap (c : ZariskiChart p π U) : c.A →+* K' :=
  (algebraMap K K').comp c.A.val.toRingHom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.chartAlgebraMap_apply (c : ZariskiChart p π U) (a : c.A) : chartAlgebraMap (K' := K') c a = toExtensionField c a := rfl

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.liftFromChartRing (c : ZariskiChart p π U) (a : c.A) : c.S := by
  classical
  exact if c.fch.ι a = 0 then 0 else (Ideal.Quotient.mk_surjective (c.fch.ι a)).choose

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.mk_liftFromChartRing (c : ZariskiChart p π U) (a : c.A) : Ideal.Quotient.mk _ (liftFromChartRing c a) = c.fch.ι a := by
  classical
  unfold liftFromChartRing
  split_ifs with h
  · rw [map_zero, h]
  · exact (Ideal.Quotient.mk_surjective (c.fch.ι a)).choose_spec

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.liftFromChartRing_zero (c : ZariskiChart p π U) : liftFromChartRing c 0 = 0 := by
  classical
  unfold liftFromChartRing
  rw [if_pos (map_zero _)]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.evalPolynomial (c : ZariskiChart p π U) {l : ℕ} (v : Fin l → K') : MvPolynomial (Fin l) c.A →+* K' :=
  MvPolynomial.eval₂Hom (chartAlgebraMap c) v

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.evalPolynomial_C (c : ZariskiChart p π U) {l : ℕ} (v : Fin l → K') (a : c.A) :
    evalPolynomial c v (MvPolynomial.C a) = toExtensionField c a := by simp [evalPolynomial, chartAlgebraMap_apply]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.evalPolynomial_X (c : ZariskiChart p π U) {l : ℕ} (v : Fin l → K') (i : Fin l) :
    evalPolynomial c v (MvPolynomial.X i) = v i := by simp [evalPolynomial]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.toExtensionField_mem_laurentSubalgebra (c : ZariskiChart p π U) {l : ℕ} (v : Fin l → K') (a : c.A) : toExtensionField c a ∈ laurentSubalgebra (k := k) c v :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, rfl⟩)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.inv_boundaryMonomial_mem_laurentSubalgebra (c : ZariskiChart p π U) {l : ℕ} (v : Fin l → K') : (toExtensionField (K' := K') c (boundaryMonomial c))⁻¹ ∈ laurentSubalgebra (k := k) c v :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr rfl)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.var_mem_laurentSubalgebra (c : ZariskiChart p π U) {l : ℕ} (v : Fin l → K') (i : Fin l) : v i ∈ laurentSubalgebra (k := k) c v :=
  Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.inv_var_mem_laurentSubalgebra (c : ZariskiChart p π U) {l : ℕ} (v : Fin l → K') (i : Fin l) : (v i)⁻¹ ∈ laurentSubalgebra (k := k) c v :=
  Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.evalPolynomial_mem_laurentSubalgebra (c : ZariskiChart p π U) {l : ℕ} (v : Fin l → K') (B : MvPolynomial (Fin l) c.A) :
    evalPolynomial c v B ∈ laurentSubalgebra (k := k) c v := by
  induction B using MvPolynomial.induction_on with
  | C a => rw [evalPolynomial_C]; exact toExtensionField_mem_laurentSubalgebra c v a
  | add f g hf hg => rw [map_add]; exact add_mem hf hg
  | mul_X f i hf => rw [map_mul, evalPolynomial_X]; exact mul_mem hf (var_mem_laurentSubalgebra c v i)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.exists_toExtensionField_eq_algebraMap (c : ZariskiChart p π U) (r : k) : ∃ a : c.A, toExtensionField (K' := K') c a = algebraMap k K' r :=
  ⟨algebraMap k c.A r, by simp only [toExtensionField]; exact (IsScalarTower.algebraMap_apply k K K' r).symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.exists_mul_eq_evalPolynomial_of_mem_laurentSubalgebra (c : ZariskiChart p π U) {l : ℕ} (v : Fin l → K') (a : K') (ha : a ∈ laurentSubalgebra (k := k) c v) :
    ∃ (B : MvPolynomial (Fin l) c.A) (M D : ℕ), a * toExtensionField c (boundaryMonomial c) ^ M * (∏ i, v i) ^ D = evalPolynomial c v B := by
  classical
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨s, rfl⟩ | hx) | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact ⟨MvPolynomial.C s, 0, 0, by simp [evalPolynomial_C]⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨MvPolynomial.C (boundaryMonomial c), 2, 0, by rw [evalPolynomial_C, pow_zero, mul_one, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.inv_mul_sq]⟩
    · exact ⟨MvPolynomial.X i, 0, 0, by simp [evalPolynomial_X]⟩
    · refine ⟨MvPolynomial.X i * ∏ j ∈ Finset.univ.erase i, MvPolynomial.X j ^ 2, 0, 2, ?_⟩
      rw [map_mul, map_prod, evalPolynomial_X, pow_zero, mul_one, ← Finset.prod_pow,
        ← Finset.mul_prod_erase Finset.univ (fun j => v j ^ 2) (Finset.mem_univ i), ← mul_assoc,
        Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.inv_mul_sq]
      simp [map_pow, evalPolynomial_X]
  | algebraMap r =>
    obtain ⟨s, hs⟩ := exists_toExtensionField_eq_algebraMap (K' := K') c r
    exact ⟨MvPolynomial.C s, 0, 0, by simp [evalPolynomial_C, hs]⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨B1, M1, D1, h1⟩ := ihx
    obtain ⟨B2, M2, D2, h2⟩ := ihy
    refine ⟨B1 * MvPolynomial.C (boundaryMonomial c) ^ M2 * (∏ i, MvPolynomial.X i) ^ D2 +
      B2 * MvPolynomial.C (boundaryMonomial c) ^ M1 * (∏ i, MvPolynomial.X i) ^ D1, M1 + M2, D1 + D2, ?_⟩
    simp only [map_add, map_mul, map_pow, map_prod, evalPolynomial_C, evalPolynomial_X, ← h1, ← h2]
    ring
  | mul x y hx hy ihx ihy =>
    obtain ⟨B1, M1, D1, h1⟩ := ihx
    obtain ⟨B2, M2, D2, h2⟩ := ihy
    refine ⟨B1 * B2, M1 + M2, D1 + D2, ?_⟩
    simp only [map_mul, ← h1, ← h2]
    ring
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion

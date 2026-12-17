import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPointsAndLaurentSeries
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ChartPolynomialEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydisc
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydiscSupplement
namespace Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ChartPolynomialEvaluationSupplement
open scoped BigOperators
open NNReal
section
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.laurentValue_zero {n l : ℕ} (q : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPoint p O n l) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentValue (0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.LaurentPowerSeries p O n l) q = 0 := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentValue]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.laurentValue_add {n l : ℕ} (F G : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.LaurentPowerSeries p O n l) (q : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPoint p O n l) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentValue (F + G) q = _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentValue F q + _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentValue G q := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentValue
  exact Finsupp.sum_add_index' (by intro J; simp) (by intro J a b; rw [map_add, add_mul])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.laurentValue_single {n l : ℕ} (J : Fin l →₀ ℤ) (g : MvPowerSeries (Fin n) (WittVector p O))
    (q : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPoint p O n l) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentValue (Finsupp.single J g) q = q.2.1 g *
      ((∏ i, (Units.map (WittVector.teichmuller p) (q.2.2 i)) ^ (J i) : (WittVector p O)ˣ) : WittVector p O) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentValue; rw [Finsupp.sum_single_index]; simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.laurentValue_sum {n l : ℕ} {ι : Type*} (s : Finset ι) (F : ι → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.LaurentPowerSeries p O n l) (q : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPoint p O n l) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentValue (∑ i ∈ s, F i) q = ∑ i ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentValue (F i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.laurentValue_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.laurentValue_add, ih]

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.evalChartPolynomial (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) {l : ℕ} (v : Fin l → K') : MvPolynomial (Fin l) c.S →+* K' :=
  MvPolynomial.eval₂Hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.sectionHom c) v

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.evalChartPolynomial_C (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) {l : ℕ} (v : Fin l → K') (s : c.S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.evalChartPolynomial c v (MvPolynomial.C s) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.sectionToField c s := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.evalChartPolynomial, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.sectionHom_apply]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.evalChartPolynomial_X (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) {l : ℕ} (v : Fin l → K') (i : Fin l) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.evalChartPolynomial c v (MvPolynomial.X i) = v i := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.evalChartPolynomial]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.sectionToField_mem_laurentSubalgebra (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) {l : ℕ} (v : Fin l → K') (s : c.S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.sectionToField c s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) c v :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨s, rfl⟩)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.inv_sectionToField_boundaryMonomial_mem_laurentSubalgebra (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) {l : ℕ} (v : Fin l → K') : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.sectionToField (K' := K') c (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial c))⁻¹ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) c v :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr rfl)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.apply_mem_laurentSubalgebra (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) {l : ℕ} (v : Fin l → K') (i : Fin l) : v i ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) c v :=
  Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.inv_apply_mem_laurentSubalgebra (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) {l : ℕ} (v : Fin l → K') (i : Fin l) : (v i)⁻¹ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) c v :=
  Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.evalChartPolynomial_mem_laurentSubalgebra (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) {l : ℕ} (v : Fin l → K') (B : MvPolynomial (Fin l) c.S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.evalChartPolynomial c v B ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) c v := by
  induction B using MvPolynomial.induction_on with
  | C a => rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.evalChartPolynomial_C]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.sectionToField_mem_laurentSubalgebra c v a
  | add f g hf hg => rw [map_add]; exact add_mem hf hg
  | mul_X f i hf => rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.evalChartPolynomial_X]; exact mul_mem hf (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.apply_mem_laurentSubalgebra c v i)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.exists_sectionToField_eq_algebraMap (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) (r : k) : ∃ s : c.S, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.sectionToField (K' := K') c s = algebraMap k K' r := by
  obtain ⟨s, hs⟩ := c.surj ⟨algebraMap k K r, c.A.algebraMap_mem r⟩
  refine ⟨s, ?_⟩
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.sectionToField, hs]
  exact (IsScalarTower.algebraMap_apply k K K' r).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.exists_mul_pow_eq_evalChartPolynomial (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) {l : ℕ} (v : Fin l → K') (a : K') (ha : a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) c v) :
    ∃ (B : MvPolynomial (Fin l) c.S) (M D : ℕ), a * _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.sectionToField c (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial c) ^ M * (∏ i, v i) ^ D = _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.evalChartPolynomial c v B := by
  classical
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨s, rfl⟩ | hx) | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact ⟨MvPolynomial.C s, 0, 0, by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.evalChartPolynomial_C]⟩
    · rw [Set.mem_singleton_iff] at hx; subst hx
      exact ⟨MvPolynomial.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial c), 2, 0, by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.evalChartPolynomial_C, pow_zero, mul_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.inv_mul_sq]⟩
    · exact ⟨MvPolynomial.X i, 0, 0, by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.evalChartPolynomial_X]⟩
    · refine ⟨MvPolynomial.X i * ∏ j ∈ Finset.univ.erase i, MvPolynomial.X j ^ 2, 0, 2, ?_⟩
      rw [map_mul, map_prod, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.evalChartPolynomial_X, pow_zero, mul_one, ← Finset.prod_pow,
        ← Finset.mul_prod_erase Finset.univ (fun j => v j ^ 2) (Finset.mem_univ i), ← mul_assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.inv_mul_sq]
      simp [map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.evalChartPolynomial_X]
  | algebraMap r =>
    obtain ⟨s, hs⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.exists_sectionToField_eq_algebraMap (K' := K') c r
    exact ⟨MvPolynomial.C s, 0, 0, by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.evalChartPolynomial_C, hs]⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨B1, M1, D1, h1⟩ := ihx
    obtain ⟨B2, M2, D2, h2⟩ := ihy
    refine ⟨B1 * MvPolynomial.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial c) ^ M2 * (∏ i, MvPolynomial.X i) ^ D2 +
      B2 * MvPolynomial.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial c) ^ M1 * (∏ i, MvPolynomial.X i) ^ D1, M1 + M2, D1 + D2, ?_⟩
    simp only [map_add, map_mul, map_pow, map_prod, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.evalChartPolynomial_C, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.evalChartPolynomial_X, ← h1, ← h2]
    ring
  | mul x y hx hy ihx ihy =>
    obtain ⟨B1, M1, D1, h1⟩ := ihx
    obtain ⟨B2, M2, D2, h2⟩ := ihy
    refine ⟨B1 * B2, M1 + M2, D1 + D2, ?_⟩
    simp only [map_mul, ← h1, ← h2]
    ring
end

end

end Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ChartPolynomialEvaluationSupplement

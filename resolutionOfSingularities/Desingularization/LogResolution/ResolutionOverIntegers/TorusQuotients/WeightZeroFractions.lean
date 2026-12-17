import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.HomogeneousChartQuotientIsChart
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SnocGrading
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.HomogeneousChartQuotient
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.HomogeneousChartQuotient
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K']

theorem weightZeroInBase_of_adjoin_transcendental {j : ℕ} (G : TorusGrading k K j) (G' : TorusGrading k K' (j + 1)) {T : K'} (hTr : Transcendental K T)
    (hadj : IntermediateField.adjoin K {T} = ⊤)
    (hK : ∀ l f, f ∈ G.pc l → algebraMap K K' f ∈ G'.pc (Fin.snoc l 0))
    (hTw : T ∈ G'.pc (Fin.snoc 0 1)) : FractionSubalgebraValuation.WeightZeroInBase (K := K) G' := by
  classical
  intro l y hy hl
  have hT0 : T ≠ 0 := fun h => hTr (h ▸ isAlgebraic_zero)
  have hmem : y ∈ IntermediateField.adjoin K {T} := by rw [hadj]; trivial
  obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K _).1 hmem
  by_cases hq : Polynomial.aeval T q = 0
  · exact ⟨0, by rw [hq, div_zero, map_zero]⟩
  have hq0 : q ≠ 0 := fun h => hq (by rw [h, map_zero])
  obtain ⟨d, hd, hd0, hds⟩ := TorsorBlowupDescent.exists_ne_zero_forall_mul_mem_iSup_piece G
    ((Finset.range (max p.natDegree q.natDegree + 1)).image p.coeff ∪
      (Finset.range (max p.natDegree q.natDegree + 1)).image q.coeff)
  have hcoef : ∀ (s : Polynomial K), (s = p ∨ s = q) → ∀ i, d * s.coeff i ∈ ⨆ l, G.pc l := by
    intro s hs i
    by_cases hi : i < max p.natDegree q.natDegree + 1
    · refine hds _ (Finset.mem_union.2 ?_)
      rcases hs with rfl | rfl
      · exact Or.inl (Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩)
      · exact Or.inr (Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩)
    · have : s.natDegree < i := by rcases hs with rfl | rfl <;> omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt this, mul_zero]; exact zero_mem _
  refine TorsorBlowupDescent.exists_eq_algebraMap_of_weight_zero_of_sum_mul_eq G G' hK hTw hT0 hy hl (max p.natDegree q.natDegree + 1)
    (fun i => d * q.coeff i) (fun i => d * p.coeff i) (hcoef q (Or.inr rfl)) (hcoef p (Or.inl rfl))
    ⟨q.natDegree, by omega, mul_ne_zero hd0 (Polynomial.leadingCoeff_ne_zero.2 hq0)⟩ ?_
  have e1 := Polynomial.aeval_eq_sum_range' (p := q) (n := max p.natDegree q.natDegree + 1) (by omega) T
  have e2 := Polynomial.aeval_eq_sum_range' (p := p) (n := max p.natDegree q.natDegree + 1) (by omega) T
  have hs1 : ∑ i ∈ Finset.range (max p.natDegree q.natDegree + 1), algebraMap K K' (d * q.coeff i) * T ^ i *
      (Polynomial.aeval T p / Polynomial.aeval T q) =
      algebraMap K K' d * Polynomial.aeval T q * (Polynomial.aeval T p / Polynomial.aeval T q) := by
    rw [e1, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_mul]; ring
  have hs2 : ∑ i ∈ Finset.range (max p.natDegree q.natDegree + 1), algebraMap K K' (d * p.coeff i) * T ^ i =
      algebraMap K K' d * Polynomial.aeval T p := by
    rw [e2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_mul]; ring
  rw [hs1, hs2, mul_assoc, mul_div_cancel₀ _ hq]

noncomputable def evalAt (C : Subalgebra k K) (T : K') : Polynomial C →+* K' :=
  Polynomial.eval₂RingHom ((algebraMap K K').comp (algebraMap C K)) T

theorem exists_evalAt_eq_of_mem_adjoin (C : Subalgebra k K) (T : K') {z : K'}
    (hz : z ∈ Algebra.adjoin k ((algebraMap K K') '' (C : Set K) ∪ {T})) : ∃ p : Polynomial C, z = evalAt C T p := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨c, hc, rfl⟩ | hx
    · exact ⟨Polynomial.C ⟨c, hc⟩, by simp [evalAt]⟩
    · rw [Set.mem_singleton_iff.1 hx]; exact ⟨Polynomial.X, by simp [evalAt]⟩
  | algebraMap r =>
    refine ⟨Polynomial.C (algebraMap k C r), ?_⟩
    simp [evalAt, IsScalarTower.algebraMap_apply k K K']
  | add x y _ _ hx hy =>
    obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy; exact ⟨p + q, (map_add _ _ _).symm⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy; exact ⟨p * q, (map_mul _ _ _).symm⟩

theorem mem_fractionSubalgebra_of_evalAt_div (C : Subalgebra k K) {T : K'} (hT : Transcendental K T) {x : K} (p q : Polynomial C)
    (hq : evalAt C T q ≠ 0) (h : algebraMap K K' x = evalAt C T p / evalAt C T q) : x ∈ FractionSubalgebraValuation.fractionSubalgebra C := by
  classical
  set P := p.map (algebraMap C K)
  set Q := q.map (algebraMap C K)
  have hev : ∀ r : Polynomial C, evalAt C T r = Polynomial.aeval T (r.map (algebraMap C K)) := by
    intro r; simp [evalAt, Polynomial.aeval_def, Polynomial.eval₂_map]
  have h0 : Polynomial.aeval T (Polynomial.C x * Q - P) = 0 := by
    rw [map_sub, map_mul, Polynomial.aeval_C, ← hev, ← hev, h, div_mul_cancel₀ _ hq, sub_self]
  have hpoly : Polynomial.C x * Q - P = 0 := by
    by_contra hne; exact hT ⟨_, hne, h0⟩
  have hQ0 : Q ≠ 0 := by
    intro h'; apply hq; rw [hev]; show Polynomial.aeval T Q = 0; rw [h', map_zero]
  set i := Q.natDegree
  have hci := congrArg (fun r => Polynomial.coeff r i) hpoly
  simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_zero, sub_eq_zero] at hci
  have hQi : Q.coeff i ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hQ0
  refine ⟨P.coeff i, ?_, Q.coeff i, ?_, hQi, ?_⟩
  · simp only [P, Polynomial.coeff_map]; exact (p.coeff i).2
  · simp only [Q, Polynomial.coeff_map]; exact (q.coeff i).2
  · rw [← hci, mul_div_assoc, div_self hQi, mul_one]
end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.HomogeneousChartQuotient

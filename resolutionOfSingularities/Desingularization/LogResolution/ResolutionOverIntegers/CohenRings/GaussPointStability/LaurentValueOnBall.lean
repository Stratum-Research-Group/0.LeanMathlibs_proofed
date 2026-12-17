import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LiftedSumNorm
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SaturatedMonomialAlgebra
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart
open NNReal
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem lift_definingEquation_mem_span_untiltGenerator {π : IdealSheaf k K} {U : PointSpace k K} {c : ZariskiChart p π U} {P : UntiltPoint V k K' t}
    {j : c.S →+* WittVector p O} {τ : Fin c.n → O} (hl : IsChartLift c (IsScalarTower.toAlgHom k K K') P j τ) :
    j (c.C.definingEquation p) ∈ Ideal.span {P.ξ} := by
  have hσ : Ideal.Quotient.mk (Ideal.span {c.C.definingEquation p}) (c.C.definingEquation p) = c.fch.ι 0 := by
    rw [map_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  obtain ⟨h, hη⟩ := hl.2.2 0 (c.C.definingEquation p) hσ
  have h0 : (⟨_, h⟩ : P.R) = 0 := Subtype.ext (by simp)
  rw [h0, map_zero] at hη
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact IsFractionRing.injective (UntiltRing V P.ξ) (UntiltField V P.ξ) (by rw [hη, map_zero])

theorem toQuotient_prod_coordinate_pow {π : IdealSheaf k K} {U : PointSpace k K} (c : ZariskiChart p π U) (a : Fin c.n → ℕ) (ha : ∀ i, i ∉ c.C.xs → a i = 0) :
    c.fch.ι (∏ i, c.xA i ^ a i) = Ideal.Quotient.mk _ (∏ i, c.C.coord i ^ a i) := by
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, map_pow]
  by_cases hi : i ∈ c.C.xs
  · rw [c.hx i]
  · rw [ha i hi, pow_zero, pow_zero]

theorem exists_nat_exponents_eq_add_shift {r : ℕ} {n : ℕ} (xs : Finset (Fin n)) (e : Fin r → Fin n → ℤ)
    (he0 : ∀ m i, i ∉ xs → e m i = 0) :
    ∃ (bN : Fin n → ℕ) (a : Fin r → Fin n → ℕ), (∀ i, i ∉ xs → bN i = 0) ∧ (∀ m i, i ∉ xs → a m i = 0) ∧
      ∀ m i, ((a m i : ℕ) : ℤ) = e m i + (bN i : ℤ) := by
  classical
  let N : ℕ := ∑ m, ∑ i, (e m i).natAbs
  let bN : Fin n → ℕ := fun i => if i ∈ xs then N else 0
  have hae : ∀ m i, 0 ≤ e m i + (bN i : ℤ) := by
    intro m i
    by_cases hi : i ∈ xs
    · have h1 : (e m i).natAbs ≤ N :=
        le_trans (Finset.single_le_sum (f := fun i => (e m i).natAbs) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)) (Finset.single_le_sum (f := fun m => ∑ i, (e m i).natAbs)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ m))
      have h1' : ((e m i).natAbs : ℤ) ≤ (N : ℤ) := by exact_mod_cast h1
      have h2 : -(e m i) ≤ ((e m i).natAbs : ℤ) := by
        have := Int.le_natAbs (a := -(e m i))
        rwa [Int.natAbs_neg] at this
      have hb : (bN i : ℤ) = N := by simp [bN, hi]
      rw [hb]
      linarith
    · simp [bN, hi, he0 m i hi]
  refine ⟨bN, fun m i => (e m i + (bN i : ℤ)).toNat, fun i hi => if_neg hi, fun m i hi => ?_,
    fun m i => Int.toNat_of_nonneg (hae m i)⟩
  simp [bN, hi, he0 m i hi]

theorem seminorm_sum_laurent_eq_of_isNear {π : IdealSheaf k K} {U : PointSpace k K} (c : ZariskiChart p π U) (P Q : UntiltPoint V k K' t)
    (j j' : c.S →+* WittVector p O) (τ τ' : Fin c.n → O)
    (hlP : IsChartLift c (IsScalarTower.toAlgHom k K K') P j τ)
    (hlQ : IsChartLift c (IsScalarTower.toAlgHom k K K') Q j' τ') (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V c.C j j')
    (hd1 : (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c.C j j' : ℝ) < 1)
    (hxP : ∀ i ∈ c.C.xs, IsUnitIn P.R (algebraMap K K' ((c.xA i : c.A) : K)))
    (hxQ : ∀ i ∈ c.C.xs, IsUnitIn Q.R (algebraMap K K' ((c.xA i : c.A) : K)))
    (r : ℕ) (cf : Fin r → c.A) (e : Fin r → Fin c.n → ℤ) (lam : ℝ) (he0 : ∀ m i, i ∉ c.C.xs → e m i = 0)
    (hlam : 0 < lam) (hle : ∀ m, P.seminorm (coordinateMonomial (K' := K') c (e m)) ≤ lam)
    (hPg : P.seminorm (∑ m, chartElement (K' := K') c (cf m) * coordinateMonomial (K' := K') c (e m)) = lam) :
    Q.seminorm (∑ m, chartElement (K' := K') c (cf m) * coordinateMonomial (K' := K') c (e m)) = lam := by
  have hN := ChartDistanceProperties.untiltNormIsValuation V
  obtain ⟨bN, a, hbN0, ha0, hae⟩ := exists_nat_exponents_eq_add_shift c.C.xs e he0
  choose s hs using fun m => Ideal.Quotient.mk_surjective (c.fch.ι (cf m))
  have hx0 : ∀ i ∈ c.C.xs, algebraMap K K' ((c.xA i : c.A) : K) ≠ 0 := fun i hi => (hxP i hi).2.1
  have hbz : ∀ i, i ∉ c.C.xs → ((bN i : ℕ) : ℤ) = 0 := fun i hi => by rw [hbN0 i hi]; rfl
  set xb : K' := coordinateMonomial (K' := K') c (fun i => (bN i : ℤ)) with hxb
  have hmono : ∀ m, chartElement (K' := K') c (∏ i, c.xA i ^ a m i) = coordinateMonomial (K' := K') c (e m) * xb := by
    intro m
    rw [← coordinateMonomial_natCast_eq_chartElement_prod, hxb, coordinateMonomial_mul c hx0 (he0 m) hbz]
    congr 1
    funext i
    exact hae m i
  have hbmono : chartElement (K' := K') c (∏ i, c.xA i ^ bN i) = xb := (coordinateMonomial_natCast_eq_chartElement_prod c bN).symm
  set g : K' := ∑ m, chartElement (K' := K') c (cf m) * coordinateMonomial (K' := K') c (e m) with hg
  set sh : c.S := ∑ m, s m * ∏ i, c.C.coord i ^ a m i with hshdef
  set ah : c.A := ∑ m, cf m * ∏ i, c.xA i ^ a m i with hahdef
  have hshmk : Ideal.Quotient.mk _ sh = c.fch.ι ah := by
    rw [hshdef, hahdef, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, map_mul, hs m, toQuotient_prod_coordinate_pow c (a m) (ha0 m)]
  have hsh : chartElement (K' := K') c ah = g * xb := by
    rw [hahdef, chartElement_eq_ringHom_apply, map_sum, hg, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, ← chartElement_eq_ringHom_apply, ← chartElement_eq_ringHom_apply, hmono m, mul_assoc]
  have hgP : g ∈ P.R := Subalgebra.sum_mem _ fun m _ =>
    P.R.mul_mem (valuation_chartElement_eq_untiltNorm hN hlP (cf m) (s m) (hs m)).1 (coordinateMonomial_mem_of_isUnitIn c hxP (he0 m))
  have hgQ : g ∈ Q.R := Subalgebra.sum_mem _ fun m _ =>
    Q.R.mul_mem (valuation_chartElement_eq_untiltNorm hN hlQ (cf m) (s m) (hs m)).1 (coordinateMonomial_mem_of_isUnitIn c hxQ (he0 m))
  have hbP : xb ∈ P.R := coordinateMonomial_mem_of_isUnitIn c hxP hbz
  have hbQ : xb ∈ Q.R := coordinateMonomial_mem_of_isUnitIn c hxQ hbz
  have hd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c.C j j' < 1 := by exact_mod_cast hd1
  have hdt := fun i (hi : i ∈ c.C.xs) => untiltNorm_sub_lt_and_valuation_eq_of_chartDistance_lt_one hN hlP.2.1 hlQ.2.1 Q.dist (lift_definingEquation_mem_span_untiltGenerator hlQ) hd hi
  set β : ℝ≥0 := ∏ i, V.v (τ i) ^ bN i with hβ
  have hβpos : 0 < β := Finset.prod_pos fun i _ => by
    by_cases hi : i ∈ c.C.xs
    · exact pow_pos (valuation_pos_of_isLift_of_mem_logCoords hlP.2.1 hi) _
    · rw [hbN0 i hi, pow_zero]
      exact one_pos
  have hβP : P.seminorm xb = β := by
    rw [← hbmono, (valuation_chartElement_eq_untiltNorm hN hlP _ _ (toQuotient_prod_coordinate_pow c bN hbN0).symm).2, untiltNorm_lift_prod_coord_pow hN P.dist hlP.2.1 bN hbN0]
  have hβQ : Q.seminorm xb = β := by
    rw [← hbmono, (valuation_chartElement_eq_untiltNorm hN hlQ _ _ (toQuotient_prod_coordinate_pow c bN hbN0).symm).2, untiltNorm_lift_prod_coord_pow hN Q.dist hlQ.2.1 bN hbN0, hβ]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ c.C.xs
    · rw [(hdt i hi).2]
    · rw [hbN0 i hi, pow_zero, pow_zero]
  set Λ : ℝ≥0 := untiltNorm V P.ξ (j sh) with hΛ
  have hΛr : (Λ : ℝ) = lam * β := by
    rw [hΛ, ← (valuation_chartElement_eq_untiltNorm hN hlP ah sh hshmk).2, hsh, valuation_mul_of_mem hN P hgP hbP, hβP, hPg]
  have hΛpos : 0 < Λ := by
    have : (0 : ℝ) < Λ := by
      rw [hΛr]
      exact mul_pos hlam (NNReal.coe_pos.2 hβpos)
    exact_mod_cast this
  have hle' : ∀ m, ∏ i, V.v (τ i) ^ a m i ≤ Λ := by
    intro m
    have h1 : P.seminorm (chartElement (K' := K') c (∏ i, c.xA i ^ a m i)) = ((∏ i, V.v (τ i) ^ a m i : ℝ≥0) : ℝ) := by
      rw [(valuation_chartElement_eq_untiltNorm hN hlP _ _ (toQuotient_prod_coordinate_pow c (a m) (ha0 m)).symm).2, untiltNorm_lift_prod_coord_pow hN P.dist hlP.2.1 (a m) (ha0 m)]
    have h2 : P.seminorm (chartElement (K' := K') c (∏ i, c.xA i ^ a m i)) ≤ lam * β := by
      rw [hmono m, valuation_mul_of_mem hN P (coordinateMonomial_mem_of_isUnitIn c hxP (he0 m)) hbP, hβP]
      exact mul_le_mul_of_nonneg_right (hle m) (NNReal.coe_nonneg _)
    have h3 : ((∏ i, V.v (τ i) ^ a m i : ℝ≥0) : ℝ) ≤ Λ := by
      rw [← h1, hΛr]
      exact h2
    exact_mod_cast h3
  have hUntiltNormSumEq := untiltNorm_lift_sum_eq_of_isNear hN hlP.2.1 hlQ.2.1 P.dist Q.dist hsc (fun i hi => (hdt i hi).1)
    (fun i hi => (hdt i hi).2) s a ha0 Λ hΛpos hle' rfl
  have hQ : Q.seminorm g * β = lam * β := by
    rw [← hβQ, ← valuation_mul_of_mem hN Q hgQ hbQ, ← hsh, (valuation_chartElement_eq_untiltNorm hN hlQ ah sh hshmk).2, hUntiltNormSumEq, hΛr, hβQ]
  exact mul_right_cancel₀ (NNReal.coe_ne_zero.2 hβpos.ne') hQ
end

variable (k : Type u) [CommRing k]

theorem laurentPolynomialValueConstOnBall : LaurentPolynomialValueConstOnBall k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V mt t _ π U c P Q j j' τ τ' hlP hlQ hsc hd1 hxP hxQ r cf e lam he0 hlam
    hle hPg
  exact seminorm_sum_laurent_eq_of_isNear c P Q j j' τ τ' hlP hlQ hsc hd1 hxP hxQ r cf e lam he0 hlam hle hPg

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SaturatedMonomialAlgebra

import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.OpenBallMonomialNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.BallPointsFromFormalExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)

noncomputable def untiltNormMonoidHom (ξ : WittVector p O) (hξ : IsDistinguished V ξ) : WittVector p O →* NNReal where
  toFun := untiltNorm V ξ
  map_one' := (ChartDistanceProperties.untiltNormIsValuation V ξ hξ).2.2.2.2.2.2.2.2.2.1 1 isUnit_one
  map_mul' := (ChartDistanceProperties.untiltNormIsValuation V ξ hξ).2.1

theorem untiltNorm_neg {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x : WittVector p O) :
    untiltNorm V ξ (-x) = untiltNorm V ξ x := by
  obtain ⟨-, hmul, -, -, -, -, -, -, -, hunit, -⟩ := ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  rw [neg_eq_neg_one_mul, hmul, hunit _ isUnit_one.neg, one_mul]

theorem untiltNorm_add_eq_of_lt {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {a b : WittVector p O}
    (h : untiltNorm V ξ a < untiltNorm V ξ b) : untiltNorm V ξ (a + b) = untiltNorm V ξ b := by
  obtain ⟨-, -, hadd, -⟩ := ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  apply le_antisymm
  · exact (hadd a b).trans (max_le h.le le_rfl)
  · have h2 := hadd (a + b) (-a)
    rw [add_neg_cancel_comm, untiltNorm_neg V hξ] at h2
    rcases le_max_iff.1 h2 with h3 | h3
    · exact h3
    · exact absurd h (not_lt.2 h3)

theorem untiltNorm_congr_of_span_eq {ξ ξ' : WittVector p O} (h : Ideal.span {ξ} = Ideal.span {ξ'}) (x : WittVector p O) :
    untiltNorm V ξ x = untiltNorm V ξ' x := by
  unfold untiltNorm
  congr 2
  ext c
  show x ∈ Ideal.span ({_, ξ} : Set (WittVector p O)) ↔ x ∈ Ideal.span ({_, ξ'} : Set (WittVector p O))
  rw [Ideal.span_insert, Ideal.span_insert, h]

theorem untiltNorm_map_prod_coord_pow_exponent {n : ℕ} {S : Type*} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    (g : S →+* WittVector p O) (τ : Fin n → O) (h : ∀ i ∈ C.xs, untiltNorm V ξ (g (C.coord i)) = V.v (τ i)) :
    untiltNorm V ξ (g (∏ i, C.coord i ^ C.α i)) = V.v (∏ i, τ i ^ C.α i) := by
  have e : untiltNorm V ξ (g (∏ i, C.coord i ^ C.α i)) = untiltNormMonoidHom V ξ hξ (g (∏ i, C.coord i ^ C.α i)) := rfl
  rw [e, map_prod, map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, map_pow, map_pow]
  by_cases hi : i ∈ C.xs
  · exact congrArg (· ^ C.α i) (h i hi)
  · rw [C.α_zero i hi, pow_zero, pow_zero]

theorem untiltNorm_lift_coord {n : ℕ} {S : Type*} [CommRing S] {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {j : S →+* WittVector p O}
    {τ : Fin n → O} (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (i : Fin n) (hi : i ∈ C.xs) :
    untiltNorm V ξ (j (C.coord i)) = V.v (τ i) := by
  obtain ⟨hTm, hmul, -, -, -, -, -, -, -, hunit, -⟩ := ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  obtain ⟨w, hw, e⟩ := hj.1 i hi
  rw [e, hmul, hTm, hunit w hw, mul_one]

theorem v_ne_zero_of_isLift {n : ℕ} {S : Type*} [CommRing S] {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {j : S →+* WittVector p O}
    {τ : Fin n → O} (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ) (i : Fin n) (hi : i ∈ C.xs) : V.v (τ i) ≠ 0 := by
  intro h0
  have h1 : τ i = 0 := V.eq_zero _ h0
  apply hj.2.1
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h1]; exact zero_pow (by have := C.α_pos i hi; omega))

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem toQuotient_prod_coordinate_pow_exponent {π : IdealSheaf k K} {U : PointSpace k K} (c : ZariskiChart p π U) :
    c.fch.ι (∏ i, c.xA i ^ c.C.α i) = Ideal.Quotient.mk _ (∏ i, c.C.coord i ^ c.C.α i) := by
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, map_pow]
  by_cases hi : i ∈ c.C.xs
  · rw [c.hx i]
  · rw [c.C.α_zero i hi, pow_zero, pow_zero]

theorem seminorm_eq_untiltNorm_lift (hCy : UntiltFieldIsValued V) {π : IdealSheaf k K} {U : PointSpace k K} {c : ZariskiChart p π U} {ι : K →ₐ[k] K'}
    {P : UntiltPoint V k K' t} {j : c.S →+* WittVector p O} {τ : Fin c.n → O} (hP : IsChartLift c ι P j τ) (a : c.A) (s : c.S)
    (hs : Ideal.Quotient.mk _ s = c.fch.ι a) :
    P.seminorm (ι ((a : c.A) : K)) = (untiltNorm V P.ξ (j s) : ℝ) := by
  obtain ⟨h, hη⟩ := hP.2.2 a s hs
  obtain ⟨h1, -, -, -, -, h6, -⟩ := hCy P.ξ P.dist
  unfold UntiltPoint.seminorm
  rw [dif_pos h, ← hη, h6, h1]

theorem span_lift_definingEquation_eq_span_untiltGenerator (hCy : UntiltFieldIsValued V) {π : IdealSheaf k K} {U : PointSpace k K} {c : ZariskiChart p π U} {ι : K →ₐ[k] K'}
    {P : UntiltPoint V k K' t} {j : c.S →+* WittVector p O} {τ : Fin c.n → O} (hP : IsChartLift c ι P j τ) :
    Ideal.span {j (c.C.definingEquation p)} = Ideal.span {P.ξ} := by
  obtain ⟨-, hdom, -⟩ := hCy P.ξ P.dist
  have hσ : Ideal.Quotient.mk (Ideal.span {c.C.definingEquation p}) (c.C.definingEquation p) = c.fch.ι 0 := by
    rw [map_zero, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl
  obtain ⟨h, hη⟩ := hP.2.2 0 (c.C.definingEquation p) hσ
  have h0 : (⟨_, h⟩ : P.R) = 0 := Subtype.ext (by simp)
  rw [h0, map_zero] at hη
  have hmk : Ideal.Quotient.mk (Ideal.span {P.ξ}) (j (c.C.definingEquation p)) = 0 :=
    IsFractionRing.injective (UntiltRing V P.ξ) (UntiltField V P.ξ) (by rw [hη, map_zero])
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hmk
  obtain ⟨a, ha⟩ := hmk
  have hu : IsUnit a := isUnitOfDistinguishedDvd V P.ξ _ a P.dist
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.liftEquationIsDistinguished_of_isDistinguishedSubTeichmuller (n := c.n) (S := c.S) (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isDistinguishedSubTeichmuller V) c.C j τ hP.2.1)
    (by rw [← ha, mul_comm])
  rw [← ha, mul_comm, Ideal.span_singleton_mul_right_unit hu]

end

theorem monomialNormConstOnOpenBall (k : Type u) [CommRing k] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveReflexivity.MonomialNormConstOnOpenBall k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V mt t hCy π U c P Q j j' τ τ' hP hQ _ hd
  have eP := seminorm_eq_untiltNorm_lift hCy hP _ _ (toQuotient_prod_coordinate_pow_exponent c).symm
  have eQ := seminorm_eq_untiltNorm_lift hCy hQ _ _ (toQuotient_prod_coordinate_pow_exponent c).symm
  simp only [IsScalarTower.coe_toAlgHom'] at eP eQ
  rw [eP, eQ, untiltNorm_map_prod_coord_pow_exponent V c.C P.dist j τ (fun i hi => untiltNorm_lift_coord V hP.2.1 P.dist i hi)]
  congr 1
  refine untiltNorm_map_prod_coord_pow_exponent V c.C Q.dist j' τ fun i hi => ?_
  have hspan := span_lift_definingEquation_eq_span_untiltGenerator hCy hQ
  have hd' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c.C j j' < 1 := by exact_mod_cast hd
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance at hd'
  have hi' := (Finset.sup_lt_iff (by simp)).1 hd' i (Finset.mem_univ i)
  simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.logFactor, if_pos hi] at hi'
  rw [untiltNorm_congr_of_span_eq V hspan, untiltNorm_congr_of_span_eq V hspan, untiltNorm_lift_coord V hP.2.1 Q.dist i hi] at hi'
  have hpos : 0 < V.v (τ i) := pos_iff_ne_zero.2 (v_ne_zero_of_isLift V hP.2.1 i hi)
  have hlt : untiltNorm V Q.ξ (j' (c.C.coord i) - j (c.C.coord i)) < untiltNorm V Q.ξ (j (c.C.coord i)) := by
    rw [untiltNorm_lift_coord V hP.2.1 Q.dist i hi]; exact (div_lt_one hpos).1 hi'
  have := untiltNorm_add_eq_of_lt V Q.dist hlt
  rw [sub_add_cancel, untiltNorm_lift_coord V hP.2.1 Q.dist i hi] at this
  exact this

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift

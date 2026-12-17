import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryIdealNorm.MonomialNormConstancy
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.UntiltNormOfLift
open scoped BigOperators
section
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.untiltNormMonoidHom (ξ : WittVector p O) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) : WittVector p O →* NNReal where
  toFun := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ
  map_one' := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ).2.2.2.2.2.2.2.2.2.1 1 isUnit_one
  map_mul' := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ).2.1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.untiltNorm_neg {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (x : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (-x) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x := by
  obtain ⟨-, hmul, -, -, -, -, -, -, -, hunit, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  rw [neg_eq_neg_one_mul, hmul, hunit _ isUnit_one.neg, one_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.untiltNorm_add_eq_of_lt {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {a b : WittVector p O}
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ a < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ b) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (a + b) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ b := by
  obtain ⟨-, -, hadd, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  apply le_antisymm
  · exact (hadd a b).trans (max_le h.le le_rfl)
  · have h2 := hadd (a + b) (-a)
    rw [add_neg_cancel_comm, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.untiltNorm_neg V hξ] at h2
    rcases le_max_iff.1 h2 with h3 | h3
    · exact h3
    · exact absurd h (not_lt.2 h3)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.untiltNorm_congr_of_span_eq {ξ ξ' : WittVector p O} (h : Ideal.span {ξ} = Ideal.span {ξ'}) (x : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' x := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm
  congr 2
  ext c
  show x ∈ Ideal.span ({_, ξ} : Set (WittVector p O)) ↔ x ∈ Ideal.span ({_, ξ'} : Set (WittVector p O))
  rw [Ideal.span_insert, Ideal.span_insert, h]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.untiltNorm_map_prod_coord_pow_exponent {n : ℕ} {S : Type*} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ)
    (g : S →+* WittVector p O) (τ : Fin n → O) (h : ∀ i ∈ C.xs, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (g (C.coord i)) = V.v (τ i)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (g (∏ i, C.coord i ^ C.α i)) = V.v (∏ i, τ i ^ C.α i) := by
  have e : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (g (∏ i, C.coord i ^ C.α i)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.untiltNormMonoidHom V ξ hξ (g (∏ i, C.coord i ^ C.α i)) := rfl
  rw [e, map_prod, map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, map_pow, map_pow]
  by_cases hi : i ∈ C.xs
  · exact congrArg (· ^ C.α i) (h i hi)
  · rw [C.α_zero i hi, pow_zero, pow_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.untiltNorm_lift_coord {n : ℕ} {S : Type*} [CommRing S] {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j : S →+* WittVector p O}
    {τ : Fin n → O} (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (i : Fin n) (hi : i ∈ C.xs) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (j (C.coord i)) = V.v (τ i) := by
  obtain ⟨hTm, hmul, -, -, -, -, -, -, -, hunit, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  obtain ⟨w, hw, e⟩ := hj.1 i hi
  rw [e, hmul, hTm, hunit w hw, mul_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.v_ne_zero_of_isPointLift {n : ℕ} {S : Type*} [CommRing S] {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j : S →+* WittVector p O}
    {τ : Fin n → O} (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ) (i : Fin n) (hi : i ∈ C.xs) : V.v (τ i) ≠ 0 := by
  intro h0
  have h1 : τ i = 0 := V.eq_zero _ h0
  apply hj.2.1
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h1]; exact zero_pow (by have := C.α_pos i hi; omega))

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.seminorm_eq_untiltNorm_lift (hCy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K} {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U} {ι : K →ₐ[k] K'}
    {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'} {j : c.S →+* WittVector p O} {τ : Fin c.n → O} (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsChartLift c ι P j τ) (s : c.S) :
    P.seminorm (ι ((c.σ s : c.A) : K)) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V P.ξ (j s) : ℝ) := by
  obtain ⟨h, hη⟩ := hP.2.2 s
  obtain ⟨h1, -, -, -, -, h6, -⟩ := hCy P.ξ P.dist
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm
  rw [dif_pos h, ← hη, h6, h1]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.span_lift_definingEquation_eq_span_untiltGenerator (hCy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K} {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U} {ι : K →ₐ[k] K'}
    {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'} {j : c.S →+* WittVector p O} {τ : Fin c.n → O} (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsChartLift c ι P j τ) :
    Ideal.span {j (c.C.equation p)} = Ideal.span {P.ξ} := by
  obtain ⟨-, hdom, -⟩ := hCy P.ξ P.dist
  have hσ : c.σ (c.C.equation p) = 0 := by
    rw [← RingHom.mem_ker, c.ker]; exact Ideal.subset_span rfl
  obtain ⟨h, hη⟩ := hP.2.2 (c.C.equation p)
  have h0 : (⟨_, h⟩ : P.R) = 0 := Subtype.ext (by simp [hσ])
  rw [h0, map_zero] at hη
  have hmk : Ideal.Quotient.mk (Ideal.span {P.ξ}) (j (c.C.equation p)) = 0 :=
    IsFractionRing.injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ) (by rw [hη, map_zero])
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hmk
  obtain ⟨a, ha⟩ := hmk
  have hu : IsUnit a := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isUnitOfDistinguishedDvd V P.ξ _ a P.dist (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V c.n c.S c.C j τ hP.2.1)
    (by rw [← ha, mul_comm])
  rw [← ha, mul_comm, Ideal.span_singleton_mul_right_unit hu]

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.monomialNormConstOnOpenBall (k : Type u) [CommRing k] : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryIdealNorm.MonomialNormConstOnOpenBall k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V _ hCy π U c P Q j j' τ τ' hP hQ _ hd
  have eP := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.seminorm_eq_untiltNorm_lift hCy hP (∏ i, c.C.coord i ^ c.C.α i)
  have eQ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.seminorm_eq_untiltNorm_lift hCy hQ (∏ i, c.C.coord i ^ c.C.α i)
  simp only [IsScalarTower.coe_toAlgHom'] at eP eQ
  rw [eP, eQ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.untiltNorm_map_prod_coord_pow_exponent V c.C P.dist j τ (fun i hi => _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.untiltNorm_lift_coord V hP.2.1 P.dist i hi)]
  congr 1
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.untiltNorm_map_prod_coord_pow_exponent V c.C Q.dist j' τ fun i hi => ?_
  have hspan := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.span_lift_definingEquation_eq_span_untiltGenerator hCy hQ
  have hd' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V c.C j j' < 1 := by exact_mod_cast hd
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist at hd'
  have hi' := (Finset.sup_lt_iff (by simp)).1 hd' i (Finset.mem_univ i)
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, if_pos hi] at hi'
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.untiltNorm_congr_of_span_eq V hspan, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.untiltNorm_congr_of_span_eq V hspan, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.untiltNorm_lift_coord V hP.2.1 Q.dist i hi] at hi'
  have hpos : 0 < V.v (τ i) := pos_iff_ne_zero.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.v_ne_zero_of_isPointLift V hP.2.1 i hi)
  have hlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V Q.ξ (j' (c.C.coord i) - j (c.C.coord i)) < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V Q.ξ (j (c.C.coord i)) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.untiltNorm_lift_coord V hP.2.1 Q.dist i hi]; exact (div_lt_one hpos).1 hi'
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.untiltNorm_add_eq_of_lt V Q.dist hlt
  rw [sub_add_cancel, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.untiltNorm_lift_coord V hP.2.1 Q.dist i hi] at this
  exact this

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.UntiltNormOfLift

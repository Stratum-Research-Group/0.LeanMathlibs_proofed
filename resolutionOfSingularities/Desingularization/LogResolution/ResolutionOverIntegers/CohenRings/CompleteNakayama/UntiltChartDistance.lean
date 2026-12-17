import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FormalExpansionMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.CorrespondenceDistance
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.CorrespondenceExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.CorrespondenceNearTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TeichmullerLift
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CorrespondenceChartIndependence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis NNReal
universe u w

def tiltChart {p n : ℕ} {S : Type w} [CommRing S] (C : StrictLogChart p n S) : StrictLogChart p n S := { C with g := 0 }

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.ChartDistance
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison NNReal
universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable (V : PerfectCompleteValuation p O)

theorem untiltNorm_congr {ξ ξ' : WittVector p O} (h : Ideal.span {ξ} = Ideal.span {ξ'}) (x : WittVector p O) :
    untiltNorm V ξ x = untiltNorm V ξ' x := by
  unfold untiltNorm
  have : ∀ c : O, Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) =
      Ideal.span ({WittVector.teichmuller p c, ξ'} : Set (WittVector p O)) := by
    intro c
    rw [Ideal.span_insert, Ideal.span_insert, h]
  simp only [this]

theorem span_singleton_isUnit_mul {u ξ : WittVector p O} (hu : IsUnit u) : Ideal.span {u * ξ} = Ideal.span {ξ} := by
  obtain ⟨u, rfl⟩ := hu
  exact Ideal.span_singleton_mul_left_unit u.isUnit ξ

noncomputable def untiltNormMonoidHom {ξ : WittVector p O} (hξ : IsDistinguished V ξ) : WittVector p O →* ℝ≥0 where
  toFun := untiltNorm V ξ
  map_one' := ((ChartDistanceProperties.untiltNormIsValuation V) ξ hξ).2.2.2.2.2.2.2.2.2.1 1 isUnit_one
  map_mul' := ((ChartDistanceProperties.untiltNormIsValuation V) ξ hξ).2.1

theorem untiltNorm_prod {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {ι : Type*} (s : Finset ι) (f : ι → WittVector p O) :
    untiltNorm V ξ (∏ i ∈ s, f i) = ∏ i ∈ s, untiltNorm V ξ (f i) :=
  map_prod (untiltNormMonoidHom V hξ) f s

theorem untiltNorm_pow {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x : WittVector p O) (k : ℕ) :
    untiltNorm V ξ (x ^ k) = untiltNorm V ξ x ^ k :=
  map_pow (untiltNormMonoidHom V hξ) x k

theorem mem_span_of_mul_mem_of_untiltNorm_ne_zero {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {a x : WittVector p O} (ha : untiltNorm V ξ a ≠ 0)
    (h : a * x ∈ Ideal.span {ξ}) : x ∈ Ideal.span {ξ} := by
  obtain ⟨-, hmul, -, -, hzero, -⟩ := (ChartDistanceProperties.untiltNormIsValuation V) ξ hξ
  rw [← hzero] at h ⊢
  rw [hmul] at h
  exact (mul_eq_zero.1 h).resolve_left ha

theorem isDistinguished_p : IsDistinguished V (p : WittVector p O) :=
  ⟨0, 1, by simp [map_zero], isUnit_one, by simp [WittVector.teichmuller_zero]⟩

theorem v_le_of_mem_span_singleton {x c : O} (h : x ∈ Ideal.span {c}) : V.v x ≤ V.v c := by
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 h
  rw [map_mul]
  exact mul_le_of_le_one_left (by positivity) (V.le_one d)

theorem untiltNorm_p (x : WittVector p O) : untiltNorm V (p : WittVector p O) x = V.v (WittVector.constantCoeff x) := by
  obtain ⟨-, -, -, hle, -, -, -, -, hex, -⟩ := (ChartDistanceProperties.untiltNormIsValuation V) (p : WittVector p O) (isDistinguished_p V)
  obtain ⟨c0, hc0⟩ := hex x
  apply le_antisymm
  · rw [hle]
    apply EveryPointCorrespondsToTilt.mem_span_teichmuller_natCast_of_constantCoeff_mem
    exact Ideal.mem_span_singleton_self _
  · rw [hc0]
    have : x ∈ Ideal.span ({WittVector.teichmuller p c0, (p : WittVector p O)} : Set (WittVector p O)) :=
      (hle x c0).1 hc0.le
    exact v_le_of_mem_span_singleton V (EveryPointCorrespondsToTilt.constantCoeff_mem_span_of_mem_span_teichmuller_natCast c0 x this)

variable {n : ℕ} {S : Type w} [CommRing S]

theorem untiltNorm_one {ξ : WittVector p O} (hξ : IsDistinguished V ξ) : untiltNorm V ξ 1 = 1 :=
  ((ChartDistanceProperties.untiltNormIsValuation V) ξ hξ).2.2.2.2.2.2.2.2.2.1 1 isUnit_one

theorem untiltNorm_coord_of_isLift {C : StrictLogChart p n S} {j : S →+* WittVector p O} {τ₀ : Fin n → O} (hj : IsLift V C j τ₀)
    {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {i : Fin n} (hi : i ∈ C.xs) : untiltNorm V ξ (j (C.coord i)) = V.v (τ₀ i) := by
  obtain ⟨hT, hmul, -, -, -, -, -, -, -, hunit, -⟩ := (ChartDistanceProperties.untiltNormIsValuation V) ξ hξ
  obtain ⟨w, hw, hjw⟩ := hj.1 i hi
  rw [hjw, hmul, hT, hunit w hw, mul_one]

theorem ne_zero_of_isLift_of_mem_logCoords {C : StrictLogChart p n S} {j : S →+* WittVector p O} {τ₀ : Fin n → O} (hj : IsLift V C j τ₀)
    {i : Fin n} (hi : i ∈ C.xs) : τ₀ i ≠ 0 := by
  intro h
  apply hj.2.1
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [h]; exact zero_pow (by have := C.α_pos i hi; omega)

theorem untiltNorm_monomial_of_isLift {C : StrictLogChart p n S} {j : S →+* WittVector p O} {τ₀ : Fin n → O} (hj : IsLift V C j τ₀)
    {ξ : WittVector p O} (hξ : IsDistinguished V ξ) :
    untiltNorm V ξ (j (∏ i, C.coord i ^ C.α i)) = V.v (∏ i, τ₀ i ^ C.α i) := by
  rw [map_prod, untiltNorm_prod V hξ, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, untiltNorm_pow V hξ, map_pow]
  by_cases hi : i ∈ C.xs
  · rw [untiltNorm_coord_of_isLift V hj hξ hi]
  · rw [C.α_zero i hi, pow_zero, pow_zero]

theorem untiltNorm_monomial_ne_zero_of_isLift {C : StrictLogChart p n S} {j : S →+* WittVector p O} {τ₀ : Fin n → O} (hj : IsLift V C j τ₀)
    {ξ : WittVector p O} (hξ : IsDistinguished V ξ) : untiltNorm V ξ (j (∏ i, C.coord i ^ C.α i)) ≠ 0 := by
  rw [untiltNorm_monomial_of_isLift V hj hξ]; intro h; exact hj.2.1 (V.eq_zero _ h)

theorem untiltNorm_logFactor_ne_zero {C : StrictLogChart p n S} {j : S →+* WittVector p O} {τ₀ : Fin n → O} (hj : IsLift V C j τ₀)
    {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (i : Fin n) : untiltNorm V ξ (j (C.logFactor i)) ≠ 0 := by
  unfold StrictLogChart.logFactor
  split_ifs with hi
  · rw [untiltNorm_coord_of_isLift V hj hξ hi]; intro h; exact ne_zero_of_isLift_of_mem_logCoords V hj hi (V.eq_zero _ h)
  · rw [map_one, untiltNorm_one V hξ]; exact one_ne_zero

theorem chartDistance_congr {C : StrictLogChart p n S} (j j' j'' : S →+* WittVector p O) (hd : IsDistinguished V (j'' (C.definingEquation p)))
    (hsp : Ideal.span {j' (C.definingEquation p)} = Ideal.span {j'' (C.definingEquation p)})
    (hc : ∀ s, j' s - j'' s ∈ Ideal.span {j'' (C.definingEquation p)}) : chartDistance V C j j' = chartDistance V C j j'' := by
  obtain ⟨-, -, -, -, -, -, hcongr, -⟩ := (ChartDistanceProperties.untiltNormIsValuation V) _ hd
  unfold chartDistance
  simp only [untiltNorm_congr V hsp]
  congr 1; funext i
  rw [hcongr (j' (C.coord i) - j (C.coord i)) (j'' (C.coord i) - j (C.coord i))]
  rw [show j' (C.coord i) - j (C.coord i) - (j'' (C.coord i) - j (C.coord i)) = j' (C.coord i) - j'' (C.coord i) by ring]
  exact hc _

omit [Fact p.Prime] [CharP O p] [PerfectRing O p] in
theorem definingEquation_eq_of_cofactor_eq_zero {C : StrictLogChart p n S} (hg : C.g = 0) : C.definingEquation p = (p : S) := by
  simp [StrictLogChart.definingEquation, hg]

theorem chartDistance_eq_tiltDist_of_cofactor_eq_zero {C : StrictLogChart p n S} (hg : C.g = 0) (j j' : S →+* WittVector p O) :
    chartDistance V C j j' = tiltDist V C (WittVector.constantCoeff.comp j) (WittVector.constantCoeff.comp j') := by
  unfold chartDistance tiltDist
  congr 1; funext i
  rw [definingEquation_eq_of_cofactor_eq_zero hg, map_natCast, untiltNorm_p, untiltNorm_p]
  simp [map_sub]

theorem v_constantCoeff_lt_one_of_isDistinguished {ξ : WittVector p O} (hξ : IsDistinguished V ξ) : V.v (WittVector.constantCoeff ξ) < 1 := by
  obtain ⟨a, w, ha, -, rfl⟩ := hξ
  rw [map_add, map_mul, PowerSeriesReductionMap.constantCoeff_teichmuller, PowerSeriesReductionMap.constantCoeff_p_eq_zero, zero_mul, add_zero]; exact ha

theorem v_constantCoeff_lt_one_of_untiltNorm_lt_one {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {x : WittVector p O} (hx : untiltNorm V ξ x < 1) :
    V.v (WittVector.constantCoeff x) < 1 := by
  obtain ⟨-, -, -, hle, -, -, -, -, hex, -⟩ := (ChartDistanceProperties.untiltNormIsValuation V) ξ hξ
  obtain ⟨c0, hc0⟩ := hex x
  have hm := (hle x c0).1 hc0.le
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 hm
  rw [← hab, map_add, map_mul, map_mul, PowerSeriesReductionMap.constantCoeff_teichmuller]
  refine lt_of_le_of_lt (V.v.map_add _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (V.le_one _)) (by rw [← hc0]; exact hx)
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (V.le_one _)) (v_constantCoeff_lt_one_of_isDistinguished V hξ)

theorem untiltNorm_sub_constantCoeff_le_ballRadius {ε : Fin n → O} {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
    (hψ : IsOpenUnitBallPoint V ε ψ)
    {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (g : MvPowerSeries (Fin n) (WittVector p O)) :
    untiltNorm V ξ (ψ g - MvPowerSeries.constantCoeff g) ≤ ballRadius V ε := by
  have h := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.normLeBallRadiusOfConstantCoeffZero V n
    (g - algebraMap (WittVector p O) _ (MvPowerSeries.constantCoeff g)) ε ψ ξ
    (by simp [MvPowerSeries.algebraMap_apply]) hψ hξ
  rwa [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at h

noncomputable def constantCoeffAlgHom : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O :=
  { (MvPowerSeries.constantCoeff : MvPowerSeries (Fin n) (WittVector p O) →+* WittVector p O) with
    commutes' := fun r => by simp [MvPowerSeries.algebraMap_apply] }

theorem constantCoeffAlgHom_apply (g : MvPowerSeries (Fin n) (WittVector p O)) : constantCoeffAlgHom g = MvPowerSeries.constantCoeff g := rfl

theorem isOpenUnitBallPoint_constantCoeffAlgHom : IsOpenUnitBallPoint V (fun _ : Fin n => (0 : O)) constantCoeffAlgHom :=
  ⟨fun _ => by simp, fun i => by simp [constantCoeffAlgHom_apply, WittVector.teichmuller_zero]⟩

theorem ballRadius_eq_zero_of_forall {ε : Fin n → O} (h : ∀ i, V.v (ε i) = 0) : ballRadius V ε = 0 :=
  le_antisymm (Finset.sup_le fun i _ => le_of_eq (h i)) (by positivity)

theorem untiltNorm_sub_le {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x y : WittVector p O) :
    untiltNorm V ξ (x - y) ≤ max (untiltNorm V ξ x) (untiltNorm V ξ y) := by
  obtain ⟨-, hmul, hadd, -, -, -, -, -, -, hunit, -⟩ := (ChartDistanceProperties.untiltNormIsValuation V) ξ hξ
  have : untiltNorm V ξ (-y) = untiltNorm V ξ y := by
    rw [show -y = (-1 : WittVector p O) * y by ring, hmul, hunit _ isUnit_one.neg, one_mul]
  rw [sub_eq_add_neg, ← this]; exact hadd _ _

theorem untiltNorm_eq_zero_of_mem_span {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {x : WittVector p O}
    (hx : x ∈ Ideal.span {ξ}) :
    untiltNorm V ξ x = 0 := (((ChartDistanceProperties.untiltNormIsValuation V) ξ hξ).2.2.2.2.1 x).2 hx

theorem mem_span_of_untiltNorm_eq_zero {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {x : WittVector p O} (hx : untiltNorm V ξ x = 0) :
    x ∈ Ideal.span {ξ} := (((ChartDistanceProperties.untiltNormIsValuation V) ξ hξ).2.2.2.2.1 x).1 hx

theorem map_mem_span_singleton {R : Type w} [CommRing R] (f : R →+* WittVector p O) {x y : R} (h : x ∈ Ideal.span {y}) :
    f x ∈ Ideal.span {f y} := by
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 h
  rw [map_mul]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

theorem isNear_of_untiltNorm_sub_le {C : StrictLogChart p n S} {j j' : S →+* WittVector p O} (hd : IsDistinguished V (j' (C.definingEquation p)))
    {r : ℝ≥0} (hr : r < 1)
    (h : ∀ s, untiltNorm V (j' (C.definingEquation p)) (j' s - j s) ≤ r) : IsNear V C j j' := by
  obtain ⟨c, hc, hrc⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.exists_lt_one_le_valuation V r hr
  obtain ⟨-, -, -, hle, -⟩ := (ChartDistanceProperties.untiltNormIsValuation V) _ hd
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.isNear_of_sub_mem_span c hc fun s => (hle _ c).1 ((h s).trans hrc)

theorem isNear_of_sub_mem_span {C : StrictLogChart p n S} {j j' : S →+* WittVector p O}
    (h : ∀ s, j' s - j s ∈ Ideal.span {j' (C.definingEquation p)}) :
    IsNear V C j j' :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.isNear_of_sub_mem_span 0 (by simp) fun s => Ideal.span_mono (Set.subset_insert _ _) (h s)

variable {S' : Type w} [CommRing S']

theorem exists_formalExpansionMaps_of_isLift (C : StrictLogChart p n S) (C' : StrictLogChart p n S') (L : LogLift p C C') (P : S' →+* WittVector p O)
    (τ' : Fin n → O)
    (hP : IsLift V C' P τ') :
    ∃ (τ : Fin n → O) (J : S →+* MvPowerSeries (Fin n) (WittVector p O))
      (J' : S' →+* MvPowerSeries (Fin n) (WittVector p O))
      (E : Fin n → MvPowerSeries (Fin n) (WittVector p O)) (h h' : MvPowerSeries (Fin n) (WittVector p O)),
      IsLift V C (P.comp L.Φ) τ ∧ IsFormalExpansionMap C (P.comp L.Φ) J ∧ IsFormalExpansionMap C' P J' ∧
      (∀ i, MvPowerSeries.constantCoeff (E i) = 0) ∧
      (∀ i, J' (L.Φ (C.coord i)) = algebraMap (WittVector p O) _ (P (L.Φ (C.coord i))) +
        algebraMap (WittVector p O) _ (P (L.Φ (C.logFactor i))) * E i) ∧
      (∀ s, MvPowerSeries.subst E (J s) = J' (L.Φ s)) ∧
      J (C.definingEquation p) = distinguishedPowerSeries (∏ i, τ i ^ C.α i) h ∧ J' (C'.definingEquation p) = distinguishedPowerSeries (∏ i, τ' i ^ C'.α i) h' ∧
      MvPowerSeries.subst E (distinguishedPowerSeries (∏ i, τ i ^ C.α i) h) = J' L.v * distinguishedPowerSeries (∏ i, τ' i ^ C'.α i) h' ∧
      IsUnit (J' L.v) := by
  obtain ⟨⟨J', hJ'⟩, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap (p := p) (O := O) n S' C' P
  obtain ⟨⟨J, hJ⟩, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap (p := p) (O := O) n S C (P.comp L.Φ)
  obtain ⟨⟨τ, hτ, -⟩, E, hE0, hEt, hEs⟩ := GaussNormBallPoints.logLiftFormalExpansionFunctorial V n S n S' C C' L P τ' J' J hP hJ' hJ
  obtain ⟨h, hh⟩ := GaussNormBallPoints.formalExpansionEquationIsDistinguishedSeries V n S C (P.comp L.Φ) τ J hτ hJ
  obtain ⟨h', hh'⟩ := GaussNormBallPoints.formalExpansionEquationIsDistinguishedSeries V n S' C' P τ' J' hP hJ'
  refine ⟨τ, J, J', E, h, h', hτ, hJ, hJ', hE0, hEt, hEs, hh, hh', ?_, L.v_unit.map J'⟩
  rw [← hh, hEs, L.map_equation_eq_unit_mul, map_mul, hh']

theorem corresponds_comp_logLift (C : StrictLogChart p n S) (C' : StrictLogChart p n S') (L : LogLift p C C') (j' : S' →+* WittVector p O)
    (τ' : S' →+* O)
    (hξ : IsDistinguished V (j' (C'.definingEquation p))) (h : Corresponds V C' j' τ') : Corresponds V C (j'.comp L.Φ) (τ'.comp L.Φ) := by
  have hU := ChartDistanceProperties.untiltNormIsValuation V
  have hx : boundaryMonomialAt C (τ'.comp L.Φ) = boundaryMonomialAt C' τ' * τ' L.wπ := by
    have := congrArg τ' L.hπ
    simpa [map_prod, map_pow, map_mul, boundaryMonomialAt] using this
  have hτw : IsUnit (τ' L.wπ) := L.wπ_unit.map τ'
  have hval : V.v (boundaryMonomialAt C (τ'.comp L.Φ)) = V.v (boundaryMonomialAt C' τ') := by
    rw [hx, map_mul, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RelativelyClose.v_eq_one_of_isUnit V hτw, mul_one]
  have hFFe : (j'.comp L.Φ) (C.definingEquation p) = j' L.v * j' (C'.definingEquation p) := by
    simp [RingHom.comp_apply, L.map_equation_eq_unit_mul, map_mul]
  have hjv : IsUnit (j' L.v) := L.v_unit.map j'
  have hsmr : ∀ {a b u : WittVector p O}, IsUnit u →
      Ideal.span ({a, u * b} : Set (WittVector p O)) = Ideal.span ({a, b} : Set (WittVector p O)) := by
    intro a b u hu
    rw [Set.pair_comm, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RelativelyClose.span_pair_unit_mul hu, Set.pair_comm]
  have hspan : Ideal.span ({WittVector.teichmuller p (boundaryMonomialAt C (τ'.comp L.Φ)), (j'.comp L.Φ) (C.definingEquation p)} :
      Set (WittVector p O)) =
      Ideal.span ({WittVector.teichmuller p (boundaryMonomialAt C' τ'), j' (C'.definingEquation p)} : Set (WittVector p O)) := by
    rw [hFFe, hx, map_mul, mul_comm, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RelativelyClose.span_pair_unit_mul (hτw.map _), hsmr hjv]
  have hnorm : ∀ y, untiltNorm V ((j'.comp L.Φ) (C.definingEquation p)) y = untiltNorm V (j' (C'.definingEquation p)) y := by
    intro y
    rw [hFFe]
    exact untiltNorm_congr V (span_singleton_isUnit_mul hjv) y
  obtain ⟨⟨hne, hlt⟩, hi, hii⟩ := h
  have hU' := hU _ hξ
  have hr : V.v (boundaryMonomialAt C' τ') ≤ 1 := V.le_one _
  refine ⟨⟨?_, hval ▸ hlt⟩, ?_, ?_⟩
  · intro h0
    apply hne
    obtain ⟨w, hw⟩ := hτw.exists_right_inv
    have := congrArg (· * w) (hx.symm.trans h0)
    simpa [mul_assoc, hw] using this
  · intro i hi'
    rw [hnorm, hval]
    have key : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RelativelyClose.IsRelativelyClose V (j' (C'.definingEquation p)) (V.v (boundaryMonomialAt C' τ'))
        ((∏ l, (j' (C'.coord l), WittVector.teichmuller p (τ' (C'.coord l))) ^ L.a i l) *
          (j' (L.u i), WittVector.teichmuller p (τ' (L.u i)))) := by
      apply Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RelativelyClose.isRelativelyClose_mul hU hξ hr
      · apply Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RelativelyClose.isRelativelyClose_prod hU hξ hr
        intro l _
        by_cases hl : l ∈ C'.xs
        · apply Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RelativelyClose.isRelativelyClose_pow hU hξ hr
          unfold Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RelativelyClose.IsRelativelyClose
          rw [hU'.1]
          exact hi l hl
        · rw [L.a_zero i l hl, pow_zero]
          exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RelativelyClose.isRelativelyClose_one hU hξ _
      · unfold Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RelativelyClose.IsRelativelyClose
        rw [hU'.1, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RelativelyClose.v_eq_one_of_isUnit V ((L.u_unit i).map τ'), mul_one]
        exact (hU'.2.2.2.1 _ _).2 (hii (L.u i))
    unfold Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RelativelyClose.IsRelativelyClose at key
    simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_prod, Prod.snd_prod, Prod.pow_fst,
      Prod.pow_snd] at key
    have e1 : (j'.comp L.Φ) (C.coord i) = (∏ l, j' (C'.coord l) ^ L.a i l) * j' (L.u i) := by
      rw [RingHom.comp_apply, L.hx i hi', map_mul, map_prod]; simp [map_pow]
    have e2 : WittVector.teichmuller p ((τ'.comp L.Φ) (C.coord i)) =
        (∏ l, WittVector.teichmuller p (τ' (C'.coord l)) ^ L.a i l) * WittVector.teichmuller p (τ' (L.u i)) := by
      rw [RingHom.comp_apply, L.hx i hi', map_mul, map_prod, map_mul, map_prod]; simp [map_pow]
    rw [← hU'.1 ((τ'.comp L.Φ) (C.coord i)), e1, e2]
    exact key
  · intro s
    rw [hspan]
    exact hii (L.Φ s)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.ChartDistance

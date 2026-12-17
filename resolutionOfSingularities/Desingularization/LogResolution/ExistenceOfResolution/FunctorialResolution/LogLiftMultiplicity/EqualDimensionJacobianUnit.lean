import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.JacobianDefinitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.CoordinateExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.DeterminantBounds
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.EqualDimensionJacobianUnit
section

universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.valuationMaximalIdeal (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : Ideal O where
  carrier := {x | Vp.v x < 1}
  add_mem' := fun {a b} ha hb => lt_of_le_of_lt (Vp.v.map_add a b) (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' := fun c x hx => by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (Vp.le_one c)) hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.mem_valuationMaximalIdeal (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (x : O) : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.valuationMaximalIdeal Vp ↔ Vp.v x < 1 := Iff.rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.valuationMaximalIdeal_isPrime (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.valuationMaximalIdeal Vp).IsPrime where
  ne_top' := by
    intro h
    have h1 : (1 : O) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.valuationMaximalIdeal Vp := h ▸ Submodule.mem_top
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.mem_valuationMaximalIdeal, map_one] at h1
    exact lt_irrefl _ h1
  mem_or_mem' := by
    intro x y hxy
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.mem_valuationMaximalIdeal, map_mul] at hxy
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.mem_valuationMaximalIdeal, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.mem_valuationMaximalIdeal]
    by_contra hc
    push Not at hc
    have hx := le_antisymm (Vp.le_one x) hc.1
    have hy := le_antisymm (Vp.le_one y) hc.2
    rw [hx, hy, one_mul] at hxy
    exact lt_irrefl _ hxy

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.valuation_constantCoeff_lt_one_of_mem_span (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) {c : O} (hc : Vp.v c < 1)
    {x : WittVector p O} (hx : x ∈ Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O))) :
    Vp.v (WittVector.constantCoeff x) < 1 := by
  obtain ⟨a, w, ha, -, rfl⟩ := hξ
  obtain ⟨r, s, rfl⟩ := Ideal.mem_span_pair.mp hx
  have hp : WittVector.constantCoeff ((p : WittVector p O)) = 0 := by
    rw [map_natCast]
    exact CharP.cast_eq_zero O p
  have ht : ∀ d : O, WittVector.constantCoeff (WittVector.teichmuller p d) = d := fun d => by
    rw [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
  simp only [map_add, map_mul, ht, hp, zero_mul, add_zero]
  refine lt_of_le_of_lt (Vp.v.map_add _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (Vp.le_one _)) hc
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (Vp.le_one _)) ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.valuation_constantCoeff_lt_one_of_norm_lt_one (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ x : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x < 1) :
    Vp.v (WittVector.constantCoeff x) < 1 := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm at h
  have hne : ((fun c => Vp.v c) ''
      {c : O | x ∈ Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O))}).Nonempty :=
    ⟨Vp.v 1, 1, Ideal.mem_span_pair.mpr ⟨x, 0, by simp⟩, rfl⟩
  obtain ⟨r, ⟨c, hc, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hne h
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.valuation_constantCoeff_lt_one_of_mem_span Vp hξ hr hc

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.valuation_constantCoeff_lt_one_of_distinguished (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) :
    Vp.v (WittVector.constantCoeff ξ) < 1 :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.valuation_constantCoeff_lt_one_of_mem_span Vp hξ (c := 0) (by simp) (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.log_multiplicity_of_equal_dimension_of_jacobian_unit {p : ℕ} [Fact p.Prime] (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.ChartDimensionsEqual.{u} p) (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.JacobianUnitModEquation.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.LogMultiplicitiesSumOne.{u} p := by
  intro s X O _ _ _ Vp _hAC _hSF χ L γ hχ χ' L' γ' hχ' Φ φq φb hO j' hj' l hl hnorm
  have hn := hD s X χ L γ hχ χ' L' γ' hχ' Φ φq φb hO
  have hunit := hU s X χ L γ hχ χ' L' γ' hχ' Φ φq φb hO hn
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.valuationMaximalIdeal_isPrime Vp
  let ρ : χ'.S →+* FractionRing (O ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.valuationMaximalIdeal Vp) :=
    (algebraMap (O ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.valuationMaximalIdeal Vp) (FractionRing (O ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.valuationMaximalIdeal Vp))).comp
      ((Ideal.Quotient.mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.valuationMaximalIdeal Vp)).comp (WittVector.constantCoeff.comp j'))
  have hρ0 : ∀ x, Vp.v (WittVector.constantCoeff (j' x)) < 1 → ρ x = 0 := fun x hx => by
    simp only [ρ, RingHom.comp_apply]
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  have hρl : ρ (χ'.C.coord l) = 0 := hρ0 _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.valuation_constantCoeff_lt_one_of_norm_lt_one Vp hj'.2 hnorm)
  have hρF : ρ (χ'.C.equation p) = 0 := hρ0 _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.valuation_constantCoeff_lt_one_of_distinguished Vp hj'.2)
  have hdet : ρ (Matrix.det (Matrix.of fun i k : Fin χ.n => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.logJacobian Φ i (Fin.cast hn k))) ≠ 0 := by
    let ρq := Ideal.Quotient.lift (Ideal.span {χ'.C.equation p}) ρ (fun a ha => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [map_mul, hρF, mul_zero])
    have hne := (hunit.map ρq).ne_zero
    simpa [ρq] using hne
  have hup := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.sum_exponents_le_one_of_det_ne_zero Φ ρ hn hdet l hρl
  obtain ⟨i, hi, ha⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.exists_exponent_pos_of_coordinate_eq_zero Φ ρ l hl hρl
  have hsum : 1 ≤ ∑ i ∈ χ.C.xs, Φ.a i l :=
    le_trans ha (Finset.single_le_sum (f := fun i => Φ.a i l) (fun _ _ => Nat.zero_le _) hi)
  omega

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogLiftMultiplicity.EqualDimensionJacobianUnit

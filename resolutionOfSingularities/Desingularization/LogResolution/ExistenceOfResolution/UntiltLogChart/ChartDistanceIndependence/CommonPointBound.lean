import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceIndependence.CoordinateFactorization
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceIndependence.GeneralFormula
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.PowerSeriesAdicLimit
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.ChartDistanceCoordinates
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.FractionRepresentation
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.Lifts
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SamePointAndCenter
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.ValuationCenterIntegers
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartResidueMap
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartResidueMapSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.CoordinateMonomialFactorizationSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogLiftFunctorialitySupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceIndependence.CommonPointBound
section

open NNReal

universe u

variable (k : Type u) [CommRing k] (K : Type u) [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceIndependence.chartDist_le_of_common_point (p : ℕ) [Fact p.Prime] (π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K) (U U₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K) (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p (π) U)
    (c₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p (π) U₀) (R : Subalgebra k K) (hR : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c.A) (hR₀ : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c₀.A)
    (h1 : (1 : K) ∉ π R) (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V)
    (j j' : c.S →+* WittVector p O) (j₀ j₀' : c₀.S →+* WittVector p O) (τ τ' : Fin c.n → O)
    (τ₀ τ₀' : Fin c₀.n → O) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V c.C j τ) (hj' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V c.C j' τ') (hj₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V c₀.C j₀ τ₀)
    (hj₀' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V c₀.C j₀' τ₀') (hC₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsCentredAt V c₀ j₀ R) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DefinesSamePoint c c₀ j j₀)
    (hQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DefinesSamePoint c c₀ j' j₀') (hSC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j₀ j₀') (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V c₀.C j₀ j₀' < 1) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j j' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V c.C j j' ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V c₀.C j₀ j₀' := by
  classical
  obtain ⟨q, hq, rfl⟩ := hR₀
  have hR₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c₀.A q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c₀.A := ⟨q, hq, rfl⟩
  have hmono := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceIndependence.coord_eq_prod_pow_mul_unit c c₀ hR hR₀
  obtain ⟨c'', L, hR'', -, hΦ, -, -, hn, hxs, hα, hco⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceIndependence.chartDist_eq_general.{u, u} p π U U₀ c c₀ _ _ hR hR₀ rfl (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.subalgebra_le_of_mem_spec c hR) h1 hmono
  have hle'' : c''.A ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c₀.A q := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.subalgebra_le_of_mem_spec c'' hR''
  have hle₀ := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CenterValuationDimension.le_localizationAt c₀.A q
  have hr0 : ∀ s, c₀.σ s ∉ q → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap V (j₀ s) ≠ 0 := by
    intro s hs h0
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap_eq_zero_iff] at h0
    exact ((hC₀ s).1 h0).2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CenterValuationDimension.isUnitIn_localizationAt hs)
  have hrho : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap V (j₀ s) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap V (j₀' s) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.hasSameCenter_iff V j₀ j₀').1 hSC
  have hu₀ : ∀ s, c₀.σ s ∉ q → IsUnit (j₀ s) := fun s hs => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.isUnit_of_residueMap_ne_zero V (hr0 s hs)
  have hu₀' : ∀ s, c₀.σ s ∉ q → IsUnit (j₀' s) :=
    fun s hs => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.isUnit_of_residueMap_ne_zero V (by rw [← hrho]; exact hr0 s hs)
  obtain ⟨jP, τP, hLP, hspP, φ, hφ, hmkP⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.exists_lift_of_le_localizationAt V hAC c₀ c'' q hq hle'' hn hxs hα hco j₀ τ₀ hj₀ hu₀
  obtain ⟨jQ, τQ, hLQ, hspQ, φQ, hφQ, hmkQ⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.exists_lift_of_le_localizationAt V hAC c₀ c'' q hq hle'' hn hxs hα hco j₀' τ₀' hj₀' hu₀'
  have hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j₀ (c₀.C.equation p)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V c₀.n c₀.S c₀.C j₀ τ₀ hj₀
  have hξ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j₀' (c₀.C.equation p)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V c₀.n c₀.S c₀.C j₀' τ₀' hj₀'
  have ht : ∀ i, jP (c''.C.coord i) - j₀ (c₀.C.coord (finCongr hn i)) ∈ Ideal.span {j₀ (c₀.C.equation p)} := fun i =>
    Ideal.Quotient.eq.1 ((hmkP _).trans (hφ _ _ (hco i)))
  have htQ : ∀ i, jQ (c''.C.coord i) - j₀' (c₀.C.coord (finCongr hn i)) ∈ Ideal.span {j₀' (c₀.C.equation p)} := fun i =>
    Ideal.Quotient.eq.1 ((hmkQ _).trans (hφQ _ _ (hco i)))
  have hdeq : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V c''.C jP jQ = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V c₀.C j₀ j₀' :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.chartDist_eq_of_coords V hAC c''.C c₀.C (finCongr hn) hxs jP jQ j₀ j₀' τP τQ τ₀ τ₀' hLP hLQ hj₀ hj₀' hspQ ht htQ
      hSC hd
  let ρP : WittVector p O ⧸ Ideal.span {j₀ (c₀.C.equation p)} →+* O ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.valLtOneIdeal V :=
    Ideal.Quotient.lift _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap V) (fun a ha => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap_eq_zero_of_mem_span V hξ ha)
  let ρQ : WittVector p O ⧸ Ideal.span {j₀' (c₀.C.equation p)} →+* O ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.valLtOneIdeal V :=
    Ideal.Quotient.lift _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap V) (fun a ha => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap_eq_zero_of_mem_span V hξ' ha)
  have hρP : ∀ z, ρP (Ideal.Quotient.mk _ z) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap V z := fun z => rfl
  have hρQ : ∀ z, ρQ (Ideal.Quotient.mk _ z) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap V z := fun z => rfl
  have hSC'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V jP jQ := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.hasSameCenter_iff]; intro s
    obtain ⟨sa, sb, hsb, hx⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.exists_fraction_representation c₀ hq ⟨_, hle'' (c''.σ s).2⟩
    have e1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.apply_mul_eq_of_representation c₀ q φ ((Ideal.Quotient.mk _).comp j₀) hφ hx
    have e2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.apply_mul_eq_of_representation c₀ q φQ ((Ideal.Quotient.mk _).comp j₀') hφQ hx
    have a1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap V (jP s) * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap V (j₀ sb) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap V (j₀ sa) := by
      have h := congrArg ρP e1
      simp only [map_mul, RingHom.comp_apply] at h
      rwa [← hmkP s, hρP, hρP, hρP] at h
    have a2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap V (jQ s) * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap V (j₀ sb) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap V (j₀ sa) := by
      have h := congrArg ρQ e2
      simp only [map_mul, RingHom.comp_apply] at h
      rwa [← hmkQ s, hρQ, hρQ, hρQ, ← hrho, ← hrho] at h
    exact mul_right_cancel₀ (hr0 sb hsb) (a1.trans a2.symm)
  have hcP : ∀ s, jP (L.Φ s) - j s ∈ Ideal.span {j₀ (c₀.C.equation p)} := by
    intro s
    obtain ⟨sa, sb, hsb, hx⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.exists_fraction_representation c₀ hq ⟨_, hle'' (c''.σ (L.Φ s)).2⟩
    have e1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.apply_mul_eq_of_representation c₀ q φ ((Ideal.Quotient.mk _).comp j₀) hφ hx
    have hx' : ((c.σ s : c.A) : K) * ((c₀.σ sb : c₀.A) : K) =
        ((c.σ 1 : c.A) : K) * ((c₀.σ sa : c₀.A) : K) := by
      rw [map_one, OneMemClass.coe_one, one_mul, ← hΦ s]; exact hx
    have hc := hP.2 s 1 sa sb hx'
    rw [hP.1, map_one, one_mul] at hc
    have e2 : Ideal.Quotient.mk (Ideal.span {j₀ (c₀.C.equation p)}) (j s) * Ideal.Quotient.mk _ (j₀ sb) =
        Ideal.Quotient.mk _ (j₀ sa) := by
      rw [← map_mul]; exact Ideal.Quotient.eq.2 hc
    simp only [RingHom.comp_apply] at e1
    rw [← hmkP] at e1
    apply Ideal.Quotient.eq.1
    exact ((hu₀ sb hsb).map (Ideal.Quotient.mk (Ideal.span {j₀ (c₀.C.equation p)}))).mul_left_inj.1
      (e1.trans e2.symm)
  have hcQ : ∀ s, jQ (L.Φ s) - j' s ∈ Ideal.span {j₀' (c₀.C.equation p)} := by
    intro s
    obtain ⟨sa, sb, hsb, hx⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.exists_fraction_representation c₀ hq ⟨_, hle'' (c''.σ (L.Φ s)).2⟩
    have e1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.apply_mul_eq_of_representation c₀ q φQ ((Ideal.Quotient.mk _).comp j₀') hφQ hx
    have hx' : ((c.σ s : c.A) : K) * ((c₀.σ sb : c₀.A) : K) =
        ((c.σ 1 : c.A) : K) * ((c₀.σ sa : c₀.A) : K) := by
      rw [map_one, OneMemClass.coe_one, one_mul, ← hΦ s]; exact hx
    have hc := hQ.2 s 1 sa sb hx'
    rw [hQ.1, map_one, one_mul] at hc
    have e2 : Ideal.Quotient.mk (Ideal.span {j₀' (c₀.C.equation p)}) (j' s) * Ideal.Quotient.mk _ (j₀' sb) =
        Ideal.Quotient.mk _ (j₀' sa) := by
      rw [← map_mul]; exact Ideal.Quotient.eq.2 hc
    simp only [RingHom.comp_apply] at e1
    rw [← hmkQ] at e1
    apply Ideal.Quotient.eq.1
    exact ((hu₀' sb hsb).map (Ideal.Quotient.mk (Ideal.span {j₀' (c₀.C.equation p)}))).mul_left_inj.1
      (e1.trans e2.symm)
  obtain ⟨JP, hJP⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.existsUniquePowerSeriesExtension (p := p) (O := O) c''.n c''.S c''.C jP).1
  obtain ⟨JPc, hJPc⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.existsUniquePowerSeriesExtension (p := p) (O := O) c.n c.S c.C (jP.comp L.Φ)).1
  obtain ⟨⟨τPc, hLPc, -⟩, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.logLiftFunctoriality V c.n c''.n c.S c''.S c.C c''.C L jP τP JP JPc hLP hJP hJPc
  obtain ⟨JQ, hJQ⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.existsUniquePowerSeriesExtension (p := p) (O := O) c''.n c''.S c''.C jQ).1
  obtain ⟨JQc, hJQc⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.existsUniquePowerSeriesExtension (p := p) (O := O) c.n c.S c.C (jQ.comp L.Φ)).1
  obtain ⟨⟨τQc, hLQc, -⟩, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.logLiftFunctoriality V c.n c''.n c.S c''.S c.C c''.C L jQ τQ JQ JQc hLQ hJQ hJQc
  have hd'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V c''.C jP jQ < 1 := by rw [hdeq]; exact hd
  obtain ⟨hSCc, hlec⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.chartDistFunctoriality V c.n c.S c''.n c''.S hAC c.C c''.C L jP jQ τP τQ hLP hLQ hSC'' hd''
  have hspc : Ideal.span {(jP.comp L.Φ) (c.C.equation p)} = Ideal.span {j₀ (c₀.C.equation p)} := by
    rw [RingHom.comp_apply, L.map_relation, map_mul, Ideal.span_singleton_mul_left_unit (L.v_unit.map jP), hspP]
  have hspcQ : Ideal.span {(jQ.comp L.Φ) (c.C.equation p)} = Ideal.span {j₀' (c₀.C.equation p)} := by
    rw [RingHom.comp_apply, L.map_relation, map_mul, Ideal.span_singleton_mul_left_unit (L.v_unit.map jQ), hspQ]
  have hdl := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.chartDistIndepOfLift V c.n c.S hAC c.C (jP.comp L.Φ) j (jQ.comp L.Φ) j' τPc τ τQc τ' hLPc hj hLQc
    hj' (fun s => by rw [hspc, ← neg_sub]; exact (Ideal.neg_mem_iff _).2 (hcP s))
    (fun s => by rw [hspcQ, ← neg_sub]; exact (Ideal.neg_mem_iff _).2 (hcQ s)) hSCc
    (lt_of_le_of_lt hlec hd'')
  refine ⟨?_, ?_⟩
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.hasSameCenter_iff] at hSCc ⊢
    intro s
    have a := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap_eq_zero_of_mem_span V hξ (hcP s)
    have b := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap_eq_zero_of_mem_span V hξ' (hcQ s)
    rw [map_sub, sub_eq_zero] at a b
    rw [← a, ← b]; exact hSCc s
  · calc _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V c.C j j' = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V c.C (jP.comp L.Φ) (jQ.comp L.Φ) := hdl
      _ ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V c''.C jP jQ := hlec
      _ = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V c₀.C j₀ j₀' := hdeq

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceIndependence.CommonPointBound

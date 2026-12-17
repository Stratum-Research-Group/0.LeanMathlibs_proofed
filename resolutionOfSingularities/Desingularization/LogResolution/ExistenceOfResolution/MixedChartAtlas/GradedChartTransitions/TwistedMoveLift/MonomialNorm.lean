import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.SimilarityReduction
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.StandardPointConstruction
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.CenterUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogBlowupProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftExistence
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftExistenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverse
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TwistedMoveLift.MonomialNorm
section

open NNReal

universe u

section

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TwistedMoveLift.valuation_chartSection (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp) {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K'} {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K'} {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U} {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K'}
    {j : c.S →+* WittVector p O} {τ : Fin c.n → O} (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsChartLift c (AlgHom.id k K') P j τ) (s : c.S) :
    P.seminorm ((c.σ s : c.A) : K') = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp P.ξ (j s) : ℝ) := by
  obtain ⟨h, e⟩ := hL.2.2 s
  have h' : ((c.σ s : c.A) : K') ∈ P.R := h
  have e' : P.η ⟨_, h'⟩ = algebraMap _ _ (Ideal.Quotient.mk _ (j s)) := e.symm
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm
  rw [dif_pos h', e', (hC P.ξ P.dist).2.2.2.2.2.1, (hC P.ξ P.dist).1]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TwistedMoveLift.untiltNorm_monomial {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) {n : ℕ} {S : Type*} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S)
    {j : S →+* WittVector p O}
    {τ : Fin n → O} (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp C j τ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (j (∏ i, C.coord i ^ C.α i)) = Vp.v (∏ i, τ i ^ C.α i) := by
  obtain ⟨W, hW⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.exists_units_map_prod_coord_pow_eq Vp C 1 j τ hj
  simp only [one_mul, pow_one] at hW
  rw [hW]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SimilarityReduction.untiltNorm_teichmuller_mul_unit Vp hξ _ W.isUnit

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TwistedMoveLift.exists_center_of_lift (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp) {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K'} {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K'} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K'}
    {j : c.S →+* WittVector p O} {τ : Fin c.n → O} (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsChartLift c (AlgHom.id k K') P j τ) :
    ∃ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c.A, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R := by
  have hA : ∀ a : c.A, (a : K') ∈ P.R ∧ P.seminorm (a : K') ≤ 1 := fun a => hL.1 a a.2
  let q : Ideal c.A :=
    { carrier := {a | P.seminorm (a : K') < 1}
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq, Subalgebra.coe_add] at ha hb ⊢
        exact lt_of_le_of_lt (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_add_le hC P (hA a).1 (hA b).1) (max_lt ha hb)
      zero_mem' := by
        simp only [Set.mem_setOf_eq, ZeroMemClass.coe_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_zero hC P]; exact zero_lt_one
      smul_mem' := by
        intro r a ha
        simp only [Set.mem_setOf_eq, smul_eq_mul, Subalgebra.coe_mul] at ha ⊢
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_mul hC P (hA r).1 (hA a).1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_nonneg hC P _) (hA r).2) ha }
  have hqmem : ∀ a : c.A, a ∈ q ↔ P.seminorm (a : K') < 1 := fun a => Iff.rfl
  have hq : q.IsPrime := by
    refine ⟨?_, ?_⟩
    · rw [Ideal.ne_top_iff_one, hqmem]
      simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_one hC P]
    · intro a b hab
      rw [hqmem, Subalgebra.coe_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_mul hC P (hA a).1 (hA b).1] at hab
      rw [hqmem, hqmem]
      by_contra h
      push_neg at h
      have := mul_le_mul h.1 h.2 zero_le_one (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_nonneg hC P _)
      linarith
  have hunit : ∀ b : c.A, b ∉ q → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn P.R (b : K') ∧ P.seminorm (b : K') = 1 := by
    intro b hb
    rw [hqmem, not_lt] at hb
    have h1 : P.seminorm (b : K') = 1 := le_antisymm (hA b).2 hb
    exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.isUnitIn_of_seminorm_ne_zero hC P (hA b).1 (by rw [h1]; exact one_ne_zero), h1⟩
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c.A q, ⟨q, hq, rfl⟩, ?_, ?_⟩
  · unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact (hA ⟨x, hx⟩).1
    · exact (hunit b hb).1.2.2
  · intro f hf
    obtain ⟨a, b, hb, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mem_localizationAt_iff hq).1 hf
    obtain ⟨hbU, hb1⟩ := hunit b hb
    have hbinv : P.seminorm (b : K')⁻¹ = 1 := by
      have := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_inv_mul hC P hbU
      rw [hb1, mul_one] at this; exact this
    have hv : P.seminorm ((a : K') / b) = P.seminorm (a : K') := by
      rw [div_eq_mul_inv, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_mul hC P (hA a).1 hbU.2.2, hbinv, mul_one]
    have hbR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c.A q) (b : K') := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.isUnitIn_localizationAt_iff hq b).2 hb
    refine ⟨by rw [hv]; exact (hA a).2, ?_⟩
    rw [hv, ← hqmem, ← not_iff_not, not_not, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.isUnitIn_localizationAt_iff hq a]
    constructor
    · intro ha
      refine ⟨hf, div_ne_zero ha.2.1 hbR.2.1, ?_⟩
      rw [inv_div, div_eq_mul_inv]; exact mul_mem hbR.1 ha.2.2
    · intro hf'
      have ea : (a : K') = (a : K') / b * b := by rw [div_mul_cancel₀ _ hbR.2.1]
      refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.le_localizationAt c.A q a.2, fun h0 => hf'.2.1 (by rw [h0, zero_div]), ?_⟩
      rw [ea, mul_inv]; exact mul_mem hf'.2.2 hbR.2.2

end

end

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TwistedMoveLift.MonomialNorm

import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ChartSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UnitBallSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UnitBallSubalgebraSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverse
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.CenterIdealLocalization
section
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]
variable (hCy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V)

include hCy in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.valuation_zero (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K') : X.seminorm 0 = 0 :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.seminorm_eq_zero_iff_not_isUnitIn hCy X (zero_mem X.R)).2 (fun hu => hu.2.1 rfl)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.centerIdeal (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K') (ι : K →ₐ[k] K') (A : Subalgebra k K) (hA : ∀ a ∈ A, ι a ∈ X.R ∧ X.seminorm (ι a) ≤ 1) :
    Ideal A where
  carrier := {a | X.seminorm (ι (a : K)) < 1}
  add_mem' {a b} ha hb := by
    show X.seminorm (ι ((a : K) + b)) < 1
    rw [map_add]; exact lt_of_le_of_lt (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.seminorm_add_le_max hCy X (hA a a.2).1 (hA b b.2).1) (max_lt ha hb)
  zero_mem' := by show X.seminorm (ι ((0 : A) : K)) < 1; rw [ZeroMemClass.coe_zero, map_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.valuation_zero hCy]; exact one_pos
  smul_mem' c x hx := by
    show X.seminorm (ι ((c : K) * x)) < 1
    rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.seminorm_mul hCy X (hA c c.2).1 (hA x x.2).1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.seminorm_nonneg X _) (hA c c.2).2) hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.centerIdeal_isPrime (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K') (ι : K →ₐ[k] K') (A : Subalgebra k K)
    (hA : ∀ a ∈ A, ι a ∈ X.R ∧ X.seminorm (ι a) ≤ 1) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.centerIdeal hCy X ι A hA).IsPrime where
  ne_top' h := by
    have : (1 : A) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.centerIdeal hCy X ι A hA := h ▸ Submodule.mem_top
    change X.seminorm (ι ((1 : A) : K)) < 1 at this
    rw [OneMemClass.coe_one, map_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.seminorm_one hCy] at this; exact lt_irrefl _ this
  mem_or_mem' {a b} h := by
    change X.seminorm (ι ((a : K) * b)) < 1 at h
    rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.seminorm_mul hCy X (hA a a.2).1 (hA b b.2).1] at h
    by_contra hc; rw [not_or] at hc
    have h1 : ¬ X.seminorm (ι (a : K)) < 1 := hc.1
    have h2 : ¬ X.seminorm (ι (b : K)) < 1 := hc.2
    have e1 := le_antisymm (hA a a.2).2 (not_lt.1 h1)
    have e2 := le_antisymm (hA b b.2).2 (not_lt.1 h2)
    rw [e1, e2, one_mul] at h; exact lt_irrefl _ h

include hCy in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.localizationAt_le_unitBallSubalgebra (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K') (ι : K →ₐ[k] K') (A : Subalgebra k K) (q : Ideal A) (hq : q.IsPrime)
    (hA : ∀ a ∈ A, ι a ∈ X.R ∧ X.seminorm (ι a) ≤ 1) (hu : ∀ b : A, b ∉ q → X.seminorm (ι (b : K)) = 1) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A q ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.unitBallSubalgebra hCy X ι := by
  intro f hf
  obtain ⟨a, b, hb, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mem_localizationAt_iff hq).1 hf
  rw [div_eq_mul_inv]
  exact mul_mem (hA a a.2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.inv_mem_unitBallSubalgebra_of_seminorm_eq_one hCy X ι (hA b b.2) (hu b hb))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.dominates_localizationAt_centerIdeal (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K') (ι : K →ₐ[k] K') (A : Subalgebra k K)
    (hA : ∀ a ∈ A, ι a ∈ X.R ∧ X.seminorm (ι a) ≤ 1) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.unitBallSubalgebra hCy X ι) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.centerIdeal hCy X ι A hA)) := by
  have hq := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.centerIdeal_isPrime hCy X ι A hA
  have hle := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.localizationAt_le_unitBallSubalgebra hCy X ι A _ hq hA (fun b hb => le_antisymm (hA b b.2).2 (not_lt.1 hb))
  refine ⟨hle, fun f ⟨hf, hnu⟩ => ⟨hle hf, fun ⟨_, h0, hi⟩ => hnu ?_⟩⟩
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.seminorm_eq_one_of_inv_mem_unitBallSubalgebra hCy X ι (hle hf) hi h0
  obtain ⟨a, b, hb, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mem_localizationAt_iff hq).1 hf
  have hb0 : (b : K) ≠ 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.coe_ne_zero_of_not_mem hb
  have ha : a ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.centerIdeal hCy X ι A hA := by
    intro ha
    change X.seminorm (ι (a : K)) < 1 at ha
    have e : (a : K) = (a : K) / b * b := by field_simp
    have hbv : X.seminorm (ι (b : K)) = 1 := le_antisymm (hA b b.2).2 (not_lt.1 hb)
    rw [e, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.seminorm_mul hCy X (hle hf).1 (hA b b.2).1, h1, hbv, one_mul] at ha
    exact lt_irrefl _ ha
  refine ⟨hf, h0, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mem_localizationAt_iff hq).2 ⟨b, a, ha, by rw [inv_div]⟩⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.untiltNorm_lt_one_iff {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (x : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x < 1 ↔ V.v (WittVector.constantCoeff x) < 1 := by
  obtain ⟨htm, hmul, hadd, -, -, hle1, -, -, -, hunit, hp⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  constructor
  · intro h
    by_contra hc
    have h1 : V.v (WittVector.constantCoeff x) = 1 := le_antisymm (V.le_one _) (not_lt.1 hc)
    have hu : IsUnit x := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltLocalRing.isUnit_iff_isUnit_coeff_zero]
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltLocalRing.isUnit_iff_v_eq_one V, WittVector.constantCoeff_apply] at h1
      exact h1
    rw [hunit x hu] at h; exact lt_irrefl _ h
  · intro h
    obtain ⟨y, hy⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.exists_eq_p_mul_of_constantCoeff_eq_zero (x - WittVector.teichmuller p (WittVector.constantCoeff x))
      (by rw [map_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_teichmuller, sub_self])
    have hx : x = WittVector.teichmuller p (WittVector.constantCoeff x) + (p : WittVector p O) * y := by
      rw [← hy]; ring
    rw [hx]
    refine lt_of_le_of_lt (hadd _ _) (max_lt ?_ ?_)
    · rw [htm]; exact h
    · rw [hmul]; exact lt_of_lt_of_le (mul_lt_one_of_nonneg_of_lt_one_left (zero_le) hp (hle1 y)) le_rfl

end

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.CenterIdealLocalization

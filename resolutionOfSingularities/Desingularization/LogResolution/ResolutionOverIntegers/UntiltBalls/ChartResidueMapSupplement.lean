import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SamePointAndCenter
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.ValuationCenterIntegers
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartResidueMap
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartResidueMapSupplement
section

open NNReal

universe u

section

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {p : ℕ} {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.exists_localizationAt_ringHom_of_equation_eq_zero (c₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) (q : Ideal c₀.A) (hq : q.IsPrime) {B : Type u} [CommRing B]
    (g : c₀.S →+* B) (hg : g (c₀.C.equation p) = 0) (hu : ∀ s, c₀.σ s ∉ q → IsUnit (g s)) :
    ∃ φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c₀.A q →+* B, ∀ (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c₀.A q) (s : c₀.S), (x : K) = ((c₀.σ s : c₀.A) : K) → φ x = g s := by
  have hker : RingHom.ker c₀.σ ≤ RingHom.ker g := by
    rw [c₀.ker, Ideal.span_le, Set.singleton_subset_iff]; exact hg
  set g' : c₀.A →+* B := (RingHom.liftOfSurjective c₀.σ c₀.surj) ⟨g, hker⟩ with hg'd
  have hg' : ∀ s, g' (c₀.σ s) = g s := fun s => RingHom.liftOfSurjective_comp_apply c₀.σ c₀.surj ⟨g, hker⟩ s
  have hle := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CenterValuationDimension.le_localizationAt c₀.A q
  let _ : Algebra c₀.A (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c₀.A q) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CenterValuationDimension.isLocalization_atPrime_localizationAt hq hle
  have hunits : ∀ y : q.primeCompl, IsUnit (g' y) := by
    intro y
    obtain ⟨s, hs⟩ := c₀.surj (y : c₀.A)
    rw [← hs, hg']
    exact hu s (by rw [hs]; exact y.2)
  refine ⟨IsLocalization.lift (M := q.primeCompl) (S := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c₀.A q) hunits, fun x s hx => ?_⟩
  have : x = algebraMap c₀.A (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c₀.A q) (c₀.σ s) := Subtype.ext hx
  rw [this, IsLocalization.lift_eq, hg']

end

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : WittVector p O →+* O ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.valLtOneIdeal V :=
  (Ideal.Quotient.mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.valLtOneIdeal V)).comp WittVector.constantCoeff

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap_eq_zero_iff (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (x : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap V x = 0 ↔ V.v (WittVector.constantCoeff x) < 1 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.mem_valLtOneIdeal_iff]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.hasSameCenter_iff (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {S : Type*} [CommRing S] (j j' : S →+* WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j j' ↔ ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap V (j s) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap V (j' s) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter
  refine forall_congr' fun s => ?_
  rw [← sub_eq_zero, ← map_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap_eq_zero_iff]
  constructor
  · intro h
    have : WittVector.constantCoeff (j s - j' s) = -WittVector.constantCoeff (j' s - j s) := by
      simp only [map_sub]; ring
    rw [this, Valuation.map_neg]; exact h
  · intro h
    have : WittVector.constantCoeff (j' s - j s) = -WittVector.constantCoeff (j s - j' s) := by
      simp only [map_sub]; ring
    rw [this, Valuation.map_neg]; exact h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap_eq_zero_of_mem_span (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {x : WittVector p O}
    (hx : x ∈ Ideal.span {ξ}) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap V x = 0 := by
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  rw [map_mul]
  obtain ⟨a, w, ha, -, rfl⟩ := hξ
  have : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap V (WittVector.teichmuller p a + (p : WittVector p O) * w) = 0 := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap_eq_zero_iff, map_add, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, add_zero,
      WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
    exact ha
  rw [this, mul_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.isUnit_of_residueMap_ne_zero (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {x : WittVector p O} (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap V x ≠ 0) : IsUnit x := by
  rw [Ne, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap_eq_zero_iff, not_lt] at hx
  have h1 : V.v (WittVector.constantCoeff x) = 1 := le_antisymm (V.le_one _) hx
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltLocalRing.isUnit_iff_isUnit_coeff_zero]
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltLocalRing.isUnit_iff_v_eq_one V, WittVector.constantCoeff_apply] at h1
  exact h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.untiltNorm_map_prod_coord_pow (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {n : ℕ} {S : Type*} [CommRing S]
    (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j : S →+* WittVector p O) (τ : Fin n → O) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (j (∏ i, C.coord i ^ C.α i)) = V.v (∏ i, τ i ^ C.α i) := by
  obtain ⟨htm, hmul, -, -, -, -, -, -, -, hunit, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  let N : WittVector p O →* ℝ≥0 := ⟨⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ, hunit 1 isUnit_one⟩, hmul⟩
  have hN : ∀ x, N x = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x := fun _ => rfl
  rw [map_prod, ← hN, map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, map_pow, map_pow, hN]
  by_cases hi : i ∈ C.xs
  · obtain ⟨w, hw, hjt⟩ := hj.1 i hi
    rw [hjt, hmul, htm, hunit _ hw, mul_one]
  · rw [C.α_zero i hi, pow_zero, pow_zero]

end

end

end Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartResidueMapSupplement

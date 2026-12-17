import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.CenterIdealLocalization
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SamePointAndCenter
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ChartSeminormSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverse
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.ChartLiftCenter
section
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]
variable (hCy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V)
variable {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {U U₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.centeredAt_localization_of_isChartLift (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) (ι : K →ₐ[k] K') (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K') {j : c.S →+* WittVector p O}
    {τ : Fin c.n → O} (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsChartLift c ι X j τ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsCentredAt V c j (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c.A (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.centerIdeal hCy X ι c.A hX.1)) := by
  intro s
  have hq := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.centerIdeal_isPrime hCy X ι c.A hX.1
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.untiltNorm_lt_one_iff X.dist, ← NNReal.coe_lt_coe, NNReal.coe_one, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.seminorm_map_presentation_eq_untiltNorm hCy c ι X hX s]
  have hmem : (c.σ s : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c.A (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.centerIdeal hCy X ι c.A hX.1) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.le_localizationAt _ _ (c.σ s).2
  have key := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.isUnitIn_localizationAt_iff hq (c.σ s)
  constructor
  · intro h
    exact ⟨hmem, fun hu => (key.1 hu) h⟩
  · rintro ⟨-, hnu⟩
    by_contra h
    exact hnu (key.2 h)

include hCy in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.span_definingEquation_eq_span_of_isChartLift (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) (ι : K →ₐ[k] K') (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K') {j : c.S →+* WittVector p O}
    {τ : Fin c.n → O} (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsChartLift c ι X j τ) :
    Ideal.span {j (c.C.equation p)} = Ideal.span {X.ξ} := by
  have := (hCy X.ξ X.dist).2.1
  have hσ : c.σ (c.C.equation p) = 0 := by
    rw [← RingHom.mem_ker, c.ker]
    exact Ideal.subset_span rfl
  obtain ⟨h, e⟩ := hX.2.2 (c.C.equation p)
  have h0 : (⟨ι ((c.σ (c.C.equation p) : c.A) : K), h⟩ : X.R) = 0 := Subtype.ext (by simp [hσ])
  rw [h0, map_zero] at e
  have e' : (Ideal.Quotient.mk (Ideal.span {X.ξ}) (j (c.C.equation p))) = 0 :=
    IsFractionRing.injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V X.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V X.ξ) (e.trans (map_zero _).symm)
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 e')
  have hd := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V c.n c.S c.C j τ hX.2.1
  have hu := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isUnitOfDistinguishedDvd V X.ξ (j (c.C.equation p)) a X.dist hd (by rw [← ha]; ring)
  rw [← ha, mul_comm, Ideal.span_singleton_mul_right_unit hu]

include hCy in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.samePoint_of_isChartLift (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) (c₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U₀) (ι : K →ₐ[k] K') (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K')
    {j : c.S →+* WittVector p O} {τ : Fin c.n → O} {j₀ : c₀.S →+* WittVector p O} {τ₀ : Fin c₀.n → O}
    (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsChartLift c ι X j τ) (hX₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsChartLift c₀ ι X j₀ τ₀) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DefinesSamePoint c c₀ j j₀ := by
  have := (hCy X.ξ X.dist).2.1
  refine ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.span_definingEquation_eq_span_of_isChartLift hCy c ι X hX).trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.span_definingEquation_eq_span_of_isChartLift hCy c₀ ι X hX₀).symm, fun s s₂ s₀ s₀' h => ?_⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.span_definingEquation_eq_span_of_isChartLift hCy c ι X hX, ← Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨h1, e1⟩ := hX.2.2 s
  obtain ⟨h2, e2⟩ := hX₀.2.2 s₀'
  obtain ⟨h3, e3⟩ := hX.2.2 s₂
  obtain ⟨h4, e4⟩ := hX₀.2.2 s₀
  have key : (⟨_, h1⟩ * ⟨_, h2⟩ : X.R) = ⟨_, h3⟩ * ⟨_, h4⟩ :=
    Subtype.ext (by simp only [MulMemClass.mk_mul_mk]; rw [← map_mul, ← map_mul, h])
  apply IsFractionRing.injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V X.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V X.ξ)
  rw [map_zero, map_sub, map_mul, map_mul, map_sub, map_mul, map_mul, e1, e2, e3, e4, ← map_mul,
    ← map_mul, key, sub_self]

include hCy in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.seminorm_monomial_eq_of_isChartLift (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) (ι : K →ₐ[k] K') (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K') {j : c.S →+* WittVector p O}
    {τ : Fin c.n → O} (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsChartLift c ι X j τ) :
    X.seminorm (ι ((c.σ (∏ i, c.C.coord i ^ c.C.α i) : c.A) : K)) = (V.v (∏ i, τ i ^ c.C.α i) : ℝ) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.seminorm_map_presentation_eq_untiltNorm hCy c ι X hX]
  obtain ⟨htm, hmul, -, -, -, -, -, -, -, hunit, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V X.ξ X.dist
  let N : WittVector p O →* NNReal := ⟨⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V X.ξ, hunit 1 isUnit_one⟩, hmul⟩
  have hN : ∀ x, N x = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V X.ξ x := fun _ => rfl
  congr 1
  rw [map_prod, ← hN, map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, map_pow, map_pow, hN]
  by_cases hi : i ∈ c.C.xs
  · obtain ⟨w, hw, hjt⟩ := hX.2.1.1 i hi
    rw [hjt, hmul, htm, hunit _ hw, mul_one]
  · rw [c.C.α_zero i hi, pow_zero, pow_zero]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.ChartLiftCenter

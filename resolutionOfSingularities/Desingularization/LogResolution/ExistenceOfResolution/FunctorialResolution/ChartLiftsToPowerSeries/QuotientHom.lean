import Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.ConstantCoeffQuotient.AdjoinedRingHom
import Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.ConstantCoeffQuotient.DistinguishedImage
import Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.ConstantCoeffQuotient.LogFactorDecomposition
import Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.DistinguishedUntiltNorm.DistinguishedUntiltNorm
import Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.SimilarLiftBallPoint
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartLiftsToPowerSeries.PowerSeriesLiftData.PowerSeriesLiftData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartLiftsToPowerSeries.SpecSeparation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData.NaturalChartData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.IntegralClosureDenominators
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallLemma
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartLiftsToPowerSeries.QuotientHom
open AlgebraicGeometry CategoryTheory

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

set_option maxHeartbeats 1600000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartLiftsToPowerSeries.exists_powerSeries_quotient_hom {sB s : ℕ} {Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {ρ : X.V ⟶ Bs.X.V} (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData Bs X ρ)
    (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (j₁ : D.chart.S →+* WittVector p O) (τ₁ : Fin D.chart.n → O) (W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartLiftsToPowerSeries.PowerSeriesLiftData D Vp j₁ τ₁)
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp D.chart.C j₁ τ₁) :
    ∃ κ : D.chart.S →+* MvPowerSeries (Fin (D.baseChart.n + 0)) (WittVector p O) ⧸
      Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, W.baseCoordinates i ^ D.baseChart.C.α i) W.equationRemainder},
    κ (D.chart.C.equation p) = 0 ∧
    (∀ x, ∃ g : MvPowerSeries (Fin (D.baseChart.n + 0)) (WittVector p O),
      Ideal.Quotient.mk _ g = κ x ∧ MvPowerSeries.constantCoeff g = j₁ x) ∧
    (∀ i, ∃ g : MvPowerSeries (Fin (D.baseChart.n + 0)) (WittVector p O),
      Ideal.Quotient.mk _ (MvPowerSeries.C (j₁ (D.chart.C.coord i)) + MvPowerSeries.C (j₁ (D.chart.C.logCoordOrOne i)) * g) = κ (D.chart.C.coord i) ∧
        MvPowerSeries.constantCoeff g = 0) ∧
    ∀ x, κ (D.baseLift.L.Φ x) = Ideal.Quotient.mk _ (W.powerSeriesMap x) := by
  have hdom : IsDomain (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}) := D.chart_isStrict.2.1
  set π₀ := ∏ i, W.baseCoordinates i ^ D.baseChart.C.α i with hπ₀def
  set θ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartLiftsToPowerSeries.baseToFractionRing D with hθdef
  let alg : Algebra D.baseChart.S (FractionRing (D.chart.S ⧸ Ideal.span {D.chart.C.equation p})) := θ.toAlgebra
  let ι0 := (Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ W.equationRemainder})).comp W.powerSeriesMap
  have hι0 : ∀ x, ι0 x = Ideal.Quotient.mk _ (W.powerSeriesMap x) := fun _ => rfl
  have hπ : Vp.v π₀ < 1 := W.isLift_baseCoordinates.2.2
  have hk : ∀ c : D.baseChart.S, ∃ x, θ x = algebraMap D.baseChart.S (FractionRing (D.chart.S ⧸ Ideal.span {D.chart.C.equation p})) c :=
    fun c => ⟨c, rfl⟩
  have hinj : Function.Injective (algebraMap (D.chart.S ⧸ Ideal.span {D.chart.C.equation p})
      (FractionRing (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}))) := IsFractionRing.injective _ _
  have hθx : ∀ x, θ x = algebraMap (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}) _ (Ideal.Quotient.mk _ (D.baseLift.L.Φ x)) :=
    fun _ => rfl
  have hrel : ∀ y z : D.chart.S, y - z ∈ Ideal.span {D.chart.C.equation p} →
      algebraMap (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}) (FractionRing (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}))
        (Ideal.Quotient.mk _ y) = algebraMap _ _ (Ideal.Quotient.mk _ z) := fun y z h =>
    congrArg _ (Ideal.Quotient.eq.mpr h)
  have hrel' : ∀ y z : D.chart.S,
      algebraMap (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}) (FractionRing (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}))
        (Ideal.Quotient.mk _ y) = algebraMap _ _ (Ideal.Quotient.mk _ z) → y - z ∈ Ideal.span {D.chart.C.equation p} :=
    fun y z h => Ideal.Quotient.eq.mp (hinj h)
  have hθ0 : ∀ x, θ x = 0 → D.baseLift.L.Φ x ∈ Ideal.span {D.chart.C.equation p} := by
    intro x hx
    have := hrel' (D.baseLift.L.Φ x) 0 (by rw [← hθx, hx, map_zero, map_zero])
    rwa [sub_zero] at this
  have hker : ∀ x, θ x = 0 → ι0 x = 0 := fun x hx =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (W.powerSeriesMap_mem_span_of_mem x (hθ0 x hx))
  have hICl : _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.IsIntegrallyClosedIn D.baseChart.S (Algebra.adjoin D.baseChart.S (Set.range θ)) := by
    intro x hx
    have hT : Algebra.IsIntegral D.baseChart.S (Algebra.adjoin D.baseChart.S (Set.range θ)) := by
      refine Algebra.IsIntegral.adjoin ?_
      rintro _ ⟨y, rfl⟩
      exact isIntegral_algebraMap (x := y)
    have hx' : IsIntegral D.baseChart.S x := isIntegral_trans x hx
    obtain ⟨y, hy⟩ := W.integrallyClosed x hx'
    rw [← hy]; exact Algebra.subset_adjoin ⟨y, rfl⟩
  have hfrac : ∀ x : FractionRing (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}), ∃ a b, θ b ≠ 0 ∧ x = θ a / θ b := by
    intro x
    obtain ⟨a, b, hb, hab⟩ := W.fraction_spec x
    exact ⟨a, b, hb, by rw [eq_div_iff hb]; exact hab⟩
  have hs0 : θ W.denominator ≠ 0 := fun h0 => W.denominator_not_mem (hθ0 _ h0)
  let gen' : Fin W.numGenerators → FractionRing (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}) :=
    fun i => algebraMap (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}) _ (Ideal.Quotient.mk _ (W.generators i))
  have hnum : ∀ i, gen' i * θ W.denominator = θ (W.numerators i) := by
    intro i
    have := hrel _ _ (W.numerators_spec i)
    rw [map_mul, map_mul] at this
    exact this
  have hn0 : ∀ ε ψ g, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint Vp ε ψ → Ideal.Quotient.mk _ g = ι0 W.denominator →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ W.equationRemainder)) (ψ g) = Vp.v W.denominatorValue := fun ε ψ g hψ hg => by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.ConstantCoeffQuotient.untiltNorm_eq_of_mk_eq Vp π₀ W.equationRemainder hπ ψ hg]; exact W.untiltNorm_denominator ε ψ hψ
  have hni : ∀ i ε ψ g, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint Vp ε ψ → Ideal.Quotient.mk _ g = ι0 (W.numerators i) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ W.equationRemainder)) (ψ g) ≤ Vp.v W.denominatorValue := fun i ε ψ g hψ hg => by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.ConstantCoeffQuotient.untiltNorm_eq_of_mk_eq Vp π₀ W.equationRemainder hπ ψ hg]; exact W.untiltNorm_numerator_le i ε ψ hψ
  obtain ⟨κA, hκA⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.ConstantCoeffQuotient.exists_adjoin_ringHom_mul_pow_eq Vp π₀ W.equationRemainder θ ι0 hk hker hICl hfrac W.denominator W.numerators gen' W.denominatorValue hπ W.denominatorValue_ne_zero hs0 hnum hn0 hni
  have hmem : ∀ P : MvPolynomial (Fin W.numGenerators) D.baseChart.S,
      MvPolynomial.eval₂ θ gen' P ∈ Algebra.adjoin D.baseChart.S (Set.range gen') := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.eval₂_C]; exact Subalgebra.algebraMap_mem _ a
    | add P Q hP hQ => rw [MvPolynomial.eval₂_add]; exact Subalgebra.add_mem _ hP hQ
    | mul_X P i hP =>
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
      exact Subalgebra.mul_mem _ hP (Algebra.subset_adjoin ⟨i, rfl⟩)
  have memAdj : ∀ x : D.chart.S, ((algebraMap (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}) _).comp
      (Ideal.Quotient.mk (Ideal.span {D.chart.C.equation p}))) x ∈ Algebra.adjoin D.baseChart.S (Set.range gen') := by
    intro x
    obtain ⟨P, hP⟩ := W.generators_spec x
    have e1 := hrel _ _ hP
    have e2 := MvPolynomial.eval₂_comp_left ((algebraMap (D.chart.S ⧸ Ideal.span {D.chart.C.equation p})
      (FractionRing (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}))).comp (Ideal.Quotient.mk _)) D.baseLift.L.Φ W.generators P
    rw [RingHom.comp_apply, e1]
    rw [RingHom.comp_apply] at e2
    rw [e2]
    exact hmem P
  let incl := ((algebraMap (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}) _).comp
      (Ideal.Quotient.mk (Ideal.span {D.chart.C.equation p}))).codRestrict (Algebra.adjoin D.baseChart.S (Set.range gen')) memAdj
  let κ := κA.comp incl
  have hκ : ∀ (x : D.chart.S) (a : D.baseChart.S) (d : ℕ),
      algebraMap (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}) _ (Ideal.Quotient.mk _ x) * θ W.denominator ^ d = θ a →
      κ x * ι0 W.denominator ^ d = ι0 a := fun x a d hs => hκA (incl x) a d hs
  have hFF : κ (D.chart.C.equation p) = 0 := by
    have h1 := hκ (D.chart.C.equation p) 0 0 (by
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), map_zero, zero_mul, map_zero])
    rwa [pow_zero, mul_one, map_zero] at h1
  have hΦ : ∀ x, κ (D.baseLift.L.Φ x) = Ideal.Quotient.mk _ (W.powerSeriesMap x) := by
    intro x
    have h1 := hκ (D.baseLift.L.Φ x) x 0 (by rw [pow_zero, mul_one]; rfl)
    rwa [pow_zero, mul_one] at h1
  have hccPhi : MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ W.equationRemainder) = j₁ D.baseLift.L.v * j₁ (D.chart.C.equation p) := by
    rw [← W.powerSeriesMap_equation, W.constantCoeff_powerSeriesMap, D.baseLift.L.map_relation, map_mul]
  have hvu : IsUnit (j₁ D.baseLift.L.v) := D.baseLift.L.v_unit.map j₁
  have hsp : Ideal.span {j₁ (D.chart.C.equation p)} = Ideal.span {MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ W.equationRemainder)} := by
    rw [hccPhi, Ideal.span_singleton_mul_left_unit hvu]
  have hjFF : j₁ (D.chart.C.equation p) ∈ Ideal.span {MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ W.equationRemainder)} := by
    rw [← hsp]; exact Ideal.mem_span_singleton_self _
  have hy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ W.equationRemainder))
      (MvPowerSeries.constantCoeff (W.powerSeriesMap W.denominator)) ≠ 0 := by
    have := W.untiltNorm_denominator 0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.constantCoeffAlgHom _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.isOpenUnitBallPoint_constantCoeffAlgHom Vp _)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.constantCoeffAlgHom_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.constantCoeffAlgHom_apply] at this
    rw [this]
    exact fun h0 => W.denominatorValue_ne_zero (Vp.eq_zero _ h0)
  have hcc : ∀ x, ∃ g : MvPowerSeries (Fin (D.baseChart.n + 0)) (WittVector p O),
      Ideal.Quotient.mk _ g = κ x ∧ MvPowerSeries.constantCoeff g = j₁ x := by
    intro x
    obtain ⟨d, a, hda⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.ConstantCoeffQuotient.exists_mul_pow_eq_of_mem_adjoin θ hk W.denominator W.numerators gen' hnum (memAdj x)
    have hcomp := hκ x a d hda
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (κ x)
    set y := MvPowerSeries.constantCoeff (W.powerSeriesMap W.denominator) with hydef
    set z := MvPowerSeries.constantCoeff (W.powerSeriesMap a) with hzdef
    have h1 : MvPowerSeries.constantCoeff g * y ^ d - z ∈
        Ideal.span {MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ W.equationRemainder)} := by
      rw [← hg, hι0, hι0, ← map_pow, ← map_mul, Ideal.Quotient.eq] at hcomp
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hcomp
      have := congrArg MvPowerSeries.constantCoeff hc
      rw [map_mul, map_sub, map_mul, map_pow] at this
      rw [← this]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    have h2 : j₁ x * y ^ d - z ∈ Ideal.span {MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ W.equationRemainder)} := by
      rw [hydef, hzdef, W.constantCoeff_powerSeriesMap, W.constantCoeff_powerSeriesMap, ← map_pow, ← map_mul, ← map_sub]
      have h0 : x * D.baseLift.L.Φ W.denominator ^ d - D.baseLift.L.Φ a ∈ Ideal.span {D.chart.C.equation p} := by
        apply hrel'
        rw [map_mul, map_mul, map_pow, map_pow]
        exact hda
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h0
      rw [← hc, map_mul]
      exact Ideal.mul_mem_left _ _ hjFF
    obtain ⟨g', hg', hcg'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.ConstantCoeffQuotient.exists_mk_eq_constantCoeff_eq Vp π₀ W.equationRemainder hπ g (j₁ x) y z d hy h1 h2
    exact ⟨g', hg'.trans hg, hcg'⟩
  have hbd : ∀ i ∈ D.chart.C.xs, ∀ (ε : Fin (D.baseChart.n + 0) → O)
      (ψ : MvPowerSeries (Fin (D.baseChart.n + 0)) (WittVector p O) →ₐ[WittVector p O] WittVector p O) g,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint Vp ε ψ → Ideal.Quotient.mk _ g = κ (D.chart.C.coord i) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ W.equationRemainder)) (ψ g) ≤ Vp.v (τ₁ i) := by
    intro i hi ε ψ g hψ hg
    obtain ⟨heq, hnorm⟩ := W.coordinateNumerator_spec i hi
    have hc1 := hκ (D.chart.C.coord i) (W.coordinateNumerator i) 1 (by
      rw [pow_one]
      have := hrel _ _ heq
      rw [map_mul, map_mul] at this
      exact this)
    rw [pow_one, ← hg, hι0, hι0, ← map_mul] at hc1
    have hr := _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.ConstantCoeffQuotient.untiltNorm_eq_of_mk_eq Vp π₀ W.equationRemainder hπ ψ hc1
    rw [hnorm ε ψ hψ, map_mul] at hr
    have hd := _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.ConstantCoeffQuotient.isDistinguished_map_distinguishedPowerSeries Vp π₀ W.equationRemainder hπ ψ
    rw [(_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hd).2.1, W.untiltNorm_denominator ε ψ hψ] at hr
    have ha : Vp.v W.denominatorValue ≠ 0 := fun h0 => W.denominatorValue_ne_zero (Vp.eq_zero _ h0)
    exact le_of_eq (mul_right_cancel₀ ha hr)
  exact ⟨κ, hFF, hcc, _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.ConstantCoeffQuotient.exists_mk_coord_eq_add_logFactor_mul Vp D.chart.C j₁ τ₁ π₀ W.equationRemainder κ hπ hL hsp hFF hcc hbd, hΦ⟩
end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartLiftsToPowerSeries.QuotientHom

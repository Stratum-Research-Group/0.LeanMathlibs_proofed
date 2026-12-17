import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.LevelZeroChart.LevelZeroCharts
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.ChartQuotientToField
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.ZeroSectionRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.EvalVarFieldLift
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.EvalVarFieldLiftSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.ZeroSectionQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.ReductionMap
section

universe u

section

variable {k : Type u} [CommRing k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {p : ℕ} [Fact p.Prime] {F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0} {N : ℕ} {l : ℕ} {X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'}
  {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K'} {R : Subalgebra k K'}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.reductionMap (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.LevelZeroChart p F₀ X' V R) : D.chart.S ⧸ Ideal.span {D.chart.C.equation p} →+* K' :=
  D.chart.A.val.toRingHom.comp (Ideal.Quotient.lift _ D.chart.σ (fun a ha => by
    rw [← D.chart.ker] at ha
    exact ha))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.reductionMap_mk (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.LevelZeroChart p F₀ X' V R) (s : D.chart.S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.reductionMap D (Ideal.Quotient.mk _ s) = ((D.chart.σ s : D.chart.A) : K') :=
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.fractionMap_compat (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.LevelZeroChart p F₀ X' V R) {S₁ : Type u} [CommRing S₁] (G₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.EtaleDeformationData p D.baseLift N S₁) (g₀ : S₁)
    (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection G₀ g₀ = 1) [IsDomain (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))]
    (T : K' →+* FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)))
    (hψ : ∀ sB, T (algebraMap K K' ((D.baseChart.σ sB : D.baseChart.A) : K)) =
        algebraMap _ _ (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
          (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ψ sB))))
    (hv : ∀ a, T (X'.v a) = algebraMap _ _ (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
          (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ι₁ (D.baseLift.v a)))))
    (h : K') (x y : Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
    (hxy : T h * algebraMap _ _ y = algebraMap _ _ x) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.reductionMap D (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G₀ g₀ hg x) = h * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.reductionMap D (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G₀ g₀ hg y) := by
  let ψ' : D.baseChart.S →+* (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)) :=
    (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))).comp
      ((Ideal.Quotient.mk (Ideal.span {G₀.FFn})).comp G₀.ψ)
  have hψFF : ψ' (D.baseChart.C.equation p) = 0 := by
    obtain ⟨v₀, -, h⟩ := G₀.baseEquation_eq_unit_mul
    have h0 : Ideal.Quotient.mk (Ideal.span {G₀.FFn}) G₀.FFn = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    simp only [ψ', RingHom.comp_apply, h, map_mul, h0, mul_zero, map_zero]
  obtain ⟨φ, hφ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionFieldHom.exists_ringHom_comp_eq_of_ker_eq_span D.baseChart.σ D.baseChart.surj _ D.baseChart.ker ψ' hψFF
  let t : MvPolynomial (Fin l) D.baseChart.A →+* (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)) :=
    MvPolynomial.eval₂Hom φ (fun a => algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
      (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ι₁ (D.baseLift.v a))))
  have hcomp : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.reductionMap D).comp ((_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G₀ g₀ hg).comp t) = _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionFieldHom.evalVar D.baseChart.A X'.v := by
    apply MvPolynomial.ringHom_ext
    · intro a
      obtain ⟨sB, rfl⟩ := D.baseChart.surj a
      have h1 : t (MvPolynomial.C (D.baseChart.σ sB)) = ψ' sB := by
        simp only [t, MvPolynomial.eval₂Hom_C, hφ]
      have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G₀ g₀ hg (ψ' sB) = Ideal.Quotient.mk _ (D.baseLift.L.Φ sB) := by
        simp only [ψ', RingHom.comp_apply]
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionFieldHom.zeroSection_baseChartMap]
      simp only [RingHom.comp_apply, h1, h2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.reductionMap_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionFieldHom.evalVar, MvPolynomial.eval₂Hom_C]
      exact D.chart_baseLift_eq sB
    · intro a
      have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G₀ g₀ hg (t (MvPolynomial.X a)) = Ideal.Quotient.mk _ (D.baseLift.v a) := by
        simp only [t, MvPolynomial.eval₂Hom_X']
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection_structureMap]
      simp only [RingHom.comp_apply, h2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.reductionMap_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionFieldHom.evalVar, MvPolynomial.eval₂Hom_X']
      exact D.chart_eq_value a
  have he : ∀ z, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.reductionMap D (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G₀ g₀ hg (t z)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionFieldHom.evalVar D.baseChart.A X'.v z := fun z => by
    rw [← hcomp]; rfl
  have hT : T.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionFieldHom.evalVar D.baseChart.A X'.v) = (algebraMap _ (FractionRing (Localization.Away
      (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)))).comp t := by
    apply MvPolynomial.ringHom_ext
    · intro a
      obtain ⟨sB, rfl⟩ := D.baseChart.surj a
      simp only [RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionFieldHom.evalVar, MvPolynomial.eval₂Hom_C, t, hφ]
      exact hψ sB
    · intro a
      simp only [RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionFieldHom.evalVar, MvPolynomial.eval₂Hom_X', t]
      exact hv a
  have hT' : ∀ z, T (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionFieldHom.evalVar D.baseChart.A X'.v z) = algebraMap _ _ (t z) := fun z => by
    rw [← RingHom.comp_apply, hT]; rfl
  obtain ⟨a, b, hb0, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.exists_eq_div_of_forall_subfield_eq_top (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionFieldHom.evalVar D.baseChart.A X'.v) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionFieldHom.evalVar_injective D.baseChart.A X'.v X'.indep)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionFieldHom.eq_top_of_range_evalVar_subset D.baseChart.A X'.v D.baseChart.chart.2.1 X'.gen) h
  have htb : algebraMap _ (FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))) (t b) ≠ 0 := by
    rw [← hT']; exact (map_ne_zero_iff _ T.injective).mpr hb0
  rw [map_div₀, hT', hT', div_mul_eq_mul_div, div_eq_iff htb, ← map_mul, ← map_mul] at hxy
  have h3 := congrArg (fun z => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.reductionMap D (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G₀ g₀ hg z))
    (IsFractionRing.injective (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)) _ hxy)
  simp only [map_mul, he] at h3
  rw [div_mul_eq_mul_div, eq_div_iff hb0, h3, mul_comm]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.coordinate_ne_zero (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.LevelZeroChart p F₀ X' V R) (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsStrictNormalCrossingsPrincipal (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X'.F.X X'.F.π) R) (i : Fin D.chart.n) (hi : i ∈ D.chart.C.xs) :
    ((D.chart.σ (D.chart.C.coord i) : D.chart.A) : K') ≠ 0 := by
  intro h0
  have hπ := D.chart.pi R D.mem_spec
  have hprod0 : (D.chart.σ (∏ j, D.chart.C.coord j ^ D.chart.C.α j) : D.chart.A) = 0 := by
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have := D.chart.C.α_pos i hi
    rw [map_pow, show D.chart.σ (D.chart.C.coord i) = 0 from Subtype.ext h0, zero_pow (by omega)]
  have hprod : ((D.chart.σ (∏ j, D.chart.C.coord j ^ D.chart.C.α j) : D.chart.A) : K') = 0 := by rw [hprod0]; rfl
  rw [hprod] at hπ
  have hsub : ∀ z, z ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X'.F.X X'.F.π R) → z = 0 := by
    rw [hπ]
    intro z hz
    have h1 : Submodule.span R ({0} : Set K') = ⊥ := Submodule.span_singleton_eq_bot.mpr rfl
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn, Submodule.span_eq, h1] at hz
    exact (Submodule.mem_bot R).mp hz
  obtain ⟨C, -⟩ := hS.1
  obtain ⟨a₀, ha₀, -, hrad⟩ := C.bdry
  have hmem : ((∏ j, C.e j ^ a₀ j : K'ˣ) : K') ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R {((∏ j, C.e j ^ a₀ j : K'ˣ) : K')} :=
    ⟨C.mem a₀ ha₀, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
  rw [← hrad] at hmem
  obtain ⟨-, n, hn⟩ := hmem
  exact (Units.ne_zero _) (pow_eq_zero_iff'.mp (hsub _ hn)).1

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.ReductionMap

import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryParameter.PulledBackParameter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.IdealProducts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.Lifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.SpecialFiberInput
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightedBlowupComparison.WeightGermRelations
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntLocalizationAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartData
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightedBlowupComparison.ChartRingComparison
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightedBlowupComparison.normalized_blowup_singleton_congr {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R : Subalgebra k K}
    {J J' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} (h : J R = J' R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup {R} J = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup {R} J' := by
  ext R'
  constructor
  · rintro ⟨R0, hR0, hrest⟩
    rw [Set.mem_singleton_iff] at hR0
    subst hR0
    rw [h] at hrest
    exact ⟨_, rfl, hrest⟩
  · rintro ⟨R0, hR0, hrest⟩
    rw [Set.mem_singleton_iff] at hR0
    subst hR0
    rw [← h] at hrest
    exact ⟨_, rfl, hrest⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightedBlowupComparison.ideal_eq_prod_span_weights {p : ℕ} [Fact p.Prime] {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E)
    (hWt : ∀ l : ℕ, D.gY.IsWeightIdeal (l : ℤ) (D.Il l)) (U : D.U.Ifff.subscheme.affineOpens) (hU : U ∈ D.gY.St) :
    D.weightIdealProduct.ideal U = ∏ l ∈ Finset.range κ.r0, Ideal.span (D.gY.wt U (l : ℤ) : Set Γ(D.U.Ifff.subscheme, U.1)) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum.weightIdealProduct, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.ideal_finset_prod]
  rw [← Fin.prod_univ_eq_prod_range (fun l => Ideal.span (D.gY.wt U (l : ℤ) : Set Γ(D.U.Ifff.subscheme, U.1)))]
  exact Finset.prod_congr rfl (fun l _ => hWt l U hU)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightedBlowupComparison.transformed_section_eq {p : ℕ} [Fact p.Prime] {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowup κ E)
    (hUp : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOf E X.D.Er X.D.q X.D.t) (hr0 : X.D.Er.r0 = κ.r0) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.specialFiberBoundary X = X.σ.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.boundaryFunction X.D ^ κ.r0 * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.unitFunction X.D) := by
  have hq := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.rootTorsor_pulls_back_boundary_equation E X.D.Er X.D.q X.D.t hUp
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.specialFiberBoundary, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryParameter.pulledBackParameter, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.boundaryFunction, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.unitFunction, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hq,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.boundaryFunction, map_mul, map_pow, hr0]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightedBlowupComparison.weighted_blowup_comparison_of_chart_ring (p : ℕ) [Fact p.Prime] (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.ExistsGoodGradedChart.{u} p) (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.GradedChartToroidal.{u} p) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.NormalizedBlowupStalks.{u}) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.ToroidalAboveBoundary.{u} p := by
  intro Tr κ δ E X hIn x hx
  have hD := hIn.2.2.1
  have hNBl : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup X.σ X.D.weightIdealProduct := hD.2
  obtain ⟨hUp, -, hr0, -, -, -, -, -, hgY, -, -, hWt, -⟩ := hD.1
  obtain ⟨U, hU, hyU, alg, hG⟩ := hC Tr κ δ E X hIn (X.σ.base x)
  obtain ⟨K', K'', i1, i2, i3, i4, i5, i6, i7, i8, ι, c, f, hinj, hf, hTS, hdict, hISw⟩ :=
    hT Γ(X.D.U.Ifff.subscheme, U.1) (X.D.gY.wt U) κ.r0 _ _ hG
  have hnoeth : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) :=
    inferInstance
  let ψ : Γ(X.D.U.Ifff.subscheme, U.1) ≃+* ι.range := (AlgEquiv.ofInjective ι hinj).toRingEquiv
  have hψ : (fun a => ((ψ a : ι.range) : K'')) = fun a => ι a := rfl
  have hxU : x ∈ X.σ ⁻¹ᵁ U.1 := hyU
  obtain ⟨R, hR, R'', hR'', e, he⟩ := hN (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K'' X.D.U.Ifff.subscheme X.FS X.D.weightIdealProduct X.σ hNBl U ι.range ψ
    hTS.chart x hxU
  have hT0 : ι (X.D.U.Ifff.subscheme.presheaf.map (homOfLE le_top).op (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.boundaryFunction X.D)) ≠ 0 :=
    fun h0 => hTS.tr (h0 ▸ isAlgebraic_zero)
  have hres : ∀ s : Γ(X.D.U.Ifff.subscheme, ⊤), X.FS.presheaf.germ ⊤ x trivial (X.σ.appTop s) =
      X.FS.presheaf.germ (X.σ ⁻¹ᵁ U.1) x hxU
        (X.σ.app U.1 (X.D.U.Ifff.subscheme.presheaf.map (homOfLE le_top).op s)) := by
    intro s
    calc X.FS.presheaf.germ ⊤ x trivial (X.σ.appTop s)
        = X.σ.stalkMap x (X.D.U.Ifff.subscheme.presheaf.germ ⊤ (X.σ.base x) trivial s) :=
          (X.σ.germ_stalkMap_apply ⊤ x trivial s).symm
      _ = X.σ.stalkMap x (X.D.U.Ifff.subscheme.presheaf.germ U.1 (X.σ.base x) hyU
            (X.D.U.Ifff.subscheme.presheaf.map (homOfLE le_top).op s)) := by
          rw [TopCat.Presheaf.germ_res_apply]
      _ = _ := X.σ.germ_stalkMap_apply U.1 x hyU _
  have hTe : ((e (X.FS.presheaf.germ ⊤ x trivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.specialFiberBoundary X)) : R'') : K'') = algebraMap K' K'' f := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightedBlowupComparison.transformed_section_eq X hUp.1 hr0, hres, he, hf]
    show ι _ = _
    simp only [map_mul, map_pow]
  refine ⟨K', K'', i1, i2, i3, i4, i5, i6, i7, i8, _, ι.range, c, f, R, R'', e, hTS, hR, ?_, hTe, ?_, ?_⟩
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightedBlowupComparison.normalized_blowup_singleton_congr (J' := fun R0 => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R0 ((fun a => ((ψ a : ι.range) : K'')) ''
      (X.D.weightIdealProduct.ideal U : Set Γ(X.D.U.Ifff.subscheme, U.1)))) ?_]
    · exact hR''
    · rw [hψ, hISw R hR, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightedBlowupComparison.ideal_eq_prod_span_weights X.D hWt U hU]
  · intro U' hU' hx' l g hg
    obtain ⟨d, a, b, ha, hb, hb0, hrel⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightedBlowupComparison.exists_weight_germ_relation X.D.gY hgY hU hG.1 hU' (X.σ.base x) hyU hx' l g hg
    have h2 := congrArg (X.σ.stalkMap x) hrel
    simp only [map_mul, Scheme.Hom.germ_stalkMap_apply] at h2
    rw [X.σ.germ_stalkMap_apply U'.1 x hx' g] at h2
    have h3 := congrArg (fun z => ((e z : R'') : K'')) h2
    simp only [map_mul, MulMemClass.coe_mul, he] at h3
    change _ * ι b = ι a at h3
    obtain ⟨hA, hAe⟩ := hdict (l + d) a ha
    obtain ⟨hB, hBe⟩ := hdict d b hb
    have hιb : ι b ≠ 0 := (map_ne_zero_iff ι hinj).mpr hb0
    have hB0 : hB ≠ 0 := by
      rintro rfl
      apply hιb
      rw [hBe, map_zero, zero_mul]
    rw [hAe, hBe] at h3
    have hBT : algebraMap K' K'' hB * ι (X.D.U.Ifff.subscheme.presheaf.map (homOfLE le_top).op (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.boundaryFunction X.D)) ^ d ≠ 0 :=
      mul_ne_zero ((map_ne_zero _).mpr hB0) (zpow_ne_zero _ hT0)
    refine ⟨hA / hB, ?_⟩
    rw [eq_div_of_mul_eq hBT h3, map_div₀, zpow_add₀ hT0]
    field_simp
  · refine ⟨hTe ▸ (e _).2, fun hu => hx ?_⟩
    refine (isUnit_map_iff e _).mp (IsUnit.of_mul_eq_one (⟨_, hu.2.2⟩ : R'') (Subtype.ext ?_))
    simp only [MulMemClass.coe_mul, hTe, OneMemClass.coe_one]
    exact mul_inv_cancel₀ hu.2.1

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightedBlowupComparison.ChartRingComparison

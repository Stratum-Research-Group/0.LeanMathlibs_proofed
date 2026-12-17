import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartLiftsToPowerSeries.PowerSeriesLiftData.PowerSeriesLiftData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.OverBaseConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.IsomorphismConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.WindowConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData.NaturalChartData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittChartNorms.FiniteTypeGenerators
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TeichmullerExpansion.TeichmullerExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.BallParametrizationSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.WindowData
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.chart_reduction_exists_open {sB s : ℕ} {Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {ρ : X.V ⟶ Bs.X.V} (hO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase Bs X ρ)
    (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData Bs X ρ) (f : (D.baseChart.S ⧸ Ideal.span {D.baseChart.C.equation p}) →+* (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}))
    (hf2 : Spec.map (CommRingCat.ofHom f) ≫ D.baseChart.c = D.chart.c ≫ ρ) :
    ∃ W : (Spec (CommRingCat.of (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}))).Opens,
      (∀ y, y ∈ W → ∀ y', y' ⤳ y → y' ∈ W) ∧ (∃ y, y ∈ W) ∧ IsOpenImmersion (W.ι ≫ Spec.map (CommRingCat.ofHom f)) := by
  obtain ⟨U, hU, hiso⟩ := hO.2.2.1
  have := hiso
  have := D.chart_isOpenImmersion
  have := D.baseChart_isOpenImmersion
  have : IsDomain (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}) := D.chart_isStrict.2.1
  let W : (Spec (CommRingCat.of (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}))).Opens := (D.chart.c ≫ ρ) ⁻¹ᵁ U
  have hr : Set.range (W.ι ≫ D.chart.c) ⊆ Set.range (ρ ⁻¹ᵁ U).ι := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact y.2
  have hc' : IsOpenImmersion.lift (ρ ⁻¹ᵁ U).ι (W.ι ≫ D.chart.c) hr ≫ (ρ ⁻¹ᵁ U).ι = W.ι ≫ D.chart.c :=
    IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion (IsOpenImmersion.lift (ρ ⁻¹ᵁ U).ι (W.ι ≫ D.chart.c) hr) := by
    have : IsOpenImmersion (IsOpenImmersion.lift (ρ ⁻¹ᵁ U).ι (W.ι ≫ D.chart.c) hr ≫ (ρ ⁻¹ᵁ U).ι) := by
      rw [hc']; infer_instance
    exact IsOpenImmersion.of_comp _ (ρ ⁻¹ᵁ U).ι
  have hcomp : (W.ι ≫ Spec.map (CommRingCat.ofHom f)) ≫ D.baseChart.c =
      IsOpenImmersion.lift (ρ ⁻¹ᵁ U).ι (W.ι ≫ D.chart.c) hr ≫ (ρ ∣_ U) ≫ U.ι := by
    rw [morphismRestrict_ι, ← Category.assoc, hc', Category.assoc, hf2, Category.assoc]
  have : IsOpenImmersion ((W.ι ≫ Spec.map (CommRingCat.ofHom f)) ≫ D.baseChart.c) := by
    rw [hcomp]; infer_instance
  have hoi : IsOpenImmersion (W.ι ≫ Spec.map (CommRingCat.ofHom f)) := IsOpenImmersion.of_comp _ D.baseChart.c
  have hne : ∃ y : Spec (CommRingCat.of (D.chart.S ⧸ Ideal.span {D.chart.C.equation p})), D.chart.c y ∉ (X.π.support : Set X.V) := by
    by_contra hcon
    push Not at hcon
    have hnd : IsNowhereDense (X.π.support : Set X.V) := X.crs.2.2.2.2.2.2.1
    have hopen : IsOpen (Set.range D.chart.c) := D.chart.c.isOpenEmbedding.isOpen_range
    obtain ⟨y0⟩ : Nonempty (PrimeSpectrum (D.chart.S ⧸ Ideal.span {D.chart.C.equation p})) := inferInstance
    have hsub : Set.range D.chart.c ⊆ interior (closure (X.π.support : Set X.V)) :=
      interior_maximal (by rintro _ ⟨y, rfl⟩; exact subset_closure (hcon y)) hopen
    have h0 := hsub ⟨y0, rfl⟩
    rw [hnd] at h0
    exact h0
  obtain ⟨y, hy⟩ := hne
  have hyW : y ∈ W := by
    show ρ (D.chart.c y) ∈ (U : Set Bs.X.V)
    rw [hU]
    intro hm
    apply hy
    rw [hO.2.1, Scheme.IdealSheafData.support_comap]
    exact hm
  exact ⟨W, fun y hy y' hy' => hy'.mem_open W.isOpen hy, ⟨y, hyW⟩, hoi⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.chart_reduction_injective {sB s : ℕ} {Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {ρ : X.V ⟶ Bs.X.V} (hO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase Bs X ρ)
    (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData Bs X ρ) (f : (D.baseChart.S ⧸ Ideal.span {D.baseChart.C.equation p}) →+* (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}))
    (hf2 : Spec.map (CommRingCat.ofHom f) ≫ D.baseChart.c = D.chart.c ≫ ρ) : Function.Injective f := by
  have : IsDomain (D.baseChart.S ⧸ Ideal.span {D.baseChart.C.equation p}) := D.baseChart_isStrict.2.1
  rw [injective_iff_map_eq_zero]
  intro a hfx
  obtain ⟨W, -, ⟨y, hyW⟩, hoi⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.chart_reduction_exists_open hO D f hf2
  have hopen : IsOpen (Set.range (W.ι ≫ Spec.map (CommRingCat.ofHom f))) :=
    (W.ι ≫ Spec.map (CommRingCat.ofHom f)).isOpenEmbedding.isOpen_range
  have hdense : Dense (Set.range (W.ι ≫ Spec.map (CommRingCat.ofHom f))) := hopen.dense ⟨_, ⟨⟨y, hyW⟩, rfl⟩⟩
  have hZ : Set.range (W.ι ≫ Spec.map (CommRingCat.ofHom f)) ⊆ PrimeSpectrum.zeroLocus {a} := by
    rintro _ ⟨z, rfl⟩
    refine (PrimeSpectrum.mem_zeroLocus _ _).2 (Set.singleton_subset_iff.2 ?_)
    show f a ∈ (z.1 : PrimeSpectrum _).asIdeal
    rw [hfx]
    exact zero_mem _
  have huniv : PrimeSpectrum.zeroLocus {a} = Set.univ := by
    have := closure_minimal hZ (PrimeSpectrum.isClosed_zeroLocus _)
    exact Set.eq_univ_of_forall fun z => this (hdense z)
  have hbot : (⊥ : PrimeSpectrum (D.baseChart.S ⧸ Ideal.span {D.baseChart.C.equation p})) ∈ PrimeSpectrum.zeroLocus {a} := by
    rw [huniv]; exact Set.mem_univ _
  rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff] at hbot
  exact hbot

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.reductionMapInjective : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ReductionMapInjective.{u} p := by
  intro sB Bs s X ρ hO hMC D x hx
  obtain ⟨f, hf1, hf2⟩ := D.exists_reduction_comm
  have hfx : f (Ideal.Quotient.mk _ x) = 0 := by
    have := congrArg (fun g => g x) hf1
    simp only [RingHom.comp_apply] at this
    rw [this, Ideal.Quotient.eq_zero_iff_mem]
    exact hx
  have h0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.chart_reduction_injective hO D f hf2 (hfx.trans (map_zero f).symm)
  exact Ideal.Quotient.eq_zero_iff_mem.1 h0

end

section

variable {p : ℕ} [Fact p.Prime]

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.chart_reduction_exists_fraction {sB s : ℕ} {Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {ρ : X.V ⟶ Bs.X.V}
    (hO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase Bs X ρ) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData Bs X ρ)
    (f : (D.baseChart.S ⧸ Ideal.span {D.baseChart.C.equation p}) →+* (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}))
    (hf2 : Spec.map (CommRingCat.ofHom f) ≫ D.baseChart.c = D.chart.c ≫ ρ) (c : D.chart.S ⧸ Ideal.span {D.chart.C.equation p}) :
    ∃ a b, f b ≠ 0 ∧ c * f b = f a := by
  have : IsDomain (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}) := D.chart_isStrict.2.1
  have : IsDomain (D.baseChart.S ⧸ Ideal.span {D.baseChart.C.equation p}) := D.baseChart_isStrict.2.1
  have finj := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.chart_reduction_injective hO D f hf2
  obtain ⟨W, hgen, ⟨y, hyW⟩, hoi⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.chart_reduction_exists_open hO D f hf2
  obtain ⟨P, hP⟩ : ∃ P : PrimeSpectrum (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}), P = ⊥ := ⟨_, rfl⟩
  have hPW : P ∈ W := hgen y hyW P ((PrimeSpectrum.le_iff_specializes _ _).1 (by rw [hP]; exact bot_le))
  have hPr : P ∈ Set.range W.ι := by rw [Scheme.Opens.range_ι]; exact hPW
  obtain ⟨w, hw⟩ := hPr
  have hiso : IsIso ((Spec.map (CommRingCat.ofHom f)).stalkMap P) := by
    have h1 : IsIso ((W.ι ≫ Spec.map (CommRingCat.ofHom f)).stalkMap w) := inferInstance
    rw [Scheme.Hom.stalkMap_comp] at h1
    have h2 := IsIso.of_isIso_comp_right ((Spec.map (CommRingCat.ofHom f)).stalkMap (W.ι w)) (W.ι.stalkMap w)
    rw [hw] at h2
    exact h2
  have hsurj : Function.Surjective
      (Localization.localRingHom (PrimeSpectrum.comap (CommRingCat.ofHom f).hom P).asIdeal P.asIdeal (CommRingCat.ofHom f).hom rfl) := by
    intro z
    obtain ⟨t, ht⟩ := (ConcreteCategory.bijective_of_isIso ((Spec.map (CommRingCat.ofHom f)).stalkMap P)).2
      ((Spec.stalkIso (CommRingCat.of (D.chart.S ⧸ Ideal.span {D.chart.C.equation p})) P).inv z)
    refine ⟨(Spec.stalkIso (CommRingCat.of (D.baseChart.S ⧸ Ideal.span {D.baseChart.C.equation p})) (PrimeSpectrum.comap (CommRingCat.ofHom f).hom P)).hom t, ?_⟩
    apply (ConcreteCategory.bijective_of_isIso
      (Spec.stalkIso (CommRingCat.of (D.chart.S ⧸ Ideal.span {D.chart.C.equation p})) P).inv).1
    exact (Scheme.localRingHom_comp_stalkIso_apply (CommRingCat.ofHom f) P t).trans ht
  obtain ⟨z, hz⟩ := hsurj (algebraMap _ (Localization.AtPrime P.asIdeal) c)
  obtain ⟨⟨a, ⟨b, hb⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (PrimeSpectrum.comap (CommRingCat.ofHom f).hom P).asIdeal.primeCompl z
  have hfb : f b ≠ 0 := by
    intro h0
    apply hb
    show (CommRingCat.ofHom f).hom b ∈ P.asIdeal
    rw [hP]
    show f b ∈ (⊥ : Ideal _)
    rw [h0]; exact zero_mem _
  refine ⟨a, b, hfb, ?_⟩
  rw [Localization.localRingHom_mk'] at hz
  have hz' := (IsLocalization.eq_mk'_iff_mul_eq).1 hz.symm
  rw [← map_mul] at hz'
  have hinj : Function.Injective (algebraMap (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}) (Localization.AtPrime P.asIdeal)) :=
    IsLocalization.injective (M := P.asIdeal.primeCompl) (Localization.AtPrime P.asIdeal) (by
      intro w hw
      rw [mem_nonZeroDivisors_iff_ne_zero]
      intro h0; apply hw; rw [h0]; exact zero_mem _)
  exact hinj hz'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.reductionFractionsFromBase : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ReductionFractionsFromBase.{u} p := by
  intro sB Bs s X ρ hO hMC D x
  have : IsDomain (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}) := D.chart_isStrict.2.1
  obtain ⟨f, hf1, hf2⟩ := D.exists_reduction_comm
  have finj := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.chart_reduction_injective hO D f hf2
  have hθ : ∀ y : D.baseChart.S, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartLiftsToPowerSeries.baseToFractionRing D y = algebraMap _ _ (f (Ideal.Quotient.mk _ y)) := by
    intro y
    have := congrArg (fun g => g y) hf1
    simp only [RingHom.comp_apply] at this
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartLiftsToPowerSeries.baseToFractionRing, RingHom.comp_apply, this]
  obtain ⟨a', b', hb', rfl⟩ := IsFractionRing.div_surjective (A := D.chart.S ⧸ Ideal.span {D.chart.C.equation p}) x
  have hb0 : b' ≠ 0 := nonZeroDivisors.ne_zero hb'
  obtain ⟨a1, b1, hb1, e1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.chart_reduction_exists_fraction hO D f hf2 a'
  obtain ⟨a2, b2, hb2, e2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.chart_reduction_exists_fraction hO D f hf2 b'
  have ha2 : f a2 ≠ 0 := by rw [← e2]; exact mul_ne_zero hb0 hb2
  obtain ⟨A1, hA1⟩ := Ideal.Quotient.mk_surjective (a1 * b2)
  obtain ⟨B1, hB1⟩ := Ideal.Quotient.mk_surjective (b1 * a2)
  have hinj := IsFractionRing.injective (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}) (FractionRing (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}))
  have hb'' : algebraMap (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}) (FractionRing (D.chart.S ⧸ Ideal.span {D.chart.C.equation p})) b' ≠ 0 :=
    (map_ne_zero_iff _ hinj).2 hb0
  refine ⟨A1, B1, ?_, ?_⟩
  · rw [hθ, hB1, map_mul]
    exact (map_ne_zero_iff _ hinj).2 (mul_ne_zero hb1 ha2)
  · rw [hθ, hθ, hA1, hB1]
    simp only [map_mul]
    rw [← e1, ← e2]
    simp only [map_mul]
    field_simp

end

section

variable {p : ℕ} [Fact p.Prime]

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.baseChart_reduction_isIntegrallyClosed {sB s : ℕ} {Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {ρ : X.V ⟶ Bs.X.V}
    (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData Bs X ρ) : IsIntegrallyClosed (D.baseChart.S ⧸ Ideal.span {D.baseChart.C.equation p}) := by
  have : IsDomain (D.baseChart.S ⧸ Ideal.span {D.baseChart.C.equation p}) := D.baseChart_isStrict.2.1
  have := D.baseChart_isOpenImmersion
  refine IsIntegrallyClosed.of_localization_maximal (fun q _ hq => ?_)
  let Q : PrimeSpectrum (D.baseChart.S ⧸ Ideal.span {D.baseChart.C.equation p}) := ⟨q, hq.isPrime⟩
  have hreg : IsRegularLocalRing (Bs.X.V.presheaf.stalk (D.baseChart.c Q)) := Bs.X.crs.2.2.2.2.1 _
  have hicl : IsIntegrallyClosed (Bs.X.V.presheaf.stalk (D.baseChart.c Q)) := _root_.Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing _
  let e := asIso (D.baseChart.c.stalkMap Q) ≪≫ Spec.stalkIso (CommRingCat.of (D.baseChart.S ⧸ Ideal.span {D.baseChart.C.equation p})) Q
  exact IsIntegrallyClosed.of_equiv e.commRingCatIsoToRingEquiv

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.reductionIntegrallyClosed : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ReductionIntegrallyClosed.{u} p := by
  intro sB Bs s X ρ hO hMC D x hx
  obtain ⟨P, hPm, hP0⟩ := hx
  have : IsDomain (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}) := D.chart_isStrict.2.1
  have : IsDomain (D.baseChart.S ⧸ Ideal.span {D.baseChart.C.equation p}) := D.baseChart_isStrict.2.1
  have hnorm := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.baseChart_reduction_isIntegrallyClosed D
  obtain ⟨f, hf1, hf2⟩ := D.exists_reduction_comm
  have finj := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.chart_reduction_injective hO D f hf2
  let g : (D.baseChart.S ⧸ Ideal.span {D.baseChart.C.equation p}) →+* FractionRing (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}) :=
    (algebraMap _ _).comp f
  have ginj : Function.Injective g := (IsFractionRing.injective _ _).comp finj
  letI : Algebra (D.baseChart.S ⧸ Ideal.span {D.baseChart.C.equation p}) (FractionRing (D.chart.S ⧸ Ideal.span {D.chart.C.equation p})) := g.toAlgebra
  have : FaithfulSMul (D.baseChart.S ⧸ Ideal.span {D.baseChart.C.equation p}) (FractionRing (D.chart.S ⧸ Ideal.span {D.chart.C.equation p})) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 ginj
  have hθ : ∀ y : D.baseChart.S, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartLiftsToPowerSeries.baseToFractionRing D y = g (Ideal.Quotient.mk _ y) := by
    intro y
    have := congrArg (fun g => g y) hf1
    simp only [RingHom.comp_apply] at this
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartLiftsToPowerSeries.baseToFractionRing, g, RingHom.comp_apply, this]
  have : IsFractionRing (D.baseChart.S ⧸ Ideal.span {D.baseChart.C.equation p}) (FractionRing (D.chart.S ⧸ Ideal.span {D.chart.C.equation p})) := by
    apply IsFractionRing.of_field
    intro z
    obtain ⟨a, b, hb, e⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.reductionFractionsFromBase sB Bs s X ρ hO hMC D z
    refine ⟨Ideal.Quotient.mk _ a, Ideal.Quotient.mk _ b, ?_⟩
    simp only [hθ] at hb e
    show z = g _ / g _
    rw [eq_div_iff hb]
    exact e
  have hcomp : (algebraMap (D.baseChart.S ⧸ Ideal.span {D.baseChart.C.equation p}) (FractionRing (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}))).comp
      (Ideal.Quotient.mk _) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartLiftsToPowerSeries.baseToFractionRing D := RingHom.ext fun y => (hθ y).symm
  have hint : IsIntegral (D.baseChart.S ⧸ Ideal.span {D.baseChart.C.equation p}) x := by
    refine ⟨P.map (Ideal.Quotient.mk _), hPm.map _, ?_⟩
    rw [Polynomial.eval₂_map, hcomp]
    exact hP0
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨y', by rw [hθ]; exact hy⟩

end

section
variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.existsWindowData_of_reduction (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ReductionMapInjective.{u} p) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ReductionIntegrallyClosed.{u} p) (hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ReductionFractionsFromBase.{u} p) (hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.WindowDenominators.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ExistsWindowData.{u} p := by
  intro sB Bs s X ρ hO hMC hE D O _ _ _ Vp hAC hF1 j₁ τ₁ hL hD
  obtain ⟨⟨J', hJ'⟩, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsUniquePowerSeriesExtension (p := p) (O := O) D.chart.n D.chart.S D.chart.C j₁
  obtain ⟨⟨J, hJ⟩, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsUniquePowerSeriesExtension (p := p) (O := O) D.baseChart.n D.baseChart.S D.baseChart.C (j₁.comp D.baseLift.L.Φ)
  obtain ⟨⟨τB, hLB, hπB⟩, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.logLiftFunctoriality Vp D.baseChart.n D.baseChart.S D.chart.n D.chart.S D.baseChart.C D.chart.C D.baseLift.L j₁ τ₁ J' J hL hJ' hJ
  have hπ0 : Vp.v (∏ i, τ₁ i ^ D.chart.C.α i) ≠ 0 := fun h0 => hL.2.1 (Vp.eq_zero _ h0)
  obtain ⟨ρ₀, hρ⟩ := Vp.exists_val (Vp.v (∏ i, τ₁ i ^ D.chart.C.α i) ^ Bs.N) (pow_pos (pos_iff_ne_zero.2 hπ0) _)
    (pow_le_one₀ (by positivity) (Vp.le_one _))
  have hDB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ((j₁.comp D.baseLift.L.Φ) (D.baseChart.C.equation p)) := by
    rw [RingHom.comp_apply, D.baseLift.L.map_relation, map_mul]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TeichmullerExpansion.isDistinguished_unit_mul Vp (D.baseLift.L.v_unit.map j₁) hD
  obtain ⟨ιB, h, hFF, hcc, ht⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.existsBallParametrization p O Vp D.baseChart.n 0 D.baseChart.S D.baseChart.C (j₁.comp D.baseLift.L.Φ) τB ρ₀ hLB hDB
  obtain ⟨fA, -⟩ := D.baseChart_isStrict.2.2.1
  obtain ⟨fS, hfS⟩ := D.chart_isStrict.2.2.1
  obtain ⟨r, gen, hgen⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittChartNorms.exists_generators_of_finiteType D.baseLift.L.Φ fA fS hfS
  obtain ⟨s0, a0, num, numx, hs0, ha0, hs0n, hnum, hbd, hx⟩ :=
    hW sB Bs s X ρ hO hMC hE D O Vp hAC hF1 j₁ τ₁ hL hD τB ρ₀ ιB h hLB hπB hρ hFF hcc ht r gen
  refine ⟨⟨τB, ρ₀, ιB, h, s0, a0, r, gen, num, numx, hLB, hπB, hρ, hFF, hcc, ht, ?_, hC sB Bs s X ρ hO hMC D,
    hF sB Bs s X ρ hO hMC D, hs0, ha0, hs0n, ?_, hnum, hbd, hx⟩⟩
  · intro x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 (hI sB Bs s X ρ hO hMC D x hx)
    exact Ideal.mem_span_singleton'.2 ⟨ιB y, by rw [map_mul, hFF]⟩
  · intro x
    obtain ⟨P, hP⟩ := hgen x
    exact ⟨P, by rw [hP, sub_self]; exact zero_mem _⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.existsWindowData_of_windowDenominators (hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.WindowDenominators.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ExistsWindowData.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.existsWindowData_of_reduction _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.reductionMapInjective _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.reductionIntegrallyClosed _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.reductionFractionsFromBase hW

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.WindowData

import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.SmoothReduced
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData.NaturalChartData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ComparisonRing.ComparisonRing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.TiltMorphisms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ZeroLocusAndClosedPoint
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.CorrespondenceOnNaturalCharts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.valuation_of_isUnit {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {w : O} (hw : IsUnit w) :
    Vp.v w = 1 := by
  obtain ⟨w', hw'⟩ := hw.exists_right_inv
  have h1 : Vp.v w * Vp.v w' = 1 := by rw [← map_mul, hw', map_one]
  have h2 := Vp.le_one w
  have h3 := Vp.le_one w'
  by_contra hne
  have hlt : Vp.v w < 1 := lt_of_le_of_ne h2 hne
  have : Vp.v w * Vp.v w' < 1 := lt_of_le_of_lt (mul_le_of_le_one_right zero_le h3) hlt
  rw [h1] at this
  exact lt_irrefl _ this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.mem_maximalIdeal_iff_valuation_lt_one {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) [IsLocalRing O]
    (x : O) : x ∈ IsLocalRing.maximalIdeal O ↔ V.v x < 1 :=
  (IsLocalRing.mem_maximalIdeal x).trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltLocalRing.mem_nonunits_iff_v_lt_one V x)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.isTiltPoint_of_tiltRead {sB s : ℕ} {Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {ρ : X.V ⟶ Bs.X.V} {D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData Bs X ρ}
    {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {τb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing D.chart.S p →+* O}
    {β : Fin D.baseChart.n → O} {τb'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing D.chart.S p →+* O} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.IsTiltReading D Vp τb β τb'') (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint Vp D.chart.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint Vp D.chart.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb'') := by
  classical
  obtain ⟨_, _, _, _, hu⟩ := h
  choose! w hw using hu
  have key : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.chart.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb'') = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.chart.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) * ∏ i, (if i ∈ D.chart.C.xs then w i else 1) ^ D.chart.C.α i := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    by_cases hi : i ∈ D.chart.C.xs
    · rw [if_pos hi, ← mul_pow]
      show (τb'' (Ideal.Quotient.mk _ (D.chart.C.coord i))) ^ _ = (τb (Ideal.Quotient.mk _ (D.chart.C.coord i)) * w i) ^ _
      rw [(hw i hi).2.1]
    · rw [if_neg hi, D.chart.C.α_zero i hi]
      simp
  have hU : IsUnit (∏ i, (if i ∈ D.chart.C.xs then w i else 1) ^ D.chart.C.α i) := by
    refine Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one (fun i _ => ?_)
    by_cases hi : i ∈ D.chart.C.xs
    · rw [if_pos hi]
      exact (hw i hi).1.pow _
    · rw [if_neg hi, one_pow]
      exact isUnit_one
  refine ⟨?_, ?_⟩
  · rw [key]
    exact fun h0 => hT.1 ((hU.mul_left_eq_zero).1 h0)
  · rw [key, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.valuation_of_isUnit Vp hU, mul_one]
    exact hT.2

section
variable {sB s : ℕ} {Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {ρ : X.V ⟶ Bs.X.V} {D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData Bs X ρ}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.correspondenceVariety (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ComparisonRing D) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p D.chart.S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) where
  X := Spec (CommRingCat.of T.Carrier)
  s := Spec.map (CommRingCat.ofHom T.firstMap) ≫ tb.e.inv ≫ tb.Vb.s
  reduced := by
    haveI : IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing D.chart.S p) := D.chart_isStrict.1
    letI := T.firstMap.toAlgebra
    haveI : Algebra.Smooth (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing D.chart.S p) T.Carrier := T.firstMap_smooth
    haveI : IsReduced T.Carrier := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.smooth_isReduced (A := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing D.chart.S p)
    infer_instance
  separated := by
    have := tb.Vb.separated
    infer_instance
  lft := by
    have := tb.Vb.lft
    haveI : Smooth (Spec.map (CommRingCat.ofHom T.firstMap)) := HasRingHomProperty.Spec_iff.2 T.firstMap_smooth
    infer_instance
  qc := by
    have := tb.Vb.qc
    infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.smooth_firstMap (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ComparisonRing D) : Smooth (Spec.map (CommRingCat.ofHom T.firstMap)) :=
  HasRingHomProperty.Spec_iff.2 T.firstMap_smooth

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.smooth_secondMap (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ComparisonRing D) : Smooth (Spec.map (CommRingCat.ofHom T.secondMap)) :=
  HasRingHomProperty.Spec_iff.2 T.secondMap_smooth

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.firstMap_structure_eq_secondMap (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ComparisonRing D) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p D.chart.S) :
    Spec.map (CommRingCat.ofHom T.secondMap) ≫ tb.e.inv ≫ tb.Vb.s = Spec.map (CommRingCat.ofHom T.firstMap) ≫ tb.e.inv ≫ tb.Vb.s := by
  rw [← Spec.map_preimage (tb.e.inv ≫ tb.Vb.s), ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext1
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.uliftZMod_ringHom_ext _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.preimage_color_eq (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ComparisonRing D) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p D.chart.S) (m : Fin s) :
    (Spec.map (CommRingCat.ofHom T.firstMap) ≫ tb.e.inv).base ⁻¹' tb.colour D.chart.C D.colors m =
      (Spec.map (CommRingCat.ofHom T.secondMap) ≫ tb.e.inv).base ⁻¹' tb.colour D.chart.C D.colors m := by
  have hL : ∀ m, D.colors m ⊆ D.chart.C.xs := fun m => (D.chart_isStrict.2.2.2.2.2.2.2 m).1
  have hinv : ∀ y, tb.e.hom (tb.e.inv y) = y := fun y => by
    rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
    rfl
  ext x
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt.colour, Set.mem_preimage, Set.mem_iUnion]
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hinv, hinv]
  refine exists_congr (fun l => exists_congr (fun hl => ?_))
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.mem_tiltCoordZeroLocus_iff, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.mem_tiltCoordZeroLocus_iff]
  change T.firstMap _ ∈ x.asIdeal ↔ T.secondMap _ ∈ x.asIdeal
  obtain ⟨w, hw, hb⟩ := T.secondMap_eq_firstMap_mul_unit l (hL m hl)
  rw [hb]
  exact (Ideal.mul_unit_mem_iff_mem _ hw).symm

end

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.correspondenceLocus {sB s : ℕ} {Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {ρ : X.V ⟶ Bs.X.V} {D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData Bs X ρ}
    (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ComparisonRing D) : Set (PrimeSpectrum T.Carrier) :=
  PrimeSpectrum.zeroLocus (Set.range T.coordinates ∪ Set.range (fun k => T.secondMap k - T.firstMap k))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.TiltCorrespondenceOnNaturalCharts (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (sB : ℕ) (Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB) (s : ℕ) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (ρ : X.V ⟶ Bs.X.V),
    ∀ (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData Bs X ρ) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p D.chart.S),
  ∃ (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p)) (a b : R.X ⟶ tb.Vb.X) (Sg : Set R.X),
    Smooth a ∧ Smooth b ∧ a ≫ tb.Vb.s = R.s ∧ b ≫ tb.Vb.s = R.s ∧
    (∀ m, a ⁻¹' tb.colour D.chart.C D.colors m = b ⁻¹' tb.colour D.chart.C D.colors m) ∧
    (∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
      ∀ (ρ' : Spec (CommRingCat.of O) ⟶ R.X), (∀ x, IsClosed ({x} : Set (Spec (CommRingCat.of O))) → ρ'.base x ∈ Sg) →
      ∀ τb : (D.chart.S ⧸ Ideal.span {((p : ℕ) : D.chart.S)}) →+* O, ρ' ≫ a = tb.point τb → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint Vp D.chart.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) →
      ∃ (β : Fin D.baseChart.n → O) (τb'' : (D.chart.S ⧸ Ideal.span {((p : ℕ) : D.chart.S)}) →+* O),
        (∀ i, Vp.v (β i) < 1) ∧ ρ' ≫ b = tb.point τb'' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.TiltRelated D Vp τb β τb'') ∧
    (∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
      ∀ (τb : (D.chart.S ⧸ Ideal.span {((p : ℕ) : D.chart.S)}) →+* O) (β : Fin D.baseChart.n → O),
      (∃ j : D.chart.S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp D.chart j ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp D.chart.C j (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb)) → (∀ i, Vp.v (β i) < 1) →
      ∃ ρ' : Spec (CommRingCat.of O) ⟶ R.X, (∀ x, IsClosed ({x} : Set (Spec (CommRingCat.of O))) → ρ'.base x ∈ Sg) ∧
        ρ' ≫ a = tb.point τb ∧ ∃ τb'' : (D.chart.S ⧸ Ideal.span {((p : ℕ) : D.chart.S)}) →+* O,
          ρ' ≫ b = tb.point τb'' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.TiltRelated D Vp τb β τb'')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.tiltCorrespondenceOnNaturalCharts_of (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ComparisonRingExists.{u} p) (hCR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.TiltReadingCorrespondence.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.TiltCorrespondenceOnNaturalCharts.{u} p := by
  intro sB Bs s X ρ D tb
  obtain ⟨T⟩ := hR sB Bs s X ρ D tb
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.correspondenceVariety T tb, Spec.map (CommRingCat.ofHom T.firstMap) ≫ tb.e.inv, Spec.map (CommRingCat.ofHom T.secondMap) ≫ tb.e.inv, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.correspondenceLocus T,
    (by haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.smooth_firstMap T; exact (inferInstance : Smooth (Spec.map (CommRingCat.ofHom T.firstMap) ≫ tb.e.inv))),
    (by haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.smooth_secondMap T; exact (inferInstance : Smooth (Spec.map (CommRingCat.ofHom T.secondMap) ≫ tb.e.inv))),
    Category.assoc _ _ _, (Category.assoc _ _ _).trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.firstMap_structure_eq_secondMap T tb), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.preimage_color_eq T tb, ?_, ?_⟩
  · intro O _ _ _ Vp hAC hSF ρ' hρ' τb hτ hTP
    haveI : IsLocalRing O := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltLocalRing.isLocalRing Vp
    set σB := Spec.preimage ρ' with hσBdef
    have hσ' : Spec.map σB = ρ' := Spec.map_preimage ρ'
    have ha1 : CommRingCat.ofHom T.firstMap ≫ σB = CommRingCat.ofHom τb := by
      apply Spec.map_injective
      rw [Spec.map_comp, hσ']
      exact (cancel_mono tb.e.inv).1 ((Category.assoc _ _ _).trans (hτ.trans rfl))
    have hτ1 : σB.hom.comp T.firstMap = τb := by
      have := congrArg (fun φ => φ.hom) ha1
      simpa using this
    have hmem : ∀ y ∈ Set.range T.coordinates ∪ Set.range (fun k => T.secondMap k - T.firstMap k),
        σB.hom y ∈ IsLocalRing.maximalIdeal O := by
      intro y hy
      have e := hρ' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.closedPoint O) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.isClosed_closedPoint O)
      rw [← hσ'] at e
      have e2 := (PrimeSpectrum.mem_zeroLocus _ _).1 e hy
      exact e2
    have hβ : ∀ i, Vp.v (σB.hom (T.coordinates i)) < 1 := fun i =>
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.mem_maximalIdeal_iff_valuation_lt_one Vp _).1 (hmem _ (Or.inl ⟨i, rfl⟩))
    have hk : ∀ k, Vp.v (σB.hom (T.secondMap k) - σB.hom (T.firstMap k)) < 1 := fun k => by
      have := hmem _ (Or.inr ⟨k, rfl⟩)
      rw [map_sub] at this
      exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.mem_maximalIdeal_iff_valuation_lt_one Vp _).1 this
    have hrd := T.isTiltReading_of_point O Vp hAC hSF σB.hom hβ hk (by rw [hτ1]; exact hTP)
    rw [hτ1] at hrd
    refine ⟨fun i => σB.hom (T.coordinates i), σB.hom.comp T.secondMap, hβ, ?_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.isTiltPoint_of_tiltRead hrd, ?_⟩
    · rw [← hσ']
      show Spec.map σB ≫ Spec.map (CommRingCat.ofHom T.secondMap) ≫ tb.e.inv =
        Spec.map (CommRingCat.ofHom (σB.hom.comp T.secondMap)) ≫ tb.e.inv
      rw [← Category.assoc, ← Spec.map_comp]
      rfl
    · intro j hj hcorr J hJ hJd j' himg
      exact hCR sB Bs s X ρ D O Vp hAC hSF τb _ _ hrd hβ hTP j hj hcorr J hJ hJd j' himg
  · intro O _ _ _ Vp hAC hSF τb β ⟨j, hj, hcorr⟩ hβ
    haveI : IsLocalRing O := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltLocalRing.isLocalRing Vp
    have hTP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint Vp D.chart.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) := hcorr.1
    obtain ⟨σ, hσa, hσb, hσk⟩ := T.exists_point O Vp hAC hSF τb β hTP hβ
    have hβ' : ∀ i, Vp.v (σ (T.coordinates i)) < 1 := fun i => by rw [hσb]; exact hβ i
    have hrd := T.isTiltReading_of_point O Vp hAC hSF σ hβ' hσk (by rw [hσa]; exact hTP)
    have hβf : (fun i => σ (T.coordinates i)) = β := funext hσb
    rw [hσa, hβf] at hrd
    refine ⟨Spec.map (CommRingCat.ofHom σ), ?_, ?_, σ.comp T.secondMap, ?_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.isTiltPoint_of_tiltRead hrd, ?_⟩
    · intro x hx
      rw [show x = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.closedPoint O from PrimeSpectrum.ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.asIdeal_eq_maximalIdeal_of_isClosed x hx)]
      refine (PrimeSpectrum.mem_zeroLocus _ _).2 ?_
      rintro y (⟨i, rfl⟩ | ⟨k, rfl⟩)
      · show σ (T.coordinates i) ∈ IsLocalRing.maximalIdeal O
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.mem_maximalIdeal_iff_valuation_lt_one Vp]
        exact hβ' i
      · show σ (T.secondMap k - T.firstMap k) ∈ IsLocalRing.maximalIdeal O
        rw [map_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.mem_maximalIdeal_iff_valuation_lt_one Vp]
        exact hσk k
    · show Spec.map (CommRingCat.ofHom σ) ≫ Spec.map (CommRingCat.ofHom T.firstMap) ≫ tb.e.inv =
        Spec.map (CommRingCat.ofHom τb) ≫ tb.e.inv
      rw [← Category.assoc, ← Spec.map_comp, ← hσa]
      rfl
    · show Spec.map (CommRingCat.ofHom σ) ≫ Spec.map (CommRingCat.ofHom T.secondMap) ≫ tb.e.inv =
        Spec.map (CommRingCat.ofHom (σ.comp T.secondMap)) ≫ tb.e.inv
      rw [← Category.assoc, ← Spec.map_comp]
      rfl
    · intro j₁ hj₁ hcorr₁ J hJ hJd j' himg
      exact hCR sB Bs s X ρ D O Vp hAC hSF τb β _ hrd hβ hTP j₁ hj₁ hcorr₁ J hJ hJd j' himg

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.CorrespondenceOnNaturalCharts

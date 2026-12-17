import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.DirectSumDecomposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.SaturatedGrading
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.WeightComponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.Projections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.SupportComplementCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.WeightSpaces
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.SpecialFiberInput
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroDescent.Basic
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.BasicChartGrading
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.BasicOpenFractions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.DegreeZeroConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.FiberWeightZero
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.GradingOnNormalizedBlowup
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.LocalPrincipality
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.NormalBasicCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.PreimageOfGeneratorLocus
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.WeightZeroFactorization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.WeightedRoots
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.DegreeZeroFractions
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.preimage_basicOpen_le_generatorLocusAbove {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowup κ E}
    (P : X.D.Nu.affineOpens) {h : Γ(X.D.Nu, P.1)} (hh : h ∈ (X.D.pushforwardWeightedIdeal δ).ideal P) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X ⁻¹ᵁ X.D.Nu.basicOpen h ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h := by
  intro y hy
  obtain ⟨_, ⟨W, hWa, rfl⟩, hyW, hWle⟩ :=
    X.FS.isBasis_affineOpens.exists_subset_of_mem_open hy (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X ⁻¹ᵁ X.D.Nu.basicOpen h).isOpen
  have hWP : W ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X ⁻¹ᵁ P.1 := hWle.trans ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X).preimage_mono (X.D.Nu.basicOpen_le h))
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.le_generatorLocus (m := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X) (I := X.D.pushforwardWeightedIdeal δ) (U := P.1) (f := h) ⟨W, hWa⟩ hWP ?_ hyW
  have hB0 : W ≤ X.FS.basicOpen ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X).app P.1 h) := by
    rw [← Scheme.preimage_basicOpen]; exact hWle
  have hu : IsUnit ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X).appLE P.1 W hWP h) := by
    show IsUnit (X.FS.presheaf.map (homOfLE hWP).op ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X).app P.1 h))
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrict_restrict (X.FS.basicOpen_le ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X).app P.1 h)) hB0]
    exact (X.FS.toRingedSpace.isUnit_res_basicOpen _).map _
  rw [Ideal.span_singleton_eq_top.mpr hu, Ideal.eq_top_iff_one,
    _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE (X.D.pushforwardWeightedIdeal δ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X) P ⟨W, hWa⟩ hWP]
  obtain ⟨v, hv⟩ := hu.exists_left_inv
  rw [← hv]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hh)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.exists_pow_mul_eq_of_degree_zero (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.CenterIdealHomogeneous.{u} p) {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p}
    {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowup κ E} (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.IsSpecialFiberInput Tr κ δ E X) {U : E.EE.affineOpens} {P : X.D.Nu.affineOpens}
    {hP : P.1 = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D ⁻¹ᵁ U.1} {h : Γ(X.D.Nu, P.1)} {d : ℤ} {f : Γ(E.EE, U.1)} (hQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.IsWeightedRoot X δ U P hP h d f)
    (hYU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D) ⁻¹ᵁ U.1) {r1 : Γ(X.FS, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h)}
    (hr1 : r1 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberWeight X δ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h) 0) : ∃ (n : ℕ) (a : Γ(E.EE, U.1)),
      r1 * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D).appLE U.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h) hYU f ^ n =
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D).appLE U.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h) hYU a := by
  obtain ⟨P1, hPa⟩ := P
  dsimp only at hP
  subst hP
  obtain ⟨-, -, -, -, -, -, -, hgN, -, -, -, -, -⟩ := hX.2.2.1.1
  let P : X.D.Nu.affineOpens := ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D ⁻¹ᵁ U.1, hPa⟩
  have hPs : P ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.saturateGrading X.D.gN).St := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.mem_saturation_charts hX rfl
  let D : X.D.Nu.affineOpens := X.D.Nu.affineBasicOpen h
  have hDs : D ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.saturateGrading X.D.gN).St := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.saturateGrading_ok hgN).2.2.2.2 P hPs d h hQ.2.1
  have hDO : D.1 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement (X.D.pushforwardWeightedIdeal δ) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.basicOpen_le_supportComplement hQ.1
  have hDY : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X ⁻¹ᵁ D.1 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.preimage_basicOpen_le_generatorLocusAbove P hQ.1
  obtain ⟨s0, hs0, hs0e⟩ := hr1 D hDs hDO hDY
  have hDP : D.1 ≤ P.1 := X.D.Nu.basicOpen_le h
  obtain ⟨b0, n, hb0⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.exists_pow_mul_eq_map_of_basicOpen P h hDP rfl s0
  obtain ⟨k, hk⟩ : ∃ k, κ.r0 = k + 1 := ⟨κ.r0 - 1, by have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.rootIndex_ne_zero hX; omega⟩
  let ρ := (X.D.Nu.presheaf.map (homOfLE hDP).op).hom
  let wd : Γ(X.D.Nu, P.1) := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.weightUnit X P.1 ^ d : Γ(X.D.Nu, P.1)ˣ) : Γ(X.D.Nu, P.1))
  let b : Γ(X.D.Nu, P.1) := b0 * h ^ (n * k) * wd ^ n
  have hb : s0 * ρ (h ^ κ.r0 * wd) ^ n = ρ b := by
    have e1 : ρ b = ρ b0 * ρ h ^ (n * k) * ρ wd ^ n := by simp only [b, map_mul, map_pow]
    rw [e1, ← hb0, hk]
    simp only [ρ, map_mul, map_pow]
    ring
  have hiP := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightSubgroup_isInternal hgN P.2.isCompact hPs
  have hiD := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightSubgroup_isInternal hgN D.2.isCompact hDs
  letI gP : GradedRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightSubgroup X.D.gN P.1) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.gradedRingOfInternal _ hiP (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightSubgroup_gradedMonoid hgN _)
  letI gD : GradedRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightSubgroup X.D.gN D.1) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.gradedRingOfInternal _ hiD (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightSubgroup_gradedMonoid hgN _)
  have hρgr : ∀ j, ∀ x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightSubgroup X.D.gN P.1 j, ρ x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightSubgroup X.D.gN D.1 j := by
    intro j x hx W hW hWD
    have := hx W hW (hWD.trans hDP)
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom hWD (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom hDP x) ∈ _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom_restrictHom]
    exact this
  have hfN : h ^ κ.r0 * wd ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightSubgroup X.D.gN P.1 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.map_pow_mul_weightUnit_mem_weight_zero hX P.1 hQ.2.1
  have hb0w : ρ b ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightSubgroup X.D.gN D.1 0 := by
    rw [← hb]
    have hs0' : s0 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightSubgroup X.D.gN D.1 0 := hs0
    have := SetLike.mul_mem_graded hs0' (SetLike.pow_mem_graded n (hρgr 0 _ hfN))
    simpa using this
  have hbp := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.map_proj_zero_of_map_mem_zero _ _ ρ hρgr hb0w
  obtain ⟨a, ha⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroDescent.weightZeroDescent p Tr κ δ E X hX U (GradedRing.proj (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightSubgroup X.D.gN P.1) 0 b)
    (fun W hW hWle => by
      have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightSubgroup X.D.gN P.1) b 0
      exact this W hW hWle)
  obtain ⟨hYa, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove_mem_charts hJ hX hQ
  have hF : ∀ y : Γ(E.EE, U.1), X.FS.presheaf.map (homOfLE hDY).op
      ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D).appLE U.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h) hYU y) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X).app D.1 (ρ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D).app U.1 y)) := by
    intro y
    have e1 : ρ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D).app U.1 y) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D).appLE U.1 D.1 hDP y := rfl
    rw [e1, show (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X).app D.1 = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X).appLE D.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X ⁻¹ᵁ D.1) le_rfl from Scheme.Hom.app_eq_appLE (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.appLE_appLE_eq_appLE_comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D) hDP le_rfl (hDY.trans hYU) y]
    have e2 := congrArg (fun φ => (ConcreteCategory.hom φ) y)
      (Scheme.Hom.appLE_map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D) hYU (homOfLE hDY).op)
    exact e2
  have hfN' : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D).app U.1 f = h ^ κ.r0 * wd := by rw [Scheme.Hom.app_eq_appLE]; exact hQ.2.2
  have key : X.FS.presheaf.map (homOfLE hDY).op (r1 * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D).appLE U.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h) hYU f ^ n) =
      X.FS.presheaf.map (homOfLE hDY).op ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D).appLE U.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h) hYU a) := by
    rw [map_mul, map_pow, hF, hF, ← hs0e, hfN', ha, hbp, ← hb]
    simp only [map_mul, map_pow]
  have hO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X ⁻¹ᵁ D.1 = X.FS.basicOpen ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X).appLE P.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocus_le_preimage _ _ _ _) h) := by
    rw [Scheme.Hom.appLE, CommRingCat.comp_apply, Scheme.basicOpen_res, ← Scheme.preimage_basicOpen]
    exact (inf_eq_right.mpr hDY).symm
  exact ⟨n, a, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.map_injective_of_basicOpen ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h, hYa⟩ _ hDY hO (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.appLE_generator_mem_nonZeroDivisors hX P h) key⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.degreeZeroIsFraction_of_centerIdealHomogeneous (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.CenterIdealHomogeneous.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.DegreeZeroIsFraction.{u} p := by
  intro Tr κ δ E X hX qb hqb U P hP h d f hQ hA he s r hr
  obtain ⟨hYa, hYm⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove_mem_charts hJ hX hQ
  obtain ⟨hA', hmem⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.preimage_basicOpen_mem_charts hJ hX hqb hQ he s
  have hG := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.pullbackGradingCompatible_of_centerIdealHomogeneous hJ Tr κ δ E X hX
  obtain ⟨hiY, hgY⟩ := hG.1.2.2.1 _ hYm
  obtain ⟨hiV, hgV⟩ := hG.1.2.2.1 _ hmem
  letI gY : GradedRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberWeight X δ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.gradedRingOfInternal _ hiY hgY
  letI gV : GradedRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberWeight X δ (qb ⁻¹ᵁ X.D.Fb.basicOpen s)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.gradedRingOfInternal _ hiV hgV
  have hm := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.quotientMap_comp_eq hqb
  have hle : X.D.Fb.basicOpen s ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusBelow X δ U f := X.D.Fb.basicOpen_le s
  have hVY : qb ⁻¹ᵁ X.D.Fb.basicOpen s ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h := by
    rw [← he]; exact qb.preimage_mono hle
  let c : Γ(X.FS, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h) := qb.appLE (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusBelow X δ U f) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h) he.ge s
  have hEq : X.FS.basicOpen c = qb ⁻¹ᵁ X.D.Fb.basicOpen s := by
    show X.FS.basicOpen (qb.appLE (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusBelow X δ U f) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h) he.ge s) = _
    rw [Scheme.Hom.appLE, CommRingCat.comp_apply, Scheme.basicOpen_res, ← Scheme.preimage_basicOpen]
    exact inf_eq_right.mpr hVY
  let res := (X.FS.presheaf.map (homOfLE hVY).op).hom
  have hresgr : ∀ j, ∀ x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberWeight X δ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h) j, res x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberWeight X δ (qb ⁻¹ᵁ X.D.Fb.basicOpen s) j :=
    fun j x hx => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrict_mem_weightSpace hVY hx
  have hc0 : c ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberWeight X δ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h) 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.appLE_mem_weight_zero_of_factorization hJ hX hqb hQ he s
  obtain ⟨y, m, hy⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.exists_pow_mul_eq_map_of_basicOpen ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h, hYa⟩ c hVY hEq.symm r
  have hy0 : res y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberWeight X δ (qb ⁻¹ᵁ X.D.Fb.basicOpen s) 0 := by
    show X.FS.presheaf.map (homOfLE hVY).op y ∈ _
    rw [← hy]
    have := SetLike.mul_mem_graded hr (SetLike.pow_mem_graded m (hresgr 0 c hc0))
    simpa using this
  have hp := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.map_proj_zero_of_map_mem_zero _ _ res hresgr hy0
  have hYU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D) ⁻¹ᵁ U.1 := fun z hz => by
    have h1 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X).base z ∈ P.1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocus_le_preimage _ _ _ _ hz
    rw [hP] at h1
    exact h1
  obtain ⟨n, a, hna⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.exists_pow_mul_eq_of_degree_zero hJ hX hQ hYU (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_mem _ y 0)
  have hVU : X.D.Fb.basicOpen s ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.baseToAmbient X ⁻¹ᵁ U.1 := hle.trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocus_le_preimage _ _ _ _)
  have hpull : ∀ g : Γ(E.EE, U.1), qb.app (X.D.Fb.basicOpen s) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.baseToAmbient X).appLE U.1 (X.D.Fb.basicOpen s) hVU g) =
      res ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D).appLE U.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h) hYU g) := by
    intro g
    rw [Scheme.Hom.app_eq_appLE qb, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.appLE_appLE_eq_appLE_comp qb (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.baseToAmbient X) hVU le_rfl (fun z hz => hVU hz) g]
    refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.appLE_congr hm _ _ _ (hVY.trans hYU) g).trans ?_
    have e2 := congrArg (fun φ => (ConcreteCategory.hom φ) g)
      (Scheme.Hom.appLE_map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D) hYU (homOfLE hVY).op)
    exact e2.symm
  have hsq : qb.app (X.D.Fb.basicOpen s) (X.D.Fb.presheaf.map (homOfLE hle).op s) = res c := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.app_restrict]
    show _ = X.FS.presheaf.map (homOfLE hVY).op
      (X.FS.presheaf.map (homOfLE he.ge).op (qb.app (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusBelow X δ U f) s))
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrict_restrict]
  refine ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.baseToAmbient X).appLE U.1 (X.D.Fb.basicOpen s) hVU a,
    X.D.Fb.presheaf.map (homOfLE hle).op s ^ m * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.baseToAmbient X).appLE U.1 (X.D.Fb.basicOpen s) hVU f ^ n, ?_, ?_⟩
  · rw [map_mul, map_pow, map_pow, hsq, hpull]
    have hfnz : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D).appLE U.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h) hYU f ∈ nonZeroDivisors Γ(X.FS, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h) := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.appLE_eq_pow_mul_weightUnit hQ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocus_le_preimage _ _ _ _) hYU]
      exact mul_mem_nonZeroDivisors.mpr ⟨pow_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.appLE_generator_mem_nonZeroDivisors hX P h) _, ((Units.isUnit _).map _).mem_nonZeroDivisors⟩
    have hcu : IsUnit (res c) := by
      rw [← hsq]; exact (X.D.Fb.toRingedSpace.isUnit_res_basicOpen s).map _
    exact mul_mem_nonZeroDivisors.mpr ⟨pow_mem hcu.mem_nonZeroDivisors _,
      pow_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.map_mem_nonZeroDivisors_of_basicOpen ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h, hYa⟩ c hVY hEq.symm hfnz) _⟩
  · rw [map_mul, map_pow, map_pow, hsq, hpull, hpull, ← mul_assoc]
    show r * res c ^ m * _ = _
    rw [hy, ← hp, ← map_pow, ← map_mul, hna]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.DegreeZeroFractions

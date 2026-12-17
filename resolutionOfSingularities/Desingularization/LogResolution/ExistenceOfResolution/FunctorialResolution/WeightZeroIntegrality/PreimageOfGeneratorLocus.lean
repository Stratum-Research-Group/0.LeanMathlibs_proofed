import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.QuotientMapOfHomogeneous
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.EffectiveCartierPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.GradedIntegrality
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.SpecialFiberInput
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroDescent.Basic
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.LocalPrincipality
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.WeightedRoots
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.PreimageOfGeneratorLocus
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.rootIndex_ne_zero {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowup κ E}
    (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.IsSpecialFiberInput Tr κ δ E X) : κ.r0 ≠ 0 := by
  obtain ⟨-, -, hr0, -⟩ := hX.2.2.1.1
  have := X.D.Er.r0_pos
  omega

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.mem_preimage_iff {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowup κ E} {qb : X.FS ⟶ X.D.Fb}
    (hqb : qb ≫ X.D.πb ≫ E.I.subschemeι = X.σ ≫ X.D.φ ≫ X.D.ν ≫ X.D.Er.I.subschemeι ≫ X.D.q)
    {U : E.EE.affineOpens} {P : X.D.Nu.affineOpens} (hP : P.1 = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D ⁻¹ᵁ U.1) {x : X.FS} :
    x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X ⁻¹ᵁ P.1 ↔ qb.base x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.baseToAmbient X ⁻¹ᵁ U.1 := by
  show (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X).base x ∈ P.1 ↔ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.baseToAmbient X).base (qb.base x) ∈ U.1
  rw [hP]
  show (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D).base ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X).base x) ∈ U.1 ↔ _
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.quotientMap_comp_eq hqb]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.preimage_le_generatorLocusAbove (hJI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.PowCenterIntegralOverClosure.{u} p) {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p}
    {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowup κ E} (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.IsSpecialFiberInput Tr κ δ E X) {qb : X.FS ⟶ X.D.Fb}
    (hqb : qb ≫ X.D.πb ≫ E.I.subschemeι = X.σ ≫ X.D.φ ≫ X.D.ν ≫ X.D.Er.I.subschemeι ≫ X.D.q)
    {U : E.EE.affineOpens} {P : X.D.Nu.affineOpens} {hP : P.1 = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D ⁻¹ᵁ U.1} {h : Γ(X.D.Nu, P.1)} {d : ℤ}
    {f : Γ(E.EE, U.1)} (hQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.IsWeightedRoot X δ U P hP h d f) : qb ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusBelow X δ U f ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h := by
  have hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((X.D.pushforwardWeightedIdeal δ).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X)) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.isEffectiveCartier_comap_of_isNormalizedBlowup hX.2.2.2.2
  have hm := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.quotientMap_comp_eq hqb
  have hLq : (X.D.weightZeroIdeal δ).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D) = ((X.D.weightZeroIdeal δ).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.baseToAmbient X)).comap qb := by
    rw [← hm, Scheme.IdealSheafData.comap_comp]
  intro x hx
  obtain ⟨W1, hW1, hxW1, he1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.mem_generatorLocus_iff.mp hx
  obtain ⟨O, hxO, hO⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.exists_open_closureIdeal_comap_eq_span_pow hJI hX x
  obtain ⟨W2, hW2O, hxW2, k, hknz, hk⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.exists_affineOpen_principal_of_isEffectiveCartier hK (O := O ⊓ qb ⁻¹ᵁ W1.1) ⟨hxO, hxW1⟩
  have hW2q : W2.1 ≤ qb ⁻¹ᵁ W1.1 := hW2O.trans inf_le_right
  have hW2P : W2.1 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X ⁻¹ᵁ P.1 := fun y hy => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.mem_preimage_iff hqb hP).mpr (hW1 (hW2q hy))
  have hW2U : W2.1 ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D) ⁻¹ᵁ U.1 := fun y hy => by
    have h1 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X).base y ∈ P.1 := hW2P hy
    rw [hP] at h1
    exact h1
  have hL2 := hO W2 (hW2O.trans inf_le_left) k hk hknz
  have hL2' : ((X.D.weightZeroIdeal δ).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D)).ideal W2 =
      Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D).appLE U.1 W2.1 hW2U f} := by
    rw [hLq, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ qb W1 W2 hW2q, he1, Ideal.map_span, Set.image_singleton]
    congr 2
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.appLE_appLE_eq_appLE_comp qb (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.baseToAmbient X) hW1 hW2q (fun y hy => hW1 (hW2q hy))]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.appLE_congr hm _ _ _ _ f
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.appLE_eq_pow_mul_weightUnit hQ hW2P hW2U] at hL2'
  have hH : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X).appLE P.1 W2.1 hW2P h ∈ Ideal.span {k} := by
    rw [← hk, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE (X.D.pushforwardWeightedIdeal δ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X) P W2 hW2P]
    exact Ideal.mem_map_of_mem _ hQ.1
  have hspan := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.span_eq_of_span_pow_eq (pow_mem hknz _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.rootIndex_ne_zero hX) hH ((Units.isUnit _).map _) (hL2'.symm.trans hL2)
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.mem_generatorLocus_iff.mpr ⟨W2, hW2P, hxW2, by rw [hk, hspan]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove_le_preimage (hJI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.PowCenterIntegralOverClosure.{u} p) {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p}
    {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowup κ E} (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.IsSpecialFiberInput Tr κ δ E X) {qb : X.FS ⟶ X.D.Fb}
    (hqb : qb ≫ X.D.πb ≫ E.I.subschemeι = X.σ ≫ X.D.φ ≫ X.D.ν ≫ X.D.Er.I.subschemeι ≫ X.D.q)
    {U : E.EE.affineOpens} {P : X.D.Nu.affineOpens} {hP : P.1 = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D ⁻¹ᵁ U.1} {h : Γ(X.D.Nu, P.1)} {d : ℤ}
    {f : Γ(E.EE, U.1)} (hQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.IsWeightedRoot X δ U P hP h d f) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h ≤ qb ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusBelow X δ U f := by
  have hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((X.D.pushforwardWeightedIdeal δ).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X)) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.isEffectiveCartier_comap_of_isNormalizedBlowup hX.2.2.2.2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hπb⟩ := hX.2.2.1.1
  have hLb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((X.D.weightZeroIdeal δ).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.baseToAmbient X)) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.baseToAmbient, Scheme.IdealSheafData.comap_comp]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.isEffectiveCartier_comap_of_isNormalizedBlowup hπb
  have hm := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.quotientMap_comp_eq hqb
  have hLq : (X.D.weightZeroIdeal δ).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D) = ((X.D.weightZeroIdeal δ).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.baseToAmbient X)).comap qb := by
    rw [← hm, Scheme.IdealSheafData.comap_comp]
  have hfJ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.mem_closureIdeal_of_isWeightedRoot hX hQ
  intro x hx
  obtain ⟨W', hW', hxW', he'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.mem_generatorLocus_iff.mp hx
  have hqx : qb.base x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.baseToAmbient X ⁻¹ᵁ U.1 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.mem_preimage_iff hqb hP).mp (hW' hxW')
  obtain ⟨W1, hW1U, hqxW1, j, -, hj⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.exists_affineOpen_principal_of_isEffectiveCartier hLb hqx
  obtain ⟨O, hxO, hO⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.exists_open_closureIdeal_comap_eq_span_pow hJI hX x
  obtain ⟨W2, hW2O, hxW2, k, hknz, hk⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.exists_affineOpen_principal_of_isEffectiveCartier hK (O := W'.1 ⊓ O ⊓ qb ⁻¹ᵁ W1.1) ⟨⟨hxW', hxO⟩, hqxW1⟩
  have hW2W' : W2 ≤ W' := fun y hy => (hW2O hy).1.1
  have hW2q : W2.1 ≤ qb ⁻¹ᵁ W1.1 := fun y hy => (hW2O hy).2
  have hW2P : W2.1 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X ⁻¹ᵁ P.1 := (show W2.1 ≤ W'.1 from hW2W').trans hW'
  have hW2U : W2.1 ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D) ⁻¹ᵁ U.1 := fun y hy => by
    have h1 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X).base y ∈ P.1 := hW2P hy
    rw [hP] at h1
    exact h1
  have hK2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.ideal_comap_eq_span_appLE_of_le hW' hW2W' he'
  have hHnz := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.mem_nonZeroDivisors_of_span_eq hknz (hK2.symm.trans hk)
  have hL2 := hO W2 (fun y hy => (hW2O hy).1.2) _ hK2 hHnz
  have hL2' : ((X.D.weightZeroIdeal δ).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D)).ideal W2 = Ideal.span {qb.appLE W1.1 W2.1 hW2q j} := by
    rw [hLq, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ qb W1 W2 hW2q, hj, Ideal.map_span,
      Set.image_singleton]
  have hfb : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.baseToAmbient X).appLE U.1 W1.1 hW1U f ∈ Ideal.span {j} := by
    rw [← hj, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.baseToAmbient X) U W1 hW1U]
    exact Ideal.mem_map_of_mem _ hfJ
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hfb
  have hpf : qb.appLE W1.1 W2.1 hW2q ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.baseToAmbient X).appLE U.1 W1.1 hW1U f) =
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X).appLE P.1 W2.1 hW2P h ^ κ.r0 *
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X).appLE P.1 W2.1 hW2P ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.weightUnit X P.1 ^ d : Γ(X.D.Nu, P.1)ˣ) : Γ(X.D.Nu, P.1)) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.appLE_appLE_eq_appLE_comp qb (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.baseToAmbient X) hW1U hW2q (fun y hy => hW1U (hW2q hy))]
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.appLE_congr hm _ _ _ hW2U f).trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.appLE_eq_pow_mul_weightUnit hQ hW2P hW2U)
  have hjq : qb.appLE W1.1 W2.1 hW2q j ∈ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X).appLE P.1 W2.1 hW2P h ^ κ.r0} := by
    rw [← hL2, hL2']
    exact Ideal.mem_span_singleton_self _
  have hunit : IsUnit (qb.appLE W1.1 W2.1 hW2q t) := by
    have hω : IsUnit ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X).appLE P.1 W2.1 hW2P ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.weightUnit X P.1 ^ d : Γ(X.D.Nu, P.1)ˣ) : Γ(X.D.Nu, P.1))) :=
      (Units.isUnit _).map _
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.isUnit_of_mul_eq_of_mem_span (pow_mem hHnz _) hω hjq ?_
    rw [← hpf, ← ht, map_mul, mul_comm]
  have hxt : qb.base x ∈ X.D.Fb.basicOpen t := by
    have h1 : x ∈ X.FS.basicOpen (qb.appLE W1.1 W2.1 hW2q t) := by
      rw [X.FS.basicOpen_of_isUnit hunit]
      exact hxW2
    rw [Scheme.Hom.appLE, CommRingCat.comp_apply, Scheme.basicOpen_res, ← Scheme.preimage_basicOpen] at h1
    exact h1.2
  have hW3 : X.D.Fb.affineBasicOpen t ≤ W1 := X.D.Fb.affineBasicOpen_le t
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.mem_generatorLocus_iff.mpr ⟨X.D.Fb.affineBasicOpen t, (X.D.Fb.basicOpen_le t).trans hW1U, hxt, ?_⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.ideal_eq_span_map_of_le _ hW3 hj]
  have hr : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.baseToAmbient X).appLE U.1 (X.D.Fb.basicOpen t) ((X.D.Fb.basicOpen_le t).trans hW1U) f =
      X.D.Fb.presheaf.map (homOfLE (show (X.D.Fb.affineBasicOpen t).1 ≤ W1.1 from hW3)).op t *
        X.D.Fb.presheaf.map (homOfLE (show (X.D.Fb.affineBasicOpen t).1 ≤ W1.1 from hW3)).op j := by
    rw [← map_mul, ht]
    have e1 := congrArg (fun φ => (ConcreteCategory.hom φ) f)
      (Scheme.Hom.appLE_map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.baseToAmbient X) hW1U (homOfLE (show X.D.Fb.basicOpen t ≤ W1.1 from hW3)).op)
    exact e1.symm
  have key := (Ideal.span_singleton_mul_left_unit (X.D.Fb.toRingedSpace.isUnit_res_basicOpen t)
    (X.D.Fb.presheaf.map (homOfLE (show (X.D.Fb.affineBasicOpen t).1 ≤ W1.1 from hW3)).op j)).symm
  refine key.trans ?_
  congr 2
  exact hr.symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.preimageGeneratorLocusEq_of_centerIdealHomogeneous (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.CenterIdealHomogeneous.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.PreimageGeneratorLocusEq.{u} p := by
  intro Tr κ δ E X hX qb hqb U P hP h d f hQ
  have hJI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.PowCenterIntegralOverClosure.{u} p := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.powCenterIntegralOverClosure_of_gradedCharts (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.normalizationCharts_of_homogeneous_of_weightZero hJ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroDescent.weightZeroDescent p))
  exact le_antisymm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.preimage_le_generatorLocusAbove hJI hX hqb hQ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove_le_preimage hJI hX hqb hQ)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.PreimageOfGeneratorLocus

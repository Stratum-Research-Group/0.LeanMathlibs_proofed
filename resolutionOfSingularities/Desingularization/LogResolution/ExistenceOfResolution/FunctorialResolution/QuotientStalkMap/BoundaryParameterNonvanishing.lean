import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryParameter.PulledBackParameter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.DensePreimages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.GeneralizingMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.RootPowerMapFlatness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.SpecialFiberInput
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.BoundaryParameterNonvanishing
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.boundaryParameter_eq_app_top_comp {p : ℕ} [Fact p.Prime] {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowup κ E)
    (hI : X.D.Er.I = E.I.comap X.D.q) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.specialFiberBoundary X = (X.σ ≫ X.D.φ ≫ X.D.ν ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.subschemeMap E X.D.Er X.D.q hI).appTop (E.I.subschemeι.appTop E.T) := by
  have e : (X.σ ≫ X.D.φ ≫ X.D.ν ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.subschemeMap E X.D.Er X.D.q hI) ≫ E.I.subschemeι =
      X.σ ≫ X.D.φ ≫ X.D.ν ≫ X.D.Er.I.subschemeι ≫ X.D.q := by
    simp only [Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.subschemeMap_comp_subschemeι]
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.specialFiberBoundary, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryParameter.pulledBackParameter, ← e, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.dense_basicOpen_boundaryParameter {p : ℕ} [Fact p.Prime] {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p}
    {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowup κ E} (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.IsSpecialFiberInput Tr κ δ E X) :
    Dense (X.FS.basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.specialFiberBoundary X) : Set X.FS) := by
  obtain ⟨-, -, ⟨hD, -⟩, -, hDOK⟩ := hX
  have hup' := hD.1
  have hI : X.D.Er.I = E.I.comap X.D.q := hup'.1.2.2.2.1
  have hq : Flat X.D.q := MorphismProperty.of_isPullback (P := @Flat) hup'.1.1.flip
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.flat_surjective_rootPowerMap p X.D.Er.r0 X.D.Er.r0_pos).1
  have hν : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup X.D.ν ⊤ := hD.2.2.2.2.2.1
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.dense_preimage_subschemeMap_basicOpen E X.D.Er X.D.q hI hq
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.dense_preimage_of_isNormalizedBlowup hν _ h1
  have h3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.dense_preimage_of_isNormalizedBlowup hDOK _ h2
  refine h3.mono ?_
  intro y hy
  show y ∈ X.FS.basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.specialFiberBoundary X)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.boundaryParameter_eq_app_top_comp X hI]
  have hy2 := hy
  simp at hy2
  exact hy2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.boundary_parameter_germ_ne_zero (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.BoundaryParameterGermNeZero.{u} p := by
  intro Tr κ δ E X hX x h0
  have hd := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.dense_basicOpen_boundaryParameter hX
  have h0' : X.FS.presheaf.germ ⊤ x trivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.specialFiberBoundary X) = X.FS.presheaf.germ ⊤ x trivial 0 := by
    rw [h0, map_zero]
  obtain ⟨W, hxW, i₁, i₂, hW⟩ := X.FS.presheaf.germ_eq (U := ⊤) (V := ⊤) x trivial trivial _ _ h0'
  obtain ⟨y, hyW, hyB⟩ := hd.inter_open_nonempty (W : Set X.FS) W.isOpen ⟨x, hxW⟩
  have hu : IsUnit (X.FS.presheaf.germ ⊤ y trivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.specialFiberBoundary X)) := (Scheme.mem_basicOpen_top _ _ _).mp hyB
  rw [← X.FS.presheaf.germ_res_apply i₁ y hyW, hW, map_zero, map_zero] at hu
  exact not_isUnit_zero hu

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.BoundaryParameterNonvanishing

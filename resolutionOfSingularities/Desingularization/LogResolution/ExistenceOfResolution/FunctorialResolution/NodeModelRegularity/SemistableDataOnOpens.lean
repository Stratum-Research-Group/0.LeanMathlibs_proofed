import Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.AffineQuasiProjective
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.FlatnessOnCovers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.ModelRings
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.NodeSchemeStalks
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.NormalSubschemes
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.SemistableDataOnOpens
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section
section

variable (p : ℕ) [Fact p.Prime] (R : ℕ) {EE : Scheme.{u}} (e : EE ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R) [IsOpenImmersion e]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.isQuasiProjOver_of_isOpenImmersion : _root_.Desingularization.LogResolution.ExistenceOfResolution.IsQuasiProjectiveOver (e ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelStructure.{u} p R) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelStructure_locallyOfFiniteType.{u} p R
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.isQuasiProjectiveOver_comp_of_isImmersion e _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.AffineQuasiProjective.isQuasiProjectiveOver_of_isAffine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelStructure.{u} p R))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.semistableDatumOfOpen (I : EE.IdealSheafData) (c : ℕ) (c_pos : 1 ≤ c) (red : IsReduced I.subscheme)
    (normal : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme I.subscheme)
    (torsionFree : ∀ (U : EE.affineOpens) (g : Γ(EE, U.1)),
      EE.presheaf.map (homOfLE le_top).op (e.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0)) * g ∈ I.ideal U → g ∈ I.ideal U)
    (pure : ∀ x ∈ (I.support : Set EE), (∀ y ∈ (I.support : Set EE), y ⤳ x → y = x) →
      ringKrullDim (EE.presheaf.stalk x) = c)
    (regOff : ∀ z : I.subscheme, I.subschemeι z ∉ EE.zeroLocus (U := ⊤) {e.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0)} →
      IsRegularLocalRing (I.subscheme.presheaf.stalk z)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p where
  EE := EE
  s := e ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelStructure.{u} p R
  sep := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.isSeparated_comp_structureMorphism p R e
  lft := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.locallyOfFiniteType_comp_structureMorphism p R e
  qc := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.quasiCompact_comp_structureMorphism p R e
  flat := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.flat_comp_structureMorphism p R e
  reg := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.isRegularLocalRing_stalk_of_openImmersion p R e
  T := e.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0)
  p_mem := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.prime_mem_span_coord_zero p R e
  T_param := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.coord_zero_not_mem_maximalIdeal_sq_of_openImmersion p R e
  I := I
  c := c
  c_pos := c_pos
  red := red
  normal := normal
  torsionFree := torsionFree
  pure := pure
  regOff := regOff

section

variable (I : EE.IdealSheafData) (c : ℕ) (c_pos : 1 ≤ c) (red : IsReduced I.subscheme)
  (normal : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme I.subscheme)
  (torsionFree : ∀ (U : EE.affineOpens) (g : Γ(EE, U.1)),
    EE.presheaf.map (homOfLE le_top).op (e.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0)) * g ∈ I.ideal U → g ∈ I.ideal U)
  (pure : ∀ x ∈ (I.support : Set EE), (∀ y ∈ (I.support : Set EE), y ⤳ x → y = x) →
    ringKrullDim (EE.presheaf.stalk x) = c)
  (regOff : ∀ z : I.subscheme, I.subschemeι z ∉ EE.zeroLocus (U := ⊤) {e.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0)} →
    IsRegularLocalRing (I.subscheme.presheaf.stalk z))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.semistableDatumOfOpen_scheme : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.semistableDatumOfOpen p R e I c c_pos red normal torsionFree pure regOff).EE = EE := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.semistableDatumOfOpen_equation : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.semistableDatumOfOpen p R e I c c_pos red normal torsionFree pure regOff).T =
    e.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.semistableDatumOfOpen_ideal : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.semistableDatumOfOpen p R e I c c_pos red normal torsionFree pure regOff).I = I := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.semistableDatumOfOpen_codim : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.semistableDatumOfOpen p R e I c c_pos red normal torsionFree pure regOff).c = c := rfl

end

end
end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.SemistableDataOnOpens

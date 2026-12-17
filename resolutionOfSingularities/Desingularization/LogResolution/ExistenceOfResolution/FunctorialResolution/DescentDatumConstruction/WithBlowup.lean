import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDatumConstruction.RegularDenseNormalizedBlowup
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.ExistenceConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.NormalizedBlowupOfFiber
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.DenseOpensCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.DescentLiftExists
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.FlatOverBase
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetConstructions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.NonvanishingIntegers
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDatumConstruction.WithBlowup
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDatumConstruction.natCast_ne_zero_stalk_of_dense {Y : Scheme.{u}} (n : ℕ) (D : Y.Opens) (hD : Dense (D : Set Y))
    (hDn : ∀ y ∈ D, ((n : ℕ) : Y.presheaf.stalk y) ≠ 0) (w : Y) : ((n : ℕ) : Y.presheaf.stalk w) ≠ 0 := by
  intro h0
  have h1 : Y.presheaf.germ ⊤ w trivial (n : Γ(Y, ⊤)) = Y.presheaf.germ ⊤ w trivial 0 := by
    rw [map_natCast, map_zero]; exact h0
  obtain ⟨O, hwO, iU, iV, hO⟩ := TopCat.Presheaf.germ_eq Y.presheaf w (show w ∈ (⊤ : Y.Opens) from trivial)
    (show w ∈ (⊤ : Y.Opens) from trivial) _ _ h1
  obtain ⟨w0, hw0O, hw0D⟩ := hD.inter_open_nonempty O O.isOpen ⟨w, hwO⟩
  apply hDn w0 hw0D
  have := congrArg (Y.presheaf.germ O w0 hw0O) hO
  simp only [map_natCast, map_zero] at this
  exact this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDatumConstruction.natCast_ne_zero_stalk_of_dominant (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (strF : Er.I.subscheme ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) [Flat strF]
    {Y : Scheme.{u}} (h : Y ⟶ Er.I.subscheme)
    (hd : ∀ W : Er.I.subscheme.Opens, Dense (W : Set Er.I.subscheme) → Dense ((h ⁻¹ᵁ W : Y.Opens) : Set Y)) (w : Y) :
    ((p : ℕ) : Y.presheaf.stalk w) ≠ 0 := by
  have : IsReduced Er.I.subscheme := Er.red
  let P : Γ(Er.I.subscheme, ⊤) := ((p : ℕ) : Γ(Er.I.subscheme, ⊤))
  have hP : Dense (Er.I.subscheme.basicOpen P : Set Er.I.subscheme) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.dense_basicOpen_of_germ_ne_zero P (fun y => by
      simp only [P, map_natCast]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.natCast_stalk_ne_zero_of_flat p strF y)
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDatumConstruction.natCast_ne_zero_stalk_of_dense p _ (hd _ hP) (fun y hy => ?_) w
  have hu : IsUnit (Er.I.subscheme.presheaf.germ ⊤ (h.base y) trivial P) :=
    (Er.I.subscheme.mem_basicOpen P (h.base y) trivial).1 hy
  simp only [P, map_natCast] at hu
  have hu' := hu.map (h.stalkMap y).hom
  rw [map_natCast] at hu'
  exact hu'.ne_zero

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDatumConstruction.exists_normalized_blowup_of_dominant (hReg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerStrictTransformRegularProperViaJets.{u} p) (hDom : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.DescentPreservesDenseOpens.{u} p) (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (hTr : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr)
    (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (q : Er.EE ⟶ E.EE)
    (t : Er.EE ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))) (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er) (hFl : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E)
    (hUp : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOfSameCodim E Er q t) (hκ : κ.IsAdmissible) (hr0 : Er.r0 = κ.r0) (hExp : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetupHasJetExponent Er κ.h) (hRun : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsTwoTowerConstructionViaJets Tr κ Er U)
    (h : U.Ifff.subscheme ⟶ Er.I.subscheme) (hh : h ≫ Er.I.subschemeι = U.Ifff.subschemeι ≫ U.secondTowerToBase)
    (K : U.Ifff.subscheme.IdealSheafData) : ∃ (FS : Scheme.{u}) (σ : FS ⟶ U.Ifff.subscheme), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup σ K := by
  obtain ⟨hprop, hreg, -⟩ := hReg Tr hTr κ Er U hκ hr0 hExp hRun
  obtain ⟨strF, hstrF, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.exists_flat_finiteType_structure_map E Er q t hUp.1 hFl
  have := Er.lft; have := Er.qc
  let str := (U.Ifff.subschemeι ≫ U.secondTowerToBase) ≫ Er.s
  have : IsNoetherian U.Ifff.subscheme := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.isNoetherian_of_finiteType_over_localization str
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.isNormal_of_regular_stalks hreg
  have : ∀ x : U.Ifff.subscheme, _root_.IsReduced (U.Ifff.subscheme.presheaf.stalk x) :=
    fun x => by have := (hN x).1; infer_instance
  have : IsReduced U.Ifff.subscheme := isReduced_of_isReduced_stalk _
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDatumConstruction.exists_normalized_blowup_of_regular_dense p U.Ifff.subscheme str
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDatumConstruction.natCast_ne_zero_stalk_of_dominant Er strF h (hDom Tr hTr κ E Er q t U hFl hUp hκ hr0 hExp hRun h hh)) ⊤
    (by rw [TopologicalSpace.Opens.coe_top]; exact dense_univ) (fun y _ => hreg y) K

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDatumConstruction.descent_datum_with_blowup_exists_of_descent_datum_exists (hEx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumExists.{u} p) (hReg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerStrictTransformRegularProperViaJets.{u} p) (hDom : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.DescentPreservesDenseOpens.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowupExists.{u} p := by
  intro Tr hTr κ E hFl hAdm δ
  obtain ⟨D, hD⟩ := hEx Tr hTr κ E hFl hAdm δ
  obtain ⟨FS, σ, hσ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDatumConstruction.exists_normalized_blowup_of_dominant hReg hDom Tr hTr κ E D.Er D.q D.t D.U hFl hD.1 hD.2.1 hD.2.2.1 hD.2.2.2.1
    hD.2.2.2.2.1 (D.φ ≫ D.ν) (by rw [Category.assoc]; exact hD.2.2.2.2.2.2.1) D.weightIdealProduct
  exact ⟨⟨D, FS, σ⟩, hD, hσ⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDatumConstruction.descent_datum_with_blowup_exists (hReg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerStrictTransformRegularProperViaJets.{u} p) (hDom : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.DescentPreservesDenseOpens.{u} p) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.DescentGradingExists.{u} p) (hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.DescentWeightIdealsExist.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowupExists.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDatumConstruction.descent_datum_with_blowup_exists_of_descent_datum_exists (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.descent_exists_of_lift_grading_weight (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.descent_lift_exists p hReg hDom) hG hW) hReg hDom

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDatumConstruction.WithBlowup

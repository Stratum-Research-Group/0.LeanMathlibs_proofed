import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.NormalizedBlowupOfFiber
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.OffCentreDensity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetConstructions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.Flatness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.BoundaryComplement
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.RegularLocalRingNormal
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberFlatness.FlatOfRegularStrict
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberFlatness.natCast_ne_zero_of_flat {X : Scheme.{u}} (str : X ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) [Flat str] (x : X) :
    ((p : ℕ) : X.presheaf.stalk x) ≠ 0 := by
  intro h0
  let R := CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
  let y : Spec R := str.base x
  have hyP : y.asIdeal.IsPrime := y.2
  let _ : Algebra R ((Spec R).presheaf.stalk y) := StructureSheaf.stalkAlgebra R y
  have : IsLocalization.AtPrime ((Spec R).presheaf.stalk y) y.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R y
  let φ := (str.stalkMap x).hom
  let _ : Algebra ((Spec R).presheaf.stalk y) (X.presheaf.stalk x) := φ.toAlgebra
  let _ : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (X.presheaf.stalk x) := (φ.comp (algebraMap R _)).toAlgebra
  have : IsScalarTower R ((Spec R).presheaf.stalk y) (X.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h2 : Module.Flat ((Spec R).presheaf.stalk y) (X.presheaf.stalk x) := Flat.stalkMap str x
  have h1 : Module.Flat (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (X.presheaf.stalk x) :=
    (Module.flat_iff_of_isLocalization ((Spec R).presheaf.stalk y) y.asIdeal.primeCompl _).mp h2
  have hp0 : ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hmem : (1 : X.presheaf.stalk x) ∈ Submodule.torsion (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (X.presheaf.stalk x) := by
    refine ⟨⟨((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p), mem_nonZeroDivisors_of_ne_zero hp0⟩, ?_⟩
    show ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) • (1 : X.presheaf.stalk x) = 0
    rw [Algebra.smul_def, mul_one, map_natCast]
    exact h0
  rw [Module.Flat.torsion_eq_bot] at hmem
  exact one_ne_zero hmem

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberFlatness.natCast_ne_zero_iff_openImmersion {X Y : Scheme.{u}} (h : X ⟶ Y) [IsOpenImmersion h] (x : X) (n : ℕ) :
    ((n : ℕ) : Y.presheaf.stalk (h.base x)) ≠ 0 ↔ ((n : ℕ) : X.presheaf.stalk x) ≠ 0 := by
  let e := (asIso (h.stalkMap x)).commRingCatIsoToRingEquiv
  have he : e ((n : ℕ) : Y.presheaf.stalk (h.base x)) = (n : X.presheaf.stalk x) := map_natCast e n
  constructor
  · intro hY h0
    apply hY
    apply e.injective
    rw [he, h0, map_zero]
  · intro hX h0
    apply hX
    rw [← he, h0, map_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberFlatness.isOpen_germ_eq_zero (X : Scheme.{u}) (f : Γ(X, ⊤)) :
    IsOpen {x : X | X.presheaf.germ ⊤ x trivial f = 0} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨W, hxW, iU, iV, hW⟩ := X.presheaf.germ_eq (U := ⊤) (V := ⊤) x trivial trivial f 0
    (by rw [show X.presheaf.germ ⊤ x trivial f = 0 from hx, map_zero])
  rw [map_zero] at hW
  refine ⟨W, fun z hz => ?_, W.2, hxW⟩
  show X.presheaf.germ ⊤ z trivial f = 0
  rw [← X.presheaf.germ_res iU z hz, CommRingCat.comp_apply, hW, map_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberFlatness.natCast_ne_zero_off_centre {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er}
    (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerBaseHypotheses Tr κ Er U) (hFx : ∀ w : Er.I.subscheme, ((p : ℕ) : Er.I.subscheme.presheaf.stalk w) ≠ 0)
    (z : U.Ifff.subscheme) (hz : U.Ifff.subschemeι.base z ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π : Set (U.T2.level κ.L').2.V)) :
    ((p : ℕ) : U.Ifff.subscheme.presheaf.stalk z) ≠ 0 := by
  have hG := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isOpenImmersion_secondTower_boundaryComplement hb
  have hIeq := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.saturatedIdeal_comap_boundaryComplement hb
  have hB : ∀ w : (Er.I.comap ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι ≫ U.secondTowerToBase)).subscheme,
      ((p : ℕ) : (Er.I.comap ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι ≫ U.secondTowerToBase)).subscheme.presheaf.stalk w) ≠ 0 := by
    intro w
    apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberFlatness.natCast_ne_zero_iff_openImmersion (Er.I.comapIso ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι ≫ U.secondTowerToBase)).hom w p).mp
    apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberFlatness.natCast_ne_zero_iff_openImmersion (pullback.snd ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι ≫ U.secondTowerToBase) Er.I.subschemeι) _ p).mp
    exact hFx _
  have hA : ∀ w : (U.Ifff.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι).subscheme,
      ((p : ℕ) : (U.Ifff.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι).subscheme.presheaf.stalk w) ≠ 0 := by
    rw [hIeq]; exact hB
  have hz' : U.Ifff.subschemeι.base z ∈ Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι.base := by
    rw [Scheme.Opens.range_ι]; exact hz
  have hz'' : z ∈ Set.range (pullback.snd (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι U.Ifff.subschemeι).base := by
    rw [IsOpenImmersion.range_pullbackSnd]; exact hz'
  obtain ⟨a, rfl⟩ := hz''
  apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberFlatness.natCast_ne_zero_iff_openImmersion (pullback.snd (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι U.Ifff.subschemeι) a p).mpr
  apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberFlatness.natCast_ne_zero_iff_openImmersion (U.Ifff.comapIso (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι).inv a p).mp
  exact hA _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberFlatness.fiber_flat_of_regular_strict (p : ℕ) [Fact p.Prime] (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerStrictTransformRegularProperViaJets.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.IsFlatAlongDescent.{u} p := by
  intro Tr hTr κ E hF _ D h0
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h0
  obtain ⟨-, hreg, -⟩ := hRS Tr hTr κ D.Er D.U h2 h3 h4 h5
  have hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerBaseHypotheses Tr κ D.Er D.U := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.base_hypotheses_of_run hTr h2 h3 h5
  obtain ⟨str, hstr, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.exists_flat_finiteType_structure_map E D.Er D.q D.t h1.1 hF
  have hFx : ∀ w : D.Er.I.subscheme, ((p : ℕ) : D.Er.I.subscheme.presheaf.stalk w) ≠ 0 :=
    fun w => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberFlatness.natCast_ne_zero_of_flat str w
  have hdom : ∀ x : D.U.Ifff.subscheme, IsDomain (D.U.Ifff.subscheme.presheaf.stalk x) := fun x => by
    have : IsRegularLocalRing (D.U.Ifff.subscheme.presheaf.stalk x) := hreg x
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.regularLocalRingIsNormalDomain _).1
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.flat_of_stalks_isDomain p _ hdom fun z hz0 => ?_
  have hzA : z ∈ {x : D.U.Ifff.subscheme | D.U.Ifff.subscheme.presheaf.germ ⊤ x trivial ((p : ℕ) : Γ(D.U.Ifff.subscheme, ⊤)) = 0} := by
    show D.U.Ifff.subscheme.presheaf.germ ⊤ z trivial ((p : ℕ) : Γ(D.U.Ifff.subscheme, ⊤)) = 0
    rw [map_natCast]; exact hz0
  obtain ⟨z', hz'A, hz'off⟩ :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.dense_preimage_off_centre hb).inter_open_nonempty _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberFlatness.isOpen_germ_eq_zero _ _) ⟨z, hzA⟩
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberFlatness.natCast_ne_zero_off_centre hb hFx z' hz'off
  have : D.U.Ifff.subscheme.presheaf.germ ⊤ z' trivial ((p : ℕ) : Γ(D.U.Ifff.subscheme, ⊤)) = 0 := hz'A
  rwa [map_natCast] at this

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberFlatness.FlatOfRegularStrict

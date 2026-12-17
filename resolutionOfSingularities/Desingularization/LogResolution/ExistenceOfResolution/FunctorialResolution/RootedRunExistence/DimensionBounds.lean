import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.RootPowerMapFlatness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.TorsorRingLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.DimensionCondition
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.DimensionBounds
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.exists_ringKrullDim_le_of_finiteType {S : Type u} [CommRing S] (f : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* S) (hf : f.FiniteType) :
    ∃ d : ℕ, ringKrullDim S ≤ d := by
  let := f.toAlgebra
  have hA : Algebra.FiniteType (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) S := hf
  obtain ⟨ι, _, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial'.mp hA
  have : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.isNoetherianRing_intLocalizationAtPrime p
  refine ⟨1 + Fintype.card ι, ?_⟩
  have hsurj : ringKrullDim S ≤ ringKrullDim (MvPolynomial ι (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) :=
    ringKrullDim_le_of_surjective g.toRingHom hg
  have hpoly := MvPolynomial.ringKrullDim_of_isNoetherianRing (R := _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (ι := ι)
  have hbase : ringKrullDim (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ≤ 1 := by
    rw [← Nat.cast_one, ← Ring.krullDimLE_iff]
    infer_instance
  refine hsurj.trans ?_
  rw [hpoly, ENat.card_eq_coe_fintype_card]
  calc ringKrullDim (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) + (Fintype.card ι : WithBot ℕ∞)
        ≤ 1 + (Fintype.card ι : WithBot ℕ∞) := by
        gcongr
    _ = ((1 + Fintype.card ι : ℕ) : WithBot ℕ∞) := by push_cast; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.ringKrullDim_stalk_le_of_mem {X : Scheme.{u}} (U : X.affineOpens) (x : X) (hx : x ∈ U.1) :
    ringKrullDim (X.presheaf.stalk x) ≤ ringKrullDim Γ(X, U.1) := by
  let := X.presheaf.algebra_section_stalk (U := U.1) ⟨x, hx⟩
  have := U.2.isLocalization_stalk ⟨x, hx⟩
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (U.2.primeIdealOf ⟨x, hx⟩).asIdeal
    (X.presheaf.stalk x)]
  exact Ideal.height_le_ringKrullDim_of_isPrime

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.exists_ringKrullDim_stalk_le {X : Scheme.{u}} (s : X ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) [QuasiCompact s]
    [LocallyOfFiniteType s] : ∃ n : ℕ, ∀ x : X, ringKrullDim (X.presheaf.stalk x) ≤ n := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  have hloc : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ ∃ d : ℕ, ringKrullDim Γ(X, U.1) ≤ d := by
    intro x
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    refine ⟨⟨U, hU⟩, hxU, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.exists_ringKrullDim_le_of_finiteType ((s.appLE ⊤ U le_top).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))).inv.hom) ?_⟩
    refine RingHom.FiniteType.comp ?_ ?_
    · exact HasRingHomProperty.appLE (P := @LocallyOfFiniteType) s inferInstance
        ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ le_top
    · exact RingHom.FiniteType.of_surjective _
        (ConcreteCategory.bijective_of_isIso
          (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))).inv).2
  choose U hxU d hd using hloc
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x => ((U x).1 : Set X))
    (fun x => (U x).1.isOpen.mem_nhds (hxU x))
  refine ⟨t.sup d, fun y => ?_⟩
  have hy : y ∈ ⋃ x ∈ t, ((U x).1 : Set X) := by rw [ht]; trivial
  simp only [Set.mem_iUnion] at hy
  obtain ⟨x, hxt, hyx⟩ := hy
  refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.ringKrullDim_stalk_le_of_mem (U x) y hyx).trans ((hd x).trans ?_)
  exact_mod_cast Finset.le_sup hxt

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.rootTorsorStructureMap (p : ℕ) [Fact p.Prime] :
    Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p)) ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p)))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.affineLineStructureMap (p : ℕ) [Fact p.Prime] :
    Spec (CommRingCat.of (Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) :=
  Spec.map (CommRingCat.ofHom Polynomial.C)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.rootPowerMap_comp_affineLineStructureMap (r0 : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p r0 ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.affineLineStructureMap p = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.rootTorsorStructureMap.{u} p := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootPowerMap_eq_spec, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.affineLineStructureMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.rootTorsorStructureMap, ← Spec.map_comp]
  congr 1
  ext1
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.localizationInt_ringHom_ext _ _

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.locallyOfFiniteType_rootTorsorStructureMap : LocallyOfFiniteType (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.rootTorsorStructureMap.{u} p) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.rootTorsorStructureMap, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.mpr (Algebra.FiniteType.of_surjective
    (Ideal.Quotient.mkₐ (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (Ideal.span {(MvPolynomial.X 1 * MvPolynomial.X 2 - 1 :
      MvPolynomial (Fin 3) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))})) (Ideal.Quotient.mkₐ_surjective _ _))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.rootTorsorDimensionBounded (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.RootTorsorDimensionBounded.{u} p := by
  intro E
  have := E.qc
  have := E.lft
  obtain ⟨n1, h1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.exists_ringKrullDim_stalk_le E.s
  obtain ⟨n2, h2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.exists_ringKrullDim_stalk_le (pullback.fst (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.affineLineStructureMap p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.rootTorsorStructureMap p) ≫ E.s)
  refine ⟨max n1 n2, fun x => (h1 x).trans (by exact_mod_cast le_max_left _ _),
    fun r0 _ x => ?_⟩
  let i : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorScheme p E r0 ⟶ pullback (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.affineLineStructureMap p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.rootTorsorStructureMap p) :=
    pullback.mapDesc (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p r0) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.affineLineStructureMap p) ≫ (pullback.congrHom rfl (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.rootPowerMap_comp_affineLineStructureMap r0)).hom
  have hci : IsClosedImmersion i := inferInstance
  have hs : SurjectiveOnStalks i := inferInstance
  refine (ringKrullDim_le_of_surjective (i.stalkMap x).hom
    (hs.stalkMap_surjective x)).trans ((h2 _).trans ?_)
  exact_mod_cast le_max_right _ _

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.DimensionBounds

import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.NormalizedBlowupOfUnitIdeal
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.AffinePreimages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.MonomialSections
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupIsoOverDenseOpen
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupIsoOverDenseOpenSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.NormalizationToSubscheme
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.app_injective_of_surjective {X Y : Scheme.{u}} (f : Y ⟶ X) [IsReduced X] (hs : Function.Surjective f.base)
    (U : X.Opens) : Function.Injective (f.app U) := by
  intro a b hab
  rw [← sub_eq_zero]
  apply eq_zero_of_basicOpen_eq_bot
  have h0 : f.app U (a - b) = 0 := by rw [map_sub, hab, sub_self]
  have hpre : f ⁻¹ᵁ X.basicOpen (a - b) = ⊥ := by
    rw [Scheme.preimage_basicOpen, h0, Scheme.basicOpen_zero]
  ext x
  simp only [TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨y, rfl⟩ := hs x
  have hy : y ∈ f ⁻¹ᵁ X.basicOpen (a - b) := hx
  rw [hpre] at hy
  exact hy

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.surjective_of_isNormalizedBlowup {X Y : Scheme.{u}} {ν : Y ⟶ X} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν ⊤) : Function.Surjective ν.base := by
  obtain ⟨B, b, ν', hb, rfl, hfin, -, U, hUd, hiso, -⟩ := h
  have : IsIso b := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.isIso_of_isBlowup_unitIdeal hb
  have : IsFinite ν' := hfin
  have hcl : IsClosed (Set.range ν'.base) := ν'.isClosedMap.isClosed_range
  have hsub : (U : Set B) ⊆ Set.range ν'.base := fun y hy => by
    obtain ⟨x, -, hx⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.exists_mem_preimage_eq_of_isIso_restrict ν' U hy
    exact ⟨x, hx⟩
  have hall : Set.range ν'.base = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← hUd.closure_eq]
    exact closure_minimal hsub hcl
  intro x
  obtain ⟨y, hy⟩ : (inv b).base x ∈ Set.range ν'.base := by rw [hall]; trivial
  refine ⟨y, ?_⟩
  simp only [Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.comp_apply, hy]
  change ((inv b) ≫ b).base x = x
  rw [IsIso.inv_hom_id]
  rfl

variable {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.subschemeMap (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E) (H : E.I ≤ D.Er.I.map D.q) : D.Er.I.subscheme ⟶ E.I.subscheme :=
  Scheme.IdealSheafData.subschemeMap D.Er.I E.I D.q H

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.subschemeMap_comp_ι (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E) (H : E.I ≤ D.Er.I.map D.q) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.subschemeMap D H ≫ E.I.subschemeι = D.Er.I.subschemeι ≫ D.q :=
  Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.normalizationToSubscheme (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E) (H : E.I ≤ D.Er.I.map D.q) : D.Nu ⟶ E.I.subscheme := D.ν ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.subschemeMap D H

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.normalizationToSubscheme_comp_ι (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E) (H : E.I ≤ D.Er.I.map D.q) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.normalizationToSubscheme D H ≫ E.I.subschemeι = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient D := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.normalizationToSubscheme, Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.subschemeMap_comp_ι]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.subschemeMap_surjective (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E) (H : E.I ≤ D.Er.I.map D.q) (hUp : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOfSameCodim E D.Er D.q D.t) :
    Function.Surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.subschemeMap D H).base := by
  intro z
  obtain ⟨y, hy⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.isAffineHom_and_surjective hUp).2 (E.I.subschemeι.base z)
  have hyI : y ∈ Set.range D.Er.I.subschemeι.base := by
    rw [Scheme.IdealSheafData.range_subschemeι, hUp.1.2.2.2.1, Scheme.IdealSheafData.support_comap]
    show D.q.base y ∈ (E.I.support : Set E.EE)
    rw [hy, ← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨z, rfl⟩
  obtain ⟨x, rfl⟩ := hyI
  refine ⟨x, E.I.subschemeι.isClosedEmbedding.injective ?_⟩
  rw [← hy]
  change (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.subschemeMap D H ≫ E.I.subschemeι).base x = (D.Er.I.subschemeι ≫ D.q).base x
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.subschemeMap_comp_ι]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.normalizationToSubscheme_surjective (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E) (H : E.I ≤ D.Er.I.map D.q) (hUp : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOfSameCodim E D.Er D.q D.t) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup D.ν ⊤) :
    Function.Surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.normalizationToSubscheme D H).base := by
  intro z
  obtain ⟨x, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.subschemeMap_surjective D H hUp z
  obtain ⟨y, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.surjective_of_isNormalizedBlowup hN x
  exact ⟨y, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.normalizationToSubscheme_app_injective (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E) (H : E.I ≤ D.Er.I.map D.q) (hUp : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOfSameCodim E D.Er D.q D.t) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup D.ν ⊤)
    (U : E.I.subscheme.Opens) : Function.Injective ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.normalizationToSubscheme D H).app U) := by
  have := E.red
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.app_injective_of_surjective _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.normalizationToSubscheme_surjective D H hUp hN) U

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.NormalizationToSubscheme

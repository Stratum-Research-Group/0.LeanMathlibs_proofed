import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.ExistenceConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.DenseOpensCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.LiftToIntegralClosure
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetConstructions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.UniqueFactorizationRegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.DescentLiftExists
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.isEffectiveCartier_top_ideal (X : Scheme.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (⊤ : X.IdealSheafData) := by
  intro x
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨⟨U, hU⟩, 1, hxU, one_mem _, by simp⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.isIso_of_isBlowup_top_ideal {X B : Scheme.{u}} (b : B ⟶ X) (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong b ⊤) : IsIso b := by
  obtain ⟨e, he, -⟩ := hb.2 X (𝟙 X)
    (by rw [Scheme.IdealSheafData.comap_top]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.isEffectiveCartier_top_ideal X)
  refine ⟨e, ?_, he⟩
  exact (hb.2 B b hb.1).unique (by rw [Category.assoc, he, Category.comp_id]) (Category.id_comp _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.isNormal_of_regular_stalks {X : Scheme.{u}} (h : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme X := by
  intro x
  have := h x
  obtain ⟨hd, hu⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FactorialityOfRegularLocalRings.regularLocalRingsAreFactorial.{u} (X.presheaf.stalk x)
  have := hu
  exact ⟨hd, inferInstance⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.descent_lift_exists (p : ℕ) [Fact p.Prime] (hReg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerStrictTransformRegularProperViaJets.{u} p) (hDom : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.DescentPreservesDenseOpens.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.DescentLiftExists.{u} p := by
  intro Tr hTr κ E Er q t U hfl hup hκ hr0 hex hrun Nu ν hν
  obtain ⟨hprop, hreg, -⟩ := hReg Tr hTr κ Er U hκ hr0 hex hrun
  obtain ⟨B, b, ν', hb, hνb, hfin, hN, U0, hU0d, hU0i, -⟩ := hν
  have hle : Er.I ≤ U.Ifff.map U.secondTowerToBase := by
    rw [Scheme.IdealSheafData.le_map_iff_comap_le]
    intro W g hg
    exact (hrun.2.2.2.2.2.2.2.2.2.2.2.2.2 W g).2 ⟨0, by simpa using hg⟩
  set h := Scheme.IdealSheafData.subschemeMap U.Ifff Er.I U.secondTowerToBase hle with hhdef
  have hh : h ≫ Er.I.subschemeι = U.Ifff.subschemeι ≫ U.secondTowerToBase :=
    Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _
  have : LocallyOfFiniteType Er.s := Er.lft
  have : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) :=
    IsLocalization.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
      (isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm)
  have : IsLocallyNoetherian U.Ifff.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian ((U.Ifff.subschemeι ≫ U.secondTowerToBase) ≫ Er.s)
  have hNF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme U.Ifff.subscheme := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.isNormal_of_regular_stalks hreg
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.isIso_of_isBlowup_top_ideal b hb
  have : IsIntegralHom ν' := inferInstance
  have := hU0i
  have hd : Dense (((h ≫ inv b) ⁻¹ᵁ U0 : U.Ifff.subscheme.Opens) : Set U.Ifff.subscheme) := by
    rw [Scheme.Hom.comp_preimage]
    exact hDom Tr hTr κ E Er q t U hfl hup hκ hr0 hex hrun h hh _
      (hU0d.preimage (inv b).isOpenEmbedding.isOpenMap)
  obtain ⟨φ, hφ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.exists_lift_to_integral_of_normal (h ≫ inv b) ν' hNF U0 hd
  refine ⟨φ, ?_⟩
  rw [← hνb, ← hh]
  simp only [← Category.assoc, hφ]
  simp

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.DescentLiftExists

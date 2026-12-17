import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.Defs
import Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NonUnitInLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntLocalizationAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.FiniteType
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.intLocalizationAtPrime_algebraMap_injective {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [IsDomain A] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) A]
    (hp : ((p : ℕ) : A) ≠ 0) : Function.Injective (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) A) := by
  let f := algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) A
  have hker : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  by_cases hb : RingHom.ker f = ⊥
  · exact (RingHom.injective_iff_ker_eq_bot f).2 hb
  exfalso
  have hmax : (RingHom.ker f).IsMaximal := hker.isMaximal hb
  have hm : RingHom.ker f = IsLocalRing.maximalIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) := IsLocalRing.eq_maximalIdeal hmax
  have hpm : ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ∈ RingHom.ker f := by
    rw [hm]
    exact (IsLocalRing.mem_maximalIdeal _).2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.notIsUnitAndNeZeroInLocalization.{u} p).1
  apply hp
  have h0 := (RingHom.mem_ker).1 hpm
  rwa [map_natCast] at h0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.chartFiniteType_of_chartPrimeNeZero {p : ℕ} [Fact p.Prime] (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.ChartPrimeNeZero.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.ChartFiniteType.{u} p := by
  intro hR Tr κ δ E X hX U
  have hX' := hX
  obtain ⟨hRules, -, ⟨hD, -⟩, -⟩ := hX'
  obtain ⟨-, hκ, hr0, hExpo, hUp, -, -, -, -, -, -, -, -⟩ := hD
  have hprop := (hR Tr hRules κ X.D.Er X.D.U hκ hr0 hExpo hUp).1
  have h1 : LocallyOfFiniteType (X.D.U.Ifff.subschemeι ≫ X.D.U.secondTowerToBase) := hprop.toLocallyOfFiniteType
  have h2 : LocallyOfFiniteType X.D.Er.s := X.D.Er.lft
  have h3 : LocallyOfFiniteType ((X.D.U.Ifff.subschemeι ≫ X.D.U.secondTowerToBase) ≫ X.D.Er.s) :=
    MorphismProperty.comp_mem _ _ _ h1 h2
  set f := (X.D.U.Ifff.subschemeι ≫ X.D.U.secondTowerToBase) ≫ X.D.Er.s with hfdef
  have hft : (f.appLE ⊤ U.1 le_top).hom.FiniteType :=
    HasRingHomProperty.appLE (P := @LocallyOfFiniteType) f h3 ⟨⊤, isAffineOpen_top _⟩ U le_top
  let φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* Γ(X.D.U.Ifff.subscheme, U.1) :=
    (f.appLE ⊤ U.1 le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))).inv.hom
  have hφ : φ.FiniteType := by
    refine RingHom.FiniteType.comp hft (RingHom.FiniteType.of_surjective _ ?_)
    exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))).inv).2
  letI : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Γ(X.D.U.Ifff.subscheme, U.1) := φ.toAlgebra
  refine ⟨φ.toAlgebra, hφ, fun hd => ?_⟩
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.intLocalizationAtPrime_algebraMap_injective (hP hR Tr κ δ E X hX U hd)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.FiniteType

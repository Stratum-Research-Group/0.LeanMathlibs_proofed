import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.SpecialFiberInput
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.FlatVerticalLocus
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.DomainStalks
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.isDomain_stalk_fiber {p : ℕ} [Fact p.Prime] {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p}
    {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowup κ E} (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.IsSpecialFiberInput Tr κ δ E X) (z : X.D.Fb) : IsDomain (X.D.Fb.presheaf.stalk z) := by
  obtain ⟨-, -, ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, hπ⟩, -⟩, -⟩ := hX
  obtain ⟨B, b, ν, -, -, -, hN, -⟩ := hπ
  exact (hN z).1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.isDomain_stalk_source {p : ℕ} [Fact p.Prime] {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p}
    {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowup κ E} (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.IsSpecialFiberInput Tr κ δ E X) (x : X.FS) : IsDomain (X.FS.presheaf.stalk x) := by
  obtain ⟨-, -, ⟨-, hσ⟩, -⟩ := hX
  obtain ⟨B, b, ν, -, -, -, hN, -⟩ := hσ
  exact (hN x).1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.stalkMap_injective_of_specializes {Y Z : Scheme.{u}} (f : Y ⟶ Z) {η x : Y} (hη : η ⤳ x)
    [IsDomain (Z.presheaf.stalk (f.base x))] (hinj : Function.Injective (f.stalkMap η)) :
    Function.Injective (f.stalkMap x) := by
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.stalkSpecializes_injective (f.base.hom.map_specializes hη)
  have key := Scheme.Hom.stalkSpecializes_stalkMap_apply f η x hη
  intro a b hab
  apply h1
  apply hinj
  rw [key, key, hab]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.exists_generization_isUnit_isField {Y : Scheme.{u}} (hN : ∀ y : Y, IsDomain (Y.presheaf.stalk y)) (t : Γ(Y, ⊤)) (x : Y)
    (ht : Y.presheaf.germ ⊤ x trivial t ≠ 0) :
    ∃ η : Y, η ⤳ x ∧ IsUnit (Y.presheaf.germ ⊤ η trivial t) ∧ IsField (Y.presheaf.stalk η) := by
  have hR : IsReduced Y := by
    have : ∀ y : Y, _root_.IsReduced (Y.presheaf.stalk y) := fun y => by
      have := hN y; infer_instance
    exact isReduced_of_isReduced_stalk (X := Y)
  have hZ := irreducibleComponent_mem_irreducibleComponents x
  have hZc := isClosed_of_mem_irreducibleComponents _ hZ
  have hI : IsIrreducible (irreducibleComponent x) := isIrreducible_irreducibleComponent
  have hg := hI.isGenericPoint_genericPoint hZc
  set η := hI.genericPoint with hηdef
  have hsp : η ⤳ x := hg.specializes mem_irreducibleComponent
  refine ⟨η, hsp, ?_⟩
  have hcl : closure {η} ∈ irreducibleComponents Y := by
    have e : closure {η} = irreducibleComponent x := hg
    rw [e]; exact hZ
  have hF := isField_stalk_of_closure_mem_irreducibleComponents Y _ hcl
  have := hN x
  have hinj := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.stalkSpecializes_injective hsp
  have e2 : (Y.presheaf.stalkSpecializes hsp).hom (Y.presheaf.germ ⊤ x trivial t) =
      Y.presheaf.germ ⊤ η trivial t := by
    have h3 := Y.presheaf.germ_stalkSpecializes (U := ⊤) (y := x) trivial hsp
    exact congrArg (fun f => f.hom t) h3
  have hne : Y.presheaf.germ ⊤ η trivial t ≠ 0 := by
    rw [← e2]
    intro h0
    exact ht (hinj (by rw [h0, map_zero]))
  obtain ⟨b, hb⟩ := hF.mul_inv_cancel hne
  exact ⟨IsUnit.of_mul_eq_one b hb, hF⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.stalkInjectiveAtGeneralization_of_germNeZero_atUnitFields (p : ℕ) [Fact p.Prime] (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.BoundaryParameterGermNeZero.{u} p) (hO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.StalkInjectiveAtUnitFields.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.StalkInjectiveAtGeneralization.{u} p := by
  intro Tr κ δ E X hX qb hqb x _
  obtain ⟨η, hη, hu, hF⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.exists_generization_isUnit_isField (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.isDomain_stalk_source hX) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.specialFiberBoundary X) x (hT Tr κ δ E X hX x)
  exact ⟨η, hη, hO Tr κ δ E X hX qb hqb η hu hF⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.stalkInjectiveOffUnits_of_atGeneralization (p : ℕ) [Fact p.Prime] (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.StalkInjectiveAtGeneralization.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.StalkInjectiveOffUnits.{u} p := by
  intro Tr κ δ E X hX qb hqb x hx
  obtain ⟨η, hη, hinj⟩ := hG Tr κ δ E X hX qb hqb x hx
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.isDomain_stalk_fiber hX (qb.base x)
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.stalkMap_injective_of_specializes qb hη hinj

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.stalkInjectiveOffUnits_of_germNeZero_atUnitFields (p : ℕ) [Fact p.Prime] (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.BoundaryParameterGermNeZero.{u} p) (hO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.StalkInjectiveAtUnitFields.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.StalkInjectiveOffUnits.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.stalkInjectiveOffUnits_of_atGeneralization p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.stalkInjectiveAtGeneralization_of_germNeZero_atUnitFields p hT hO)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.DomainStalks

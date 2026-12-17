import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.TwistedRingMap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.MonomialSections
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.CoactionGenerators
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite LaurentPolynomial

universe u

section

variable {p : ℕ} [Fact p.Prime]

section
variable {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {q : Er.EE ⟶ E.EE}
  {t : Er.EE ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.coaction_wUnit_zpow (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOfSameCodim E Er q t) (A : E.EE.affineOpens) (b : ℤ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.coaction h A (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.restrictToPreimage Er q A ((Er.w_unit.unit ^ b : Γ(Er.EE, ⊤)ˣ) : Γ(Er.EE, ⊤))) =
      T (-(Er.r0 : ℤ) * b) * C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.restrictToPreimage Er q A ((Er.w_unit.unit ^ b : Γ(Er.EE, ⊤)ˣ) : Γ(Er.EE, ⊤))) := by
  have hu : Units.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.coaction h A).toMonoidHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.restrictedWUnit Er q A) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.laurentUnit (-(Er.r0 : ℤ)) * Units.map (C : Γ(Er.EE, q ⁻¹ᵁ A.1) →+* _).toMonoidHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.restrictedWUnit Er q A) := by
    apply Units.ext
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, Units.val_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.restrictedWUnit_val]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.coaction_wUnit h A
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.restrictToPreimage_wUnit_zpow, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.val_units_map_zpow (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.coaction h A), hu, mul_zpow, Units.val_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.laurentUnit_zpow, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.val_units_map_zpow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.generator_eq (A : E.EE.affineOpens) (hU : IsAffineOpen (q ⁻¹ᵁ A.1)) (g : Γ(E.EE, A.1)) (a : ℕ) (b : ℤ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection Er q (U := ⟨q ⁻¹ᵁ A.1, hU⟩) rfl g a b =
      q.app A.1 g * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.restrictToPreimage Er q A Er.T' ^ a * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.restrictToPreimage Er q A ((Er.w_unit.unit ^ b : Γ(Er.EE, ⊤)ˣ) : Γ(Er.EE, ⊤)) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.map_restrict_refl]
  change q.app A.1 g * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.restrictToPreimage Er q A (Er.T' ^ a * ((Er.w_unit.unit ^ b : Γ(Er.EE, ⊤)ˣ) : Γ(Er.EE, ⊤))) = _
  rw [map_mul, map_pow, mul_assoc]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.coaction_generator (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOfSameCodim E Er q t) (A : E.EE.affineOpens) (hU : IsAffineOpen (q ⁻¹ᵁ A.1)) (g : Γ(E.EE, A.1))
    (a : ℕ) (b : ℤ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.coaction h A (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection Er q (U := ⟨q ⁻¹ᵁ A.1, hU⟩) rfl g a b) =
      T ((a : ℤ) - (Er.r0 : ℤ) * b) * C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection Er q (U := ⟨q ⁻¹ᵁ A.1, hU⟩) rfl g a b) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.generator_eq, map_mul, map_mul, map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.coaction_pullback_eq_C, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.coaction_rootCoordinate, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.coaction_wUnit_zpow, mul_pow, T_pow, map_mul, map_mul, map_pow,
    sub_eq_add_neg, T_add, ← neg_mul]
  simp only [mul_one]
  ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.coaction_of_mem_weight (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOfSameCodim E Er q t) (A : E.EE.affineOpens) (hU : IsAffineOpen (q ⁻¹ᵁ A.1)) (l : ℤ)
    (s : Γ(Er.EE, q ⁻¹ᵁ A.1)) (hs : s ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading Er q).wt ⟨q ⁻¹ᵁ A.1, hU⟩ l) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.coaction h A s = T l * C s := by
  have hsurj := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.isAffineHom_and_surjective h).2
  induction hs using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨A0, hA0, g, a, b, hab, rfl⟩ := hx
    obtain ⟨_, e⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection_base_eq Er q hsurj hA0 (U := ⟨q ⁻¹ᵁ A.1, hU⟩) (B := A) rfl g a b
    change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.coaction h A (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection Er q hA0 g a b) = T l * C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection Er q hA0 g a b)
    rw [e, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.coaction_generator, hab]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, map_add, mul_add]
  | neg x _ hx => rw [map_neg, hx, map_neg, mul_neg]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.inj (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOfSameCodim E Er q t) (A : E.EE.affineOpens) (hU : IsAffineOpen (q ⁻¹ᵁ A.1)) :
    Function.Injective (DirectSum.coeAddMonoidHom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading Er q).wt ⟨q ⁻¹ᵁ A.1, hU⟩)) := by
  have key : ∀ (x : DirectSum ℤ fun l => ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading Er q).wt ⟨q ⁻¹ᵁ A.1, hU⟩ l)) (l : ℤ),
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.coaction h A (DirectSum.coeAddMonoidHom _ x)).coeff l = ((x l : _) : Γ(Er.EE, q ⁻¹ᵁ A.1)) := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => intro l; simp
    | of m s =>
      intro l
      rw [DirectSum.coeAddMonoidHom_of, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.coaction_of_mem_weight h A hU m s s.2, mul_comm, ← single_eq_C_mul_T,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hml : m = l
      · subst hml; simp
      · rw [if_neg hml, DirectSum.of_eq_of_ne (β := fun l => ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading Er q).wt ⟨q ⁻¹ᵁ A.1, hU⟩ l)) m l s (Ne.symm hml)]; rfl
    | add x y hx hy =>
      intro l
      rw [map_add, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy, DirectSum.add_apply,
        AddSubgroup.coe_add]
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine DFinsupp.ext fun l => Subtype.ext ?_
  have e := key x l
  rw [hx, map_zero] at e
  rw [← e]
  rfl

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.CoactionGenerators

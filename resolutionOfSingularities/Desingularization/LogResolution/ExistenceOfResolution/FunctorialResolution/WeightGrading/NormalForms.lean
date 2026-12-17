import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.LocalWeightMembership
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.Lifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.GradingConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.MonomialSections
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.NormalForms
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section

variable {p : ℕ} [Fact p.Prime]

section
variable (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) {X : Scheme.{u}} (q : Er.EE ⟶ X)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection_normal_form (T : Γ(X, ⊤)) (hqT : q.appTop T = Er.T' ^ Er.r0 * Er.w)
    {U : Er.EE.affineOpens} {A : X.affineOpens} (hA : U.1 = q ⁻¹ᵁ A.1) (g : Γ(X, A.1)) (a : ℕ) (b l : ℤ)
    (hab : (a : ℤ) - (Er.r0 : ℤ) * b = l) :
    ∃ h : Γ(X, A.1), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection Er q hA g a b = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection Er q hA h (l % Er.r0).toNat (-(l / Er.r0)) := by
  obtain ⟨k, rfl, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.exists_exponent_decomposition Er.r0 Er.r0_pos a b l hab
  refine ⟨g * (X.presheaf.map (homOfLE le_top).op T) ^ k, ?_⟩
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection, map_mul, map_pow]
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.app_restrict_top q hA.le T]
  erw [hqT]
  simp only [zpow_add, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec, pow_add, pow_mul,
    map_mul, map_pow]
  ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.exists_normal_form_of_mem_weight (hs : Function.Surjective q.base) (T : Γ(X, ⊤)) (hqT : q.appTop T = Er.T' ^ Er.r0 * Er.w)
    {U : Er.EE.affineOpens} {A : X.affineOpens} (hA : U.1 = q ⁻¹ᵁ A.1) (l : ℤ) (s : Γ(Er.EE, U.1))
    (hsl : s ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading Er q).wt U l) :
    ∃ h : Γ(X, A.1), s = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection Er q hA h (l % Er.r0).toNat (-(l / Er.r0)) := by
  induction hsl using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨A0, hA0, g, a, b, hab, rfl⟩ := hx
    obtain ⟨_, e⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection_base_eq Er q hs hA0 hA g a b
    obtain ⟨h, eh⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection_normal_form Er q T hqT hA _ a b l hab
    exact ⟨h, by change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection Er q hA0 g a b = _; rw [e, eh]⟩
  | zero => exact ⟨0, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection_zero Er q hA _ _).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨h1, rfl⟩ := hx
    obtain ⟨h2, rfl⟩ := hy
    exact ⟨h1 + h2, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection_add Er q hA _ _ _ _).symm⟩
  | neg x _ hx =>
    obtain ⟨h1, rfl⟩ := hx
    exact ⟨-h1, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection_neg Er q hA _ _ _).symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.basicOpen_monomialSection (T : Γ(X, ⊤)) (hqT : q.appTop T = Er.T' ^ Er.r0 * Er.w)
    {U : Er.EE.affineOpens} {A : X.affineOpens} (hA : U.1 = q ⁻¹ᵁ A.1) (h : Γ(X, A.1)) (a : ℕ) (b : ℤ) :
    Er.EE.basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection Er q hA h a b) =
      q ⁻¹ᵁ X.basicOpen (if a = 0 then h else h * X.presheaf.map (homOfLE le_top).op T) := by
  have hT' : Er.EE.basicOpen Er.T' = q ⁻¹ᵁ X.basicOpen T := by
    rw [Scheme.preimage_basicOpen_top, hqT, Scheme.basicOpen_mul, Scheme.basicOpen_pow _ _ (by have := Er.r0_pos; omega),
      Scheme.basicOpen_of_isUnit _ Er.w_unit, inf_top_eq]
  have hhA : X.basicOpen h ≤ A.1 := X.basicOpen_le h
  have hu : IsUnit ((Er.w_unit.unit ^ b : Γ(Er.EE, ⊤)ˣ) : Γ(Er.EE, ⊤)) := Units.isUnit _
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection, Scheme.basicOpen_mul, Scheme.basicOpen_res, ← Scheme.preimage_basicOpen,
    Scheme.basicOpen_of_isUnit _ hu, inf_top_eq]
  split_ifs with ha
  · subst ha
    rw [pow_zero, Scheme.basicOpen_of_isUnit _ isUnit_one, inf_top_eq, hA]
    apply le_antisymm
    · intro x hx; exact hx.1.2
    · intro x hx; exact ⟨⟨hhA hx, hx⟩, hhA hx⟩
  · rw [Scheme.basicOpen_pow _ _ (Nat.pos_of_ne_zero ha), hT', hA, Scheme.basicOpen_mul, Scheme.basicOpen_res]
    apply le_antisymm
    · intro x hx; exact ⟨hx.1.2, hx.2⟩
    · intro x hx; exact ⟨⟨hhA hx.1, hx.1⟩, hx.2⟩

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.gradingIsValid_of_internal (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.GradingIsInternal.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.GradingIsValid.{u} p := by
  intro E Er q t h
  obtain ⟨haq, hs⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.isAffineHom_and_surjective h
  have hqT : q.appTop E.T = Er.T' ^ Er.r0 * Er.w := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.rootTorsor_pulls_back_boundary_equation E Er q t h.1]; rfl
  refine ⟨fun x => ?_, fun U hU V hV x hxU hxV => ?_, fun U hU => ⟨hI E Er q t h U hU, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.weight_gradedMonoid Er q hs hU⟩,
    fun U _ V hV hVU l s hsl => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.map_mem_weight Er q hs hV hVU l s hsl, fun U hU l s hsl => ?_⟩
  · obtain ⟨_, ⟨A, hA, rfl⟩, hxA, -⟩ := E.EE.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (q.base x)) isOpen_univ
    exact ⟨⟨q ⁻¹ᵁ A, hA.preimage q⟩, ⟨⟨A, hA⟩, rfl⟩, hxA⟩
  · obtain ⟨A, hA⟩ := hU
    obtain ⟨B, hB⟩ := hV
    have hxA : q.base x ∈ A.1 := by rw [hA] at hxU; exact hxU
    have hxB : q.base x ∈ B.1 := by rw [hB] at hxV; exact hxV
    obtain ⟨_, ⟨C, hC, rfl⟩, hxC, hCAB⟩ := E.EE.isBasis_affineOpens.exists_subset_of_mem_open
      (show q.base x ∈ ((A.1 ⊓ B.1 : E.EE.Opens) : Set E.EE) from ⟨hxA, hxB⟩) (A.1 ⊓ B.1).isOpen
    refine ⟨⟨q ⁻¹ᵁ C, hC.preimage q⟩, ⟨⟨C, hC⟩, rfl⟩, hxC, ?_, ?_⟩
    · rw [hA]; intro y hy; exact (hCAB hy).1
    · rw [hB]; intro y hy; exact (hCAB hy).2
  · obtain ⟨A, hA⟩ := hU
    obtain ⟨hh, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.exists_normal_form_of_mem_weight Er q hs E.T hqT hA l s hsl
    refine ⟨E.EE.affineBasicOpen (if (l % Er.r0).toNat = 0 then hh else hh * E.EE.presheaf.map (homOfLE le_top).op E.T),
      ?_⟩
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.basicOpen_monomialSection Er q E.T hqT hA hh _ _

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.NormalForms

import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.WeightSpaces
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section
variable {X : Scheme.{u}}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.mem_weight_iff (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (U : X.affineOpens) (l : ℤ) (f : Γ(X, U.1)) :
    f ∈ c.weight U l ↔ c.coaction U f = AddMonoidAlgebra.single l f := Iff.rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.one_mem_weight_zero (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (U : X.affineOpens) : (1 : Γ(X, U.1)) ∈ c.weight U 0 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.mem_weight_iff, map_one]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.mul_mem_weight (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (U : X.affineOpens) {i j : ℤ} {a b : Γ(X, U.1)} (ha : a ∈ c.weight U i)
    (hb : b ∈ c.weight U j) : a * b ∈ c.weight U (i + j) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.mem_weight_iff] at *
  rw [map_mul, ha, hb, AddMonoidAlgebra.single_mul_single]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.pow_mem_weight (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (U : X.affineOpens) {i : ℤ} {a : Γ(X, U.1)} (ha : a ∈ c.weight U i) (n : ℕ) :
    a ^ n ∈ c.weight U (n * i) := by
  induction n with
  | zero => simpa using c.one_mem_weight_zero U
  | succ n ih =>
    rw [pow_succ]
    have := c.mul_mem_weight U ih ha
    convert this using 2
    push_cast; ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.inv_mem_weight_neg (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (U : X.affineOpens) {i : ℤ} (v : Γ(X, U.1)ˣ) (hv : (v : Γ(X, U.1)) ∈ c.weight U i) :
    ((v⁻¹ : Γ(X, U.1)ˣ) : Γ(X, U.1)) ∈ c.weight U (-i) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.mem_weight_iff] at *
  have h1 : c.coaction U (v⁻¹ : Γ(X, U.1)ˣ) * c.coaction U v = 1 := by rw [← map_mul, Units.inv_mul, map_one]
  have h2 : (AddMonoidAlgebra.single (-i) ((v⁻¹ : Γ(X, U.1)ˣ) : Γ(X, U.1))) * c.coaction U v = 1 := by
    rw [hv, AddMonoidAlgebra.single_mul_single, neg_add_cancel, Units.inv_mul]; rfl
  have hu : IsUnit (c.coaction U v) := (Units.map (c.coaction U).toMonoidHom v).isUnit
  exact (hu.mul_left_injective (h1.trans h2.symm))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.zpow_mem_weight (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (U : X.affineOpens) {i : ℤ} (v : Γ(X, U.1)ˣ) (hv : (v : Γ(X, U.1)) ∈ c.weight U i)
    (b : ℤ) : ((v ^ b : Γ(X, U.1)ˣ) : Γ(X, U.1)) ∈ c.weight U (b * i) := by
  rcases Int.eq_nat_or_neg b with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, Units.val_pow_eq_pow_val]; exact c.pow_mem_weight U hv n
  · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    have := c.pow_mem_weight U (c.inv_mem_weight_neg U v hv) n
    convert this using 2; ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.coeff_single_eq_ite {R : Type u} [CommRing R] (l m : ℤ) (a : R) :
    (AddMonoidAlgebra.single l a : LaurentPolynomial R).coeff m = if l = m then a else 0 := by
  classical
  rw [AddMonoidAlgebra.coeff_single]; exact Finsupp.single_apply

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.weightProjection (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (U : X.affineOpens) (m : ℤ) : Γ(X, U.1) →+ Γ(X, U.1) where
  toFun f := (c.coaction U f).coeff m
  map_zero' := by simp
  map_add' a b := by simp [map_add, AddMonoidAlgebra.coeff_add]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.weightProjection_coe (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (U : X.affineOpens) (m : ℤ) (x : DirectSum ℤ (fun l => c.weight U l)) :
    c.weightProjection U m (DirectSum.coeAddMonoidHom (c.weight U) x) = (x m : Γ(X, U.1)) := by
  classical
  induction x using DirectSum.induction_on with
  | zero => simp
  | of i a =>
    rw [DirectSum.coeAddMonoidHom_of]
    show (c.coaction U (a : Γ(X, U.1))).coeff m = _
    rw [a.2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.coeff_single_eq_ite, DirectSum.of_apply]
    by_cases h : i = m
    · subst h; simp
    · simp [h]
  | add x y hx hy => rw [map_add, map_add, hx, hy, DirectSum.add_apply, AddSubgroup.coe_add]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.weight_isInternal (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (hc : c.IsAdmissible) (U : X.affineOpens) (hU : U ∈ c.charts) :
    DirectSum.IsInternal (c.weight U) := by
  classical
  obtain ⟨-, -, hcu, hca, -, -⟩ := hc
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    ext m
    have := c.weightProjection_coe U m x
    rw [hx, map_zero] at this
    simp [← this]
  · intro f
    refine ⟨∑ l ∈ (c.coaction U f).coeff.support, DirectSum.of (fun l => c.weight U l) l ⟨(c.coaction U f).coeff l, hca U hU f l⟩, ?_⟩
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    conv_rhs => rw [← hcu U hU f]
    rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.weight_gradedMonoid (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (U : X.affineOpens) : SetLike.GradedMonoid (c.weight U) where
  one_mem := c.one_mem_weight_zero U
  mul_mem _ _ _ _ ha hb := c.mul_mem_weight U ha hb

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.toGrading_isAdmissible (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (hc : c.IsAdmissible) : c.toGrading.IsGradedCover := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  refine ⟨h1, h2, fun U hU => ⟨c.weight_isInternal ⟨h1, h2, h3, h4, h5, h6⟩ U hU, c.weight_gradedMonoid U⟩, ?_, ?_⟩
  · intro U hU V hV h l s hs
    show _ = _
    ext m
    rw [h5 U hU V hV h s m, hs, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.coeff_single_eq_ite, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.coeff_single_eq_ite]
    split_ifs <;> simp
  · intro U hU l s hs
    exact h6 U hU l s hs

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.toGrading_isHom {Y : Scheme.{u}} (cX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (cY : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction Y) (f : Y ⟶ X) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.IsEquivariant cX cY f) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant cX.toGrading cY.toGrading f := by
  refine ⟨h.1, ?_⟩
  intro U hU U' hU' hle l s hs
  show _ = _
  ext m
  rw [h.2 U hU U' hU' hle s m, hs, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.coeff_single_eq_ite, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.coeff_single_eq_ite]
  split_ifs <;> simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.app_restrict_comm {Y : Scheme.{u}} (f : Y ⟶ X) {A B : X.Opens} (hAB : A ≤ B) {U' : Y.Opens}
    (h : U' ≤ f ⁻¹ᵁ A) (h' : U' ≤ f ⁻¹ᵁ B) (x : Γ(X, B)) :
    Y.presheaf.map (homOfLE h).op (f.app A (X.presheaf.map (homOfLE hAB).op x)) =
      Y.presheaf.map (homOfLE h').op (f.app B x) := by
  have := congrArg (fun φ => φ.hom x) (Scheme.Hom.map_appLE f h (homOfLE hAB).op)
  simpa [Scheme.Hom.appLE] using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.isGradingHom_of_isWeightedOver {p : ℕ} [Fact p.Prime] {X0 Y : Scheme.{u}} (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (q : Er.EE ⟶ X0)
    (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction Y) (f : Y ⟶ Er.EE) (h : c.IsWeightedOver Er q f) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading Er q) c.toGrading f := by
  refine ⟨?_, ?_⟩
  · intro y
    obtain ⟨U', hU', U, hA, hy, hle⟩ := h.1 y
    exact ⟨U', hU', ⟨q ⁻¹ᵁ U.1, hA⟩, ⟨U, rfl⟩, hy, hle⟩
  · rintro V - U' hU' hle l s hs
    let pull : Γ(Er.EE, V.1) →+* Γ(Y, U'.1) := (f.app V.1 ≫ Y.presheaf.map (homOfLE hle).op).hom
    let ψ : Γ(Er.EE, ⊤) →+* Γ(Y, U'.1) := (f.appTop ≫ Y.presheaf.map (homOfLE le_top).op).hom
    have hψ : ∀ x, pull (Er.EE.presheaf.map (homOfLE le_top).op x) = ψ x := fun x =>
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.app_restrict_comm f le_top hle le_top x
    change pull s ∈ c.weight U' l
    refine AddSubgroup.closure_induction (p := fun s _ => pull s ∈ c.weight U' l) ?_ ?_ ?_ ?_ hs
    · rintro _ ⟨U, hU, g, a, b, hab, rfl⟩
      have hle' : U'.1 ≤ f ⁻¹ᵁ (q ⁻¹ᵁ U.1) := hU ▸ hle
      obtain ⟨hg, hT, hw⟩ := h.2 U U' hU' hle'
      rw [map_mul, hψ, map_mul, map_pow]
      have e1 : pull (Er.EE.presheaf.map (homOfLE hU.le).op (q.app U.1 g)) =
          Y.presheaf.map (homOfLE hle').op (f.app _ (q.app U.1 g)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.app_restrict_comm f hU.le hle hle' _
      rw [e1]
      have hwu : ((Units.map ψ.toMonoidHom Er.w_unit.unit : Γ(Y, U'.1)ˣ) : Γ(Y, U'.1)) ∈ c.weight U' (-(Er.r0 : ℤ)) := by
        simpa [ψ] using hw
      have e2 : ψ ((Er.w_unit.unit ^ b : Γ(Er.EE, ⊤)ˣ) : Γ(Er.EE, ⊤)) =
          ((Units.map ψ.toMonoidHom Er.w_unit.unit ^ b : Γ(Y, U'.1)ˣ) : Γ(Y, U'.1)) := by
        rw [← map_zpow, Units.coe_map]; rfl
      rw [e2]
      have := c.mul_mem_weight U' (hg g) (c.mul_mem_weight U' (c.pow_mem_weight U' (by simpa [ψ] using hT) a) (c.zpow_mem_weight U' _ hwu b))
      convert this using 2 <;> first | rfl | (rw [← hab]; ring) | simp [ψ]
    · show pull 0 ∈ _; rw [map_zero]; exact zero_mem _
    · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
    · intro x _ hx; rw [map_neg]; exact neg_mem hx

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.WeightSpaces

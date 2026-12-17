import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.WeightSpaces
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.StandardWeights
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.UniquenessOfCoaction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

section

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.diagonalMonoidHom (R : Type u) [CommRing R] : Multiplicative ℤ →* LaurentPolynomial (LaurentPolynomial R) where
  toFun x := AddMonoidAlgebra.single x.toAdd (AddMonoidAlgebra.single x.toAdd 1)
  map_one' := by simp
  map_mul' x y := by
    rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, toAdd_mul, one_mul]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.diagonal (R : Type u) [CommRing R] : LaurentPolynomial R →+* LaurentPolynomial (LaurentPolynomial R) :=
  (AddMonoidAlgebra.lift R (LaurentPolynomial (LaurentPolynomial R)) ℤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.diagonalMonoidHom R)).toRingHom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.diagonal_single {R : Type u} [CommRing R] (l : ℤ) (a : R) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.diagonal R (AddMonoidAlgebra.single l a) = AddMonoidAlgebra.single l (AddMonoidAlgebra.single l a) := by
  show (AddMonoidAlgebra.lift R (LaurentPolynomial (LaurentPolynomial R)) ℤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.diagonalMonoidHom R))
    (AddMonoidAlgebra.single l a) = _
  rw [AddMonoidAlgebra.lift_single]
  show a • AddMonoidAlgebra.single l (AddMonoidAlgebra.single l (1 : R)) = _
  rw [AddMonoidAlgebra.smul_single, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.diagonal_coeff {R : Type u} [CommRing R] (x : LaurentPolynomial R) (l : ℤ) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.diagonal R x).coeff l = AddMonoidAlgebra.single l (x.coeff l) := by
  classical
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, AddMonoidAlgebra.coeff_add, ha, hb]
  | single m a =>
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.diagonal_single, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.coeff_single_eq_ite, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.coeff_single_eq_ite]
    split_ifs <;> simp_all

section
variable {p : ℕ} [Fact p.Prime] {X0 : Scheme.{u}} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {Nu : Scheme.{u}} {F : Nu ⟶ Er.EE}
  {q : Er.EE ⟶ X0}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.tSection_restrict {V V' : Nu.Opens} (h : V' ≤ V) : Nu.presheaf.map (homOfLE h).op (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.tSection Er F V) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.tSection Er F V' :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.presheaf_map_map_apply _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.wSection_restrict {V V' : Nu.Opens} (h : V' ≤ V) : Nu.presheaf.map (homOfLE h).op (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.wSection Er F V) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.wSection Er F V' :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.presheaf_map_map_apply _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.pullbackSection_restrict (U : X0.affineOpens) {V V' : Nu.Opens} (hV : V ≤ F ⁻¹ᵁ (q ⁻¹ᵁ U.1)) (h : V' ≤ V)
    (g : Γ(X0, U.1)) :
    Nu.presheaf.map (homOfLE h).op (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.pullbackSection F q U V hV g) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.pullbackSection F q U V' (h.trans hV) g :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.presheaf_map_map_apply _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.app_eq_tSection (U : X0.Opens) :
    F.app (q ⁻¹ᵁ U) (Er.EE.presheaf.map (homOfLE le_top).op Er.T') = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.tSection Er F (F ⁻¹ᵁ (q ⁻¹ᵁ U)) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.app_presheaf_map]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.app_eq_wSection (U : X0.Opens) :
    F.app (q ⁻¹ᵁ U) (Er.EE.presheaf.map (homOfLE le_top).op Er.w) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.wSection Er F (F ⁻¹ᵁ (q ⁻¹ᵁ U)) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.app_presheaf_map]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.pullbackSection_preimage (U : X0.affineOpens) (g : Γ(X0, U.1)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.pullbackSection F q U (F ⁻¹ᵁ (q ⁻¹ᵁ U.1)) le_rfl g = F.app _ (q.app U.1 g) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.presheaf_map_self_apply _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.pullbackSection_restrict_base {U₁ U₂ : X0.affineOpens} (hU : U₂.1 ≤ U₁.1) {V : Nu.Opens} (h₂ : V ≤ F ⁻¹ᵁ (q ⁻¹ᵁ U₂.1))
    (h₁ : V ≤ F ⁻¹ᵁ (q ⁻¹ᵁ U₁.1)) (g : Γ(X0, U₁.1)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.pullbackSection F q U₂ V h₂ (X0.presheaf.map (homOfLE hU).op g) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.pullbackSection F q U₁ V h₁ g := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.pullbackSection
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.app_presheaf_map, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.app_presheaf_map, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.presheaf_map_map_apply]

variable (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.LocalCoactionHypotheses Er F q)
include hL

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.ringHom_ext_of_generators (U : X0.affineOpens) {V : Nu.Opens} (hV : IsAffineOpen V) (h : V ≤ F ⁻¹ᵁ (q ⁻¹ᵁ U.1)) {C : Type u}
    [CommRing C] (f g : Γ(Nu, V) →+* C) (h1 : ∀ x, f (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.pullbackSection F q U V h x) = g (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.pullbackSection F q U V h x))
    (h2 : f (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.tSection Er F V) = g (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.tSection Er F V)) (h3 : f (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.wSection Er F V) = g (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.wSection Er F V))
    (hn : f (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.tSection Er F V) ∈ nonZeroDivisors C) : f = g := by
  obtain ⟨-, hW⟩ := hL.affine U
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.ringHom_ext_of_restriction hW hV h
  have hA : (f.comp (Nu.presheaf.map (homOfLE h).op).hom).comp (F.app (q ⁻¹ᵁ U.1)).hom =
      (g.comp (Nu.presheaf.map (homOfLE h).op).hom).comp (F.app (q ⁻¹ᵁ U.1)).hom := by
    apply hL.ringHom_ext U
    · intro x
      exact h1 x
    · simp only [RingHom.coe_comp, Function.comp_apply]
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.app_eq_tSection, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.tSection_restrict]; exact h2
    · simp only [RingHom.coe_comp, Function.comp_apply]
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.app_eq_wSection, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.wSection_restrict]; exact h3
  intro b
  obtain ⟨n, a, hna⟩ := hL.birational U b
  have ea := congrArg (fun φ : Γ(Er.EE, q ⁻¹ᵁ U.1) →+* C => φ a) hA
  simp only [RingHom.coe_comp, Function.comp_apply] at ea
  rw [← hna] at ea
  simp only [map_mul, map_pow] at ea
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.tSection_restrict, h2] at ea
  have hp : f (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.tSection Er F V) ^ n ∈ nonZeroDivisors C := pow_mem hn n
  rw [h2] at hp
  have := (mem_nonZeroDivisors_iff.mp hp).2 (f (Nu.presheaf.map (homOfLE h).op b) -
    g (Nu.presheaf.map (homOfLE h).op b)) (by rw [mul_comm, mul_sub]; exact sub_eq_zero.mpr ea)
  exact sub_eq_zero.mp this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.hasStandardWeights_congr_base {U U' : X0.affineOpens} {V : Nu.Opens} (h : V ≤ F ⁻¹ᵁ (q ⁻¹ᵁ U.1))
    (h' : V ≤ F ⁻¹ᵁ (q ⁻¹ᵁ U'.1)) (ρ : Γ(Nu, V) →+* LaurentPolynomial Γ(Nu, V)) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.HasStandardWeights Er F q U V h ρ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.HasStandardWeights Er F q U' V h' ρ := by
  refine ⟨fun g' => ?_, hG.2.1, hG.2.2⟩
  let U'' : X0.affineOpens := ⟨U.1 ⊓ U'.1, hL.inf_affine U U'⟩
  have h'' : V ≤ F ⁻¹ᵁ (q ⁻¹ᵁ U''.1) := fun x hx => ⟨h hx, h' hx⟩
  let pH : Γ(X0, U''.1) →+* Γ(Nu, V) := (q.app U''.1 ≫ F.app _ ≫ Nu.presheaf.map (homOfLE h'').op).hom
  have hpH : ∀ x, pH x = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.pullbackSection F q U'' V h'' x := fun x => rfl
  have key : ρ.comp pH = LaurentPolynomial.C.comp pH := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.ringHom_ext_of_restriction U.2 (hL.inf_affine U U') (inf_le_left : U''.1 ≤ U.1)
    intro x
    simp only [RingHom.coe_comp, Function.comp_apply, hpH]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.pullbackSection_restrict_base _ h'' h, hG.1 x, LaurentPolynomial.single_eq_C]
  have e := congrArg (fun φ : Γ(X0, U''.1) →+* LaurentPolynomial Γ(Nu, V) =>
    φ (X0.presheaf.map (homOfLE (inf_le_right : U''.1 ≤ U'.1)).op g')) key
  simp only [RingHom.coe_comp, Function.comp_apply, hpH] at e
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.pullbackSection_restrict_base _ h'' h'] at e
  rw [e, LaurentPolynomial.single_eq_C]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coaction_counit {U : X0.affineOpens} {V : Nu.Opens} (hV : IsAffineOpen V) (h : V ≤ F ⁻¹ᵁ (q ⁻¹ᵁ U.1))
    (ρ : Γ(Nu, V) →+* LaurentPolynomial Γ(Nu, V)) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.HasStandardWeights Er F q U V h ρ) (f : Γ(Nu, V)) :
    (ρ f).coeff.sum (fun _ a => a) = f := by
  let ε : LaurentPolynomial Γ(Nu, V) →+* Γ(Nu, V) := (AddMonoidAlgebra.lift Γ(Nu, V) Γ(Nu, V) ℤ 1).toRingHom
  have hε : ∀ (l : ℤ) (a : Γ(Nu, V)), ε (AddMonoidAlgebra.single l a) = a := by
    intro l a
    show (AddMonoidAlgebra.lift Γ(Nu, V) Γ(Nu, V) ℤ 1) (AddMonoidAlgebra.single l a) = a
    rw [AddMonoidAlgebra.lift_single, MonoidHom.one_apply, smul_eq_mul, mul_one]
  have key : ε.comp ρ = RingHom.id _ := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.ringHom_ext_of_generators hL U hV h _ _ (fun x => ?_) ?_ ?_ ?_
    · simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply]; rw [hG.1 x, hε]
    · simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply]; rw [hG.2.1, hε]
    · simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply]; rw [hG.2.2, hε]
    · simp only [RingHom.coe_comp, Function.comp_apply]; rw [hG.2.1, hε]; exact hL.tSection_mem_nonZeroDivisors V
  have e := congrArg (fun φ : Γ(Nu, V) →+* Γ(Nu, V) => φ f) key
  simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply] at e
  have e2 : ε (ρ f) = (ρ f).coeff.sum (fun _ a => a) := by
    show (AddMonoidAlgebra.lift Γ(Nu, V) Γ(Nu, V) ℤ 1) (ρ f) = _
    rw [AddMonoidAlgebra.lift_apply]
    simp only [MonoidHom.one_apply, smul_eq_mul, mul_one]
  rw [← e2, e]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coaction_coassoc {U : X0.affineOpens} {V : Nu.Opens} (hV : IsAffineOpen V) (h : V ≤ F ⁻¹ᵁ (q ⁻¹ᵁ U.1))
    (ρ : Γ(Nu, V) →+* LaurentPolynomial Γ(Nu, V)) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.HasStandardWeights Er F q U V h ρ) (f : Γ(Nu, V)) (l : ℤ) :
    ρ ((ρ f).coeff l) = AddMonoidAlgebra.single l ((ρ f).coeff l) := by
  have key : (AddMonoidAlgebra.mapRingHom ℤ ρ).comp ρ = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.diagonal Γ(Nu, V)).comp ρ := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.ringHom_ext_of_generators hL U hV h _ _ (fun x => ?_) ?_ ?_ ?_
    · simp only [RingHom.coe_comp, Function.comp_apply]
      rw [hG.1 x, AddMonoidAlgebra.mapRingHom_single, hG.1 x, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.diagonal_single]
    · simp only [RingHom.coe_comp, Function.comp_apply]
      rw [hG.2.1, AddMonoidAlgebra.mapRingHom_single, hG.2.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.diagonal_single]
    · simp only [RingHom.coe_comp, Function.comp_apply]
      rw [hG.2.2, AddMonoidAlgebra.mapRingHom_single, hG.2.2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.diagonal_single]
    · simp only [RingHom.coe_comp, Function.comp_apply]
      rw [hG.2.1, AddMonoidAlgebra.mapRingHom_single, hG.2.1]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.single_mem_nonZeroDivisors (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.single_mem_nonZeroDivisors (hL.tSection_mem_nonZeroDivisors V) 1) 1
  have e := congrArg
    (fun φ : Γ(Nu, V) →+* LaurentPolynomial (LaurentPolynomial Γ(Nu, V)) => (φ f).coeff l) key
  simp only [RingHom.coe_comp, Function.comp_apply, AddMonoidAlgebra.coeff_mapRingHom] at e
  rw [e, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.diagonal_coeff]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.UniquenessOfCoaction

import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TorsorConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TorusOverIntegers
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits LaurentPolynomial

universe u

section

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.LaurentInt : Type u := LaurentPolynomial (ULift.{u} ℤ)

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.SpecInt : Scheme.{u} := Spec (CommRingCat.of (ULift.{u} ℤ))

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TorusOverInt : Scheme.{u} := Spec (CommRingCat.of _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.LaurentInt.{u})

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.toSpecInt (X : Scheme.{u}) : X ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.SpecInt.{u} := specULiftZIsTerminal.from X

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.specInt_hom_ext {X : Scheme.{u}} (f g : X ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.SpecInt.{u}) : f = g := specULiftZIsTerminal.hom_ext f g

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.intHom (R : Type u) [CommRing R] : ULift.{u} ℤ →+* R :=
  (Int.castRingHom R).comp ULift.ringEquiv.toRingHom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.intHom_ext {R : Type u} [Semiring R] (f g : ULift.{u} ℤ →+* R) : f = g := by
  have hfg : f.comp ULift.ringEquiv.symm.toRingHom = g.comp ULift.ringEquiv.symm.toRingHom :=
    RingHom.ext_int _ _
  ext x
  have h := RingHom.congr_fun hfg x.down
  have hx : ((x.down : ℤ) : ULift.{u} ℤ) = x := by ext; simp
  simp only [RingHom.coe_comp, Function.comp_apply] at h
  rw [← hx]
  simpa using h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentPolynomial_ringHom_ext {R : Type*} {S : Type*} [CommRing R] [CommRing S] (f g : R[T;T⁻¹] →+* S)
    (hC : ∀ a, f (C a) = g (C a)) (hT : f (T 1) = g (T 1)) : f = g := by
  have h1 : (T 1 : R[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add]; simp
  have hTm : f (T (-1)) = g (T (-1)) := by
    have ef : f (T 1) * f (T (-1)) = 1 := by rw [← map_mul, h1, map_one]
    have eg : g (T 1) * g (T (-1)) = 1 := by rw [← map_mul, h1, map_one]
    calc f (T (-1)) = f (T (-1)) * (g (T 1) * g (T (-1))) := by rw [eg, mul_one]
      _ = (f (T 1) * f (T (-1))) * g (T (-1)) := by rw [hT]; ring
      _ = g (T (-1)) := by rw [ef, one_mul]
  refine RingHom.ext fun p => ?_
  induction p using LaurentPolynomial.induction_on with
  | h_C a => exact hC a
  | h_add hp hq => rw [map_add, map_add, hp, hq]
  | h_C_mul_T n a h =>
    have e : (C a * T ((n : ℤ) + 1) : R[T;T⁻¹]) = C a * T n * T 1 := by rw [mul_assoc, ← T_add]
    push_cast
    rw [e, map_mul f, map_mul g, h, hT]
  | h_C_mul_T_Z n a h =>
    have e : (C a * T (-(n : ℤ) - 1) : R[T;T⁻¹]) = C a * T (-n) * T (-1) := by
      rw [mul_assoc, ← T_add]; ring_nf
    rw [e, map_mul f, map_mul g, h, hTm]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentEvalUnit {R : Type u} [CommRing R] (τ : Rˣ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.LaurentInt.{u} →+* R := eval₂ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.intHom R) τ

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.unitToTorus {W : Scheme.{u}} (τ : Γ(W, ⊤)ˣ) : W ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TorusOverInt.{u} :=
  W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentEvalUnit τ))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.IsTorusPullback {X W : Scheme.{u}} (pr : W ⟶ X) (τ : Γ(W, ⊤)ˣ) : Prop :=
  IsPullback pr (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.unitToTorus τ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.toSpecInt X) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.toSpecInt _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TorusOverInt)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.comp_laurentEvalUnit {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S) (τ : Rˣ) :
    g.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentEvalUnit τ) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentEvalUnit (Units.map (g : R →* S) τ) := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentPolynomial_ringHom_ext
  · intro a
    exact RingHom.congr_fun
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.intHom_ext ((g.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentEvalUnit τ)).comp C) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentEvalUnit (Units.map (g : R →* S) τ)).comp C)) a
  · simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentEvalUnit]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.comp_unitToTorus {W W' : Scheme.{u}} (g : W' ⟶ W) (τ : Γ(W, ⊤)ˣ) :
    g ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.unitToTorus τ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.unitToTorus (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.unitPullback g τ) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.unitToTorus _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.unitPullback
  rw [← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc, ← Spec.map_comp]
  have e : CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentEvalUnit τ) ≫ g.appTop = CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentEvalUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.unitPullback g τ)) :=
    CommRingCat.hom_ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.comp_laurentEvalUnit g.appTop.hom τ)
  rw [e]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.isTorusPullback_pullback {X X' W W' : Scheme.{u}} (pr : W ⟶ X) (τ : Γ(W, ⊤)ˣ) (ν : X' ⟶ X) (pr' : W' ⟶ X')
    (νW : W' ⟶ W) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.IsTorusPullback pr τ) (hp : IsPullback pr' νW ν pr) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.IsTorusPullback pr' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.unitPullback νW τ) := by
  have h2 := hp.paste_vert h
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.IsTorusPullback
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.comp_unitToTorus, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.specInt_hom_ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.toSpecInt X') (ν ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.toSpecInt X)]
  exact h2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TorusOverIntegers

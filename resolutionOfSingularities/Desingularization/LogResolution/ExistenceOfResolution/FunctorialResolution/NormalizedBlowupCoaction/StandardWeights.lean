import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.StandardWeights
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {X0 : Scheme.{u}} (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) {Nu : Scheme.{u}} (F : Nu ⟶ Er.EE)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.tSection (V : Nu.Opens) : Γ(Nu, V) := Nu.presheaf.map (homOfLE le_top).op (F.appTop Er.T')

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.wSection (V : Nu.Opens) : Γ(Nu, V) := Nu.presheaf.map (homOfLE le_top).op (F.appTop Er.w)

variable {Er} in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.pullbackSection (q : Er.EE ⟶ X0) (U : X0.affineOpens) (V : Nu.Opens) (h : V ≤ F ⁻¹ᵁ (q ⁻¹ᵁ U.1)) (g : Γ(X0, U.1)) :
    Γ(Nu, V) :=
  Nu.presheaf.map (homOfLE h).op (F.app _ (q.app U.1 g))

variable (q : Er.EE ⟶ X0)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.HasStandardWeights (U : X0.affineOpens) (V : Nu.Opens) (h : V ≤ F ⁻¹ᵁ (q ⁻¹ᵁ U.1))
    (ρ : Γ(Nu, V) →+* LaurentPolynomial Γ(Nu, V)) : Prop :=
  (∀ g : Γ(X0, U.1), ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.pullbackSection F q U V h g) = (AddMonoidAlgebra.single (0 : ℤ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.pullbackSection F q U V h g) : LaurentPolynomial Γ(Nu, V))) ∧
  ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.tSection Er F V) = (AddMonoidAlgebra.single (1 : ℤ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.tSection Er F V) : LaurentPolynomial Γ(Nu, V)) ∧
  ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.wSection Er F V) = (AddMonoidAlgebra.single (-(Er.r0 : ℤ)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.wSection Er F V) : LaurentPolynomial Γ(Nu, V))

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.LocalCoactionHypotheses : Prop where
  affine : ∀ U : X0.affineOpens, IsAffineOpen (q ⁻¹ᵁ U.1) ∧ IsAffineOpen (F ⁻¹ᵁ (q ⁻¹ᵁ U.1))
  inf_affine : ∀ U₁ U₂ : X0.affineOpens, IsAffineOpen (U₁.1 ⊓ U₂.1)
  tSection_mem_nonZeroDivisors : ∀ V : Nu.Opens, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.tSection Er F V ∈ nonZeroDivisors Γ(Nu, V)
  ringHom_ext : ∀ (U : X0.affineOpens) {C : Type u} [CommRing C] (f g : Γ(Er.EE, q ⁻¹ᵁ U.1) →+* C),
    (∀ x, f (q.app U.1 x) = g (q.app U.1 x)) →
    f (Er.EE.presheaf.map (homOfLE le_top).op Er.T') = g (Er.EE.presheaf.map (homOfLE le_top).op Er.T') →
    f (Er.EE.presheaf.map (homOfLE le_top).op Er.w) = g (Er.EE.presheaf.map (homOfLE le_top).op Er.w) → f = g
  birational : ∀ (U : X0.affineOpens) (b : Γ(Nu, F ⁻¹ᵁ (q ⁻¹ᵁ U.1))), ∃ (n : ℕ) (a : Γ(Er.EE, q ⁻¹ᵁ U.1)),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.tSection Er F _ ^ n * b = F.app _ a
  exists_coaction : ∀ U : X0.affineOpens, ∃ ρ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.HasStandardWeights Er F q U (F ⁻¹ᵁ (q ⁻¹ᵁ U.1)) le_rfl ρ

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.presheaf_map_map_apply {Y : Scheme.{u}} {A B C : Y.Opens} (h1 : B ≤ A) (h2 : C ≤ B) (x : Γ(Y, A)) :
    Y.presheaf.map (homOfLE h2).op (Y.presheaf.map (homOfLE h1).op x) =
      Y.presheaf.map (homOfLE (h2.trans h1)).op x := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.presheaf_map_self_apply {Y : Scheme.{u}} {A : Y.Opens} (h : A ≤ A) (x : Γ(Y, A)) :
    Y.presheaf.map (homOfLE h).op x = x := by
  rw [show (homOfLE h).op = 𝟙 (op A) from rfl, CategoryTheory.Functor.map_id]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.app_presheaf_map {X Y : Scheme.{u}} (F : Y ⟶ X) {A B : X.Opens} (hAB : A ≤ B) (x : Γ(X, B)) :
    F.app A (X.presheaf.map (homOfLE hAB).op x) =
      Y.presheaf.map (homOfLE (F.preimage_mono hAB)).op (F.app B x) := by
  have := congrArg (fun φ => φ.hom x) (F.naturality (homOfLE hAB).op)
  simpa using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.ringHom_ext_of_restriction {X : Scheme.{u}} {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U)
    {C : Type u} [CommRing C] (f g : Γ(X, V) →+* C)
    (hfg : ∀ x, f (X.presheaf.map (homOfLE h).op x) = g (X.presheaf.map (homOfLE h).op x)) : f = g := by
  have hm : Mono (Spec.map (X.presheaf.map (homOfLE h).op)) := by
    have e := hU.map_fromSpec hV (homOfLE h).op
    have : Mono (Spec.map (X.presheaf.map (homOfLE h).op) ≫ hU.fromSpec) := by rw [e]; infer_instance
    exact mono_of_mono _ hU.fromSpec
  have h1 : Spec.map (CommRingCat.ofHom f) ≫ Spec.map (X.presheaf.map (homOfLE h).op) =
      Spec.map (CommRingCat.ofHom g) ≫ Spec.map (X.presheaf.map (homOfLE h).op) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext x
    exact hfg x
  have h2 := (cancel_mono _).mp h1
  have h3 := Spec.map_injective h2
  ext x
  exact congrArg (fun φ => φ.hom x) h3

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.single_mem_nonZeroDivisors {R : Type u} [CommRing R] {a : R} (ha : a ∈ nonZeroDivisors R) (l : ℤ) :
    (AddMonoidAlgebra.single l a : LaurentPolynomial R) ∈ nonZeroDivisors (LaurentPolynomial R) := by
  rw [LaurentPolynomial.single_eq_C_mul_T]
  refine mul_mem ?_ (LaurentPolynomial.isUnit_T l).mem_nonZeroDivisors
  rw [mem_nonZeroDivisors_iff]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · ext m
    have := congrArg (fun y : LaurentPolynomial R => y.coeff m) hx
    rw [← LaurentPolynomial.single_eq_C, mul_comm, AddMonoidAlgebra.coeff_mul_single_zero] at this
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at this ⊢
    exact (mem_nonZeroDivisors_iff.mp ha).2 _ this
  · ext m
    have := congrArg (fun y : LaurentPolynomial R => y.coeff m) hx
    rw [← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_mul_single_zero] at this
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at this ⊢
    exact (mem_nonZeroDivisors_iff.mp ha).2 _ this

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.StandardWeights

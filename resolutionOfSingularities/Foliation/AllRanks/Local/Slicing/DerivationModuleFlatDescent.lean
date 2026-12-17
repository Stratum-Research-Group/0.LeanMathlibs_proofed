import Mathlib
import Foliation.AllRanks.Local.Slicing.StronglyGoodFlatDescent
import Foliation.AllRanks.Local.IndEtale.FlatBaseChangeAndFreeness

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts GoodLocus TensorProduct

variable {k : Type*} [Field k] {A B : Type*} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [Algebra A B] [IsScalarTower k A B]

noncomputable def extendDerLinear (TT : Submodule A (Derivation k A A)) (ext : Derivation k A A → Derivation k B B)
    (hext : IsDerivationExtension TT ext) : TT →ₗ[A] Derivation k B B where
  toFun X := ext X
  map_add' X Y := hext.map_add X X.2 Y Y.2
  map_smul' a X := by
    rw [RingHom.id_apply, SetLike.val_smul, hext.map_smul a X X.2, algebraMap_smul]

noncomputable def baseChangeExtendDer (TT : Submodule A (Derivation k A A)) (ext : Derivation k A A → Derivation k B B)
    (hext : IsDerivationExtension TT ext) : B ⊗[A] TT →ₗ[B] Derivation k B B :=
  AlgebraTensorModule.lift
    { toFun := fun b => b • extendDerLinear TT ext hext
      map_add' := fun b c => _root_.add_smul _ _ _
      map_smul' := fun b c => by rw [smul_eq_mul, mul_smul]; rfl }

theorem baseChangeExtendDer_tmul (TT : Submodule A (Derivation k A A)) (ext : Derivation k A A → Derivation k B B)
    (hext : IsDerivationExtension TT ext) (b : B) (X : TT) : baseChangeExtendDer TT ext hext (b ⊗ₜ X) = b • ext X := rfl

def submoduleDerivationCoords (TT : Submodule A (Derivation k A A)) {N : ℕ} (w : Fin N → A) : TT →ₗ[A] (Fin N → A) where
  toFun X := fun i => (X : Derivation k A A) (w i)
  map_add' X Y := by ext i; simp
  map_smul' a X := by ext i; simp

def derivationCoords {N : ℕ} (w : Fin N → A) : Derivation k B B →ₗ[B] (Fin N → B) where
  toFun D := fun i => D (algebraMap A B (w i))
  map_add' X Y := by ext i; simp
  map_smul' a X := by ext i; simp

theorem derivationCoords_baseChangeExtendDer (TT : Submodule A (Derivation k A A)) (ext : Derivation k A A → Derivation k B B)
    (hext : IsDerivationExtension TT ext) {N : ℕ} (w : Fin N → A) (x : B ⊗[A] TT) :
    derivationCoords w (baseChangeExtendDer TT ext hext x) = piScalarRightHom A B B (Fin N) ((submoduleDerivationCoords TT w).lTensor B x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b X =>
    rw [baseChangeExtendDer_tmul, LinearMap.lTensor_tmul, piScalarRightHom_tmul]
    funext i
    simp only [derivationCoords, submoduleDerivationCoords, LinearMap.coe_mk, AddHom.coe_mk, Derivation.smul_apply, smul_eq_mul]
    rw [hext.apply_algebraMap _ X.2, _root_.Algebra.smul_def, mul_comm]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

variable [IsRegularLocalRing A] [IsRegularLocalRing B] [IsLocalHom (algebraMap A B)] [Module.Flat A B]

theorem baseChangeExtendDer_injective (TT : Submodule A (Derivation k A A)) (ext : Derivation k A A → Derivation k B B)
    (hext : IsDerivationExtension TT ext) {N : ℕ} (w : Fin N → A) (hw : ∀ X ∈ TT, (∀ i, X (w i) = 0) → X = 0) :
    Function.Injective (baseChangeExtendDer TT ext hext) := by
  have hco : Function.Injective (submoduleDerivationCoords TT w) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro X hX
    exact Subtype.ext (hw X X.2 fun i => congrFun hX i)
  have h1 : Function.Injective ((submoduleDerivationCoords TT w).lTensor B) := Module.Flat.lTensor_preserves_injective_linearMap _ hco
  have h2 : Function.Injective (piScalarRightHom A B B (Fin N)) := by
    intro x y hxy
    apply (piScalarRight A B B (Fin N)).injective
    rw [piScalarRight_apply, piScalarRight_apply, hxy]
  intro x y hxy
  apply h1; apply h2
  rw [← derivationCoords_baseChangeExtendDer TT ext hext w, ← derivationCoords_baseChangeExtendDer TT ext hext w, hxy]

theorem range_baseChangeExtendDer_eq_extendedDerivations (TT : Submodule A (Derivation k A A)) (ext : Derivation k A A → Derivation k B B)
    (hext : IsDerivationExtension TT ext) : LinearMap.range (baseChangeExtendDer TT ext hext) = extendedDerivations TT ext := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b X =>
      rw [baseChangeExtendDer_tmul]
      exact Submodule.smul_mem _ b (Submodule.subset_span ⟨X, X.2, rfl⟩)
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  · rw [extendedDerivations, Submodule.span_le]
    rintro _ ⟨X, hX, rfl⟩
    exact ⟨1 ⊗ₜ ⟨X, hX⟩, by rw [baseChangeExtendDer_tmul, _root_.one_smul]⟩

theorem free_finite_isStronglyGood_of_baseChange_extendedDerivations (hm : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B)
    (TT : Submodule A (Derivation k A A)) (ext : Derivation k A A → Derivation k B B)
    (hext : IsDerivationExtension TT ext) (hH : ExtensionMapsIntoMaximalIdeal TT ext)
    {N : ℕ} (w : Fin N → A) (hw : ∀ X ∈ TT, (∀ i, X (w i) = 0) → X = 0)
    (hF : Module.Free B (extendedDerivations TT ext)) (hSG : IsStronglyGood (extendedDerivations TT ext)) :
    Module.Free A TT ∧ Module.Finite A TT ∧ IsStronglyGood TT := by
  have hco : Function.Injective (submoduleDerivationCoords TT w) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro X hX
    exact Subtype.ext (hw X X.2 fun i => congrFun hX i)
  haveI hfin : Module.Finite A TT := Module.Finite.of_injective (submoduleDerivationCoords TT w) hco
  let e : B ⊗[A] TT ≃ₗ[B] extendedDerivations TT ext :=
    (LinearEquiv.ofInjective (baseChangeExtendDer TT ext hext) (baseChangeExtendDer_injective TT ext hext w hw)).trans
      (LinearEquiv.ofEq _ _ (range_baseChangeExtendDer_eq_extendedDerivations TT ext hext))
  haveI : Module.Free B (B ⊗[A] TT) := Module.Free.of_equiv e.symm
  haveI : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  haveI hfree : Module.Free A TT := Foliation.AllRanks.Local.IndEtale.freeOfFaithfullyFlatFree A B TT inferInstance
  exact ⟨hfree, hfin, (isStronglyGood_extendedDerivations_iff hm TT hext hH).1 hSG⟩

end Foliation.AllRanks.Local.Slicing

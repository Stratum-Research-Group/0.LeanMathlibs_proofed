import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselianFunctionEquality
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExtensionTransfer Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {L : IntermediateField k Ω}

structure SameElements {O : Subring k} (R : Subring L) (B : Subalgebra O Ω) : Prop where
  mem : ∀ f : L, f ∈ R ↔ (f : Ω) ∈ B
  le : ∀ x ∈ B, x ∈ L

variable {O : Subring k} {R : Subring L} {B : Subalgebra O Ω}

def SameElements.ringEquiv (h : SameElements R B) : R ≃+* B where
  toFun f := ⟨((f : L) : Ω), (h.mem f).1 f.2⟩
  invFun x := ⟨⟨x, h.le x x.2⟩, (h.mem _).2 x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp] theorem SameElements.coe_equiv_apply (h : SameElements R B) (f : R) : ((h.ringEquiv f : B) : Ω) = ((f : L) : Ω) := rfl
@[simp] theorem SameElements.coe_equiv_symm_apply (h : SameElements R B) (x : B) : (((h.ringEquiv.symm x : R) : L) : Ω) = x := rfl

variable {F : Type u} [Field F] [Algebra k F]

def toRingHom (h : SameElements R B) (Q : B →ₐ[O] F) : R →+* F := (Q : B →+* F).comp h.ringEquiv.toRingHom

@[simp] theorem toRingHom_apply (h : SameElements R B) (Q : B →ₐ[O] F) (f : R) : toRingHom h Q f = Q (h.ringEquiv f) := rfl

def IsGroundLinear (O : Subring k) (π : R →+* F) : Prop :=
  ∀ (c : O) (f : R), ((f : L) : Ω) = algebraMap k Ω c.1 → π f = algebraMap k F c.1

def toAlgHom (h : SameElements R B) (π : R →+* F) (hk : IsGroundLinear O π) : B →ₐ[O] F :=
  { π.comp h.ringEquiv.symm.toRingHom with
    commutes' := fun c => hk c _ rfl }

@[simp] theorem ofRingHom_apply (h : SameElements R B) (π : R →+* F) (hk : IsGroundLinear O π) (x : B) : toAlgHom h π hk x = π (h.ringEquiv.symm x) := rfl

theorem toRingHom_ofRingHom (h : SameElements R B) (π : R →+* F) (hk : IsGroundLinear O π) : toRingHom h (toAlgHom h π hk) = π := by
  ext f
  simp

theorem ofRingHom_toRingHom (h : SameElements R B) (Q : B →ₐ[O] F) (hk : IsGroundLinear O (toRingHom h Q)) : toAlgHom h (toRingHom h Q) hk = Q := by
  ext x
  simp

theorem compatible_toRingHom (h : SameElements R B) (Q : B →ₐ[O] F) : IsGroundLinear O (toRingHom h Q) := by
  intro c f hf
  rw [toRingHom_apply]
  have : h.ringEquiv f = algebraMap O B c := Subtype.ext hf
  rw [this, AlgHom.commutes]
  rfl

theorem toRingHom_injective (h : SameElements R B) {Q Q' : B →ₐ[O] F} (he : toRingHom h Q = toRingHom h Q') : Q = Q' := by
  rw [← ofRingHom_toRingHom h Q (compatible_toRingHom h Q), ← ofRingHom_toRingHom h Q' (compatible_toRingHom h Q')]
  congr 1

noncomputable def toAlgHomOrDefault (h : SameElements R B) (π : R →+* F) (Q : B →ₐ[O] F) : B →ₐ[O] F := by
  classical exact if hk : IsGroundLinear O π then toAlgHom h π hk else Q

theorem toRingHom_ofRingHomOrDefault (h : SameElements R B) {π : R →+* F} (hk : IsGroundLinear O π) (Q : B →ₐ[O] F) : toRingHom h (toAlgHomOrDefault h π Q) = π := by
  classical
  simp only [toAlgHomOrDefault, dif_pos hk]
  exact toRingHom_ofRingHom h π hk

end
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart

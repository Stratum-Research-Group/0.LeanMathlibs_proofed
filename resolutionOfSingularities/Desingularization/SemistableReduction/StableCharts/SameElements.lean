import Desingularization.SemistableReduction.StableCharts.HenselianFunctionUniqueness
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.TowerOverChart
open Desingularization.SemistableReduction.FormalFlows.HenselianExtensionMap Desingularization.SemistableReduction.LocalMonomialization

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {L : IntermediateField k Ω}

structure SameElements (R : Subring L) (B : Subalgebra k Ω) : Prop where
  mem : ∀ f : L, f ∈ R ↔ (f : Ω) ∈ B
  le : ∀ x ∈ B, x ∈ L

variable {R : Subring L} {B : Subalgebra k Ω}

def SameElements.ringEquiv (h : SameElements R B) : R ≃+* B where
  toFun f := ⟨((f : L) : Ω), (h.mem f).1 f.2⟩
  invFun x := ⟨⟨x, h.le x x.2⟩, (h.mem _).2 x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp] theorem SameElements.ringEquiv_coe (h : SameElements R B) (f : R) : ((h.ringEquiv f : B) : Ω) = ((f : L) : Ω) := rfl
@[simp] theorem SameElements.ringEquiv_symm_coe (h : SameElements R B) (x : B) : (((h.ringEquiv.symm x : R) : L) : Ω) = x := rfl

variable {F : Type u} [Field F] [Algebra k F]

def pointRingHom (h : SameElements R B) (Q : B →ₐ[k] F) : R →+* F := (Q : B →+* F).comp h.ringEquiv.toRingHom

@[simp] theorem pointRingHom_apply (h : SameElements R B) (Q : B →ₐ[k] F) (f : R) : pointRingHom h Q f = Q (h.ringEquiv f) := rfl

def IsScalarCompatible (π : R →+* F) : Prop := ∀ (c : k) (f : R), ((f : L) : Ω) = algebraMap k Ω c → π f = algebraMap k F c

def toAlgHom (h : SameElements R B) (π : R →+* F) (hk : IsScalarCompatible π) : B →ₐ[k] F :=
  { π.comp h.ringEquiv.symm.toRingHom with
    commutes' := fun c => hk c _ (by simp) }

@[simp] theorem toAlgHom_apply (h : SameElements R B) (π : R →+* F) (hk : IsScalarCompatible π) (x : B) : toAlgHom h π hk x = π (h.ringEquiv.symm x) := rfl

theorem pointRingHom_toAlgHom (h : SameElements R B) (π : R →+* F) (hk : IsScalarCompatible π) : pointRingHom h (toAlgHom h π hk) = π := by
  ext f; simp

theorem toAlgHom_pointRingHom (h : SameElements R B) (Q : B →ₐ[k] F) (hk : IsScalarCompatible (pointRingHom h Q)) : toAlgHom h (pointRingHom h Q) hk = Q := by
  ext x; simp

theorem isScalarCompatible_pointRingHom (h : SameElements R B) (Q : B →ₐ[k] F) : IsScalarCompatible (pointRingHom h Q) := by
  intro c f hf
  rw [pointRingHom_apply]
  have : h.ringEquiv f = algebraMap k B c := Subtype.ext (by simpa using hf)
  rw [this, AlgHom.commutes]

theorem pointRingHom_injective (h : SameElements R B) {Q Q' : B →ₐ[k] F} (he : pointRingHom h Q = pointRingHom h Q') : Q = Q' := by
  rw [← toAlgHom_pointRingHom h Q (isScalarCompatible_pointRingHom h Q), ← toAlgHom_pointRingHom h Q' (isScalarCompatible_pointRingHom h Q')]
  congr 1

noncomputable def toAlgHomOrDefault (h : SameElements R B) (π : R →+* F) (Q : B →ₐ[k] F) : B →ₐ[k] F := by
  classical exact if hk : IsScalarCompatible π then toAlgHom h π hk else Q

theorem pointRingHom_toAlgHomOrDefault (h : SameElements R B) {π : R →+* F} (hk : IsScalarCompatible π) (Q : B →ₐ[k] F) : pointRingHom h (toAlgHomOrDefault h π Q) = π := by
  classical
  simp only [toAlgHomOrDefault, dif_pos hk]; exact pointRingHom_toAlgHom h π hk

end
end Desingularization.SemistableReduction.FormalFlows.TowerOverChart

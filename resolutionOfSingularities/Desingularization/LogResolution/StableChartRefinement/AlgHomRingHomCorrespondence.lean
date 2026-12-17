import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionCompositionSubtraction
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower
open Desingularization.LogResolution.PushedBall.PointExtension Desingularization.LogResolution.LocalMonomialization

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {L : IntermediateField k Ω}

structure HasSameElements (R : Subring L) (B : Subalgebra k Ω) : Prop where
  mem : ∀ f : L, f ∈ R ↔ (f : Ω) ∈ B
  le : ∀ x ∈ B, x ∈ L

variable {R : Subring L} {B : Subalgebra k Ω}

def HasSameElements.ringEquiv (h : HasSameElements R B) : R ≃+* B where
  toFun f := ⟨((f : L) : Ω), (h.mem f).1 f.2⟩
  invFun x := ⟨⟨x, h.le x x.2⟩, (h.mem _).2 x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp] theorem HasSameElements.coe_equiv (h : HasSameElements R B) (f : R) : ((h.ringEquiv f : B) : Ω) = ((f : L) : Ω) := rfl
@[simp] theorem HasSameElements.coe_equiv_symm (h : HasSameElements R B) (x : B) : (((h.ringEquiv.symm x : R) : L) : Ω) = x := rfl

variable {F : Type u} [Field F] [Algebra k F]

def ringHomOfAlgHom (h : HasSameElements R B) (Q : B →ₐ[k] F) : R →+* F := (Q : B →+* F).comp h.ringEquiv.toRingHom

@[simp] theorem ringHomOfAlgHom_apply (h : HasSameElements R B) (Q : B →ₐ[k] F) (f : R) : ringHomOfAlgHom h Q f = Q (h.ringEquiv f) := rfl

def RespectsScalars (π : R →+* F) : Prop := ∀ (c : k) (f : R), ((f : L) : Ω) = algebraMap k Ω c → π f = algebraMap k F c

def algHomOfRingHom (h : HasSameElements R B) (π : R →+* F) (hk : RespectsScalars π) : B →ₐ[k] F :=
  { π.comp h.ringEquiv.symm.toRingHom with
    commutes' := fun c => hk c _ (by simp) }

@[simp] theorem algHomOfRingHom_apply (h : HasSameElements R B) (π : R →+* F) (hk : RespectsScalars π) (x : B) : algHomOfRingHom h π hk x = π (h.ringEquiv.symm x) := rfl

theorem ringHomOfAlgHom_algHomOfRingHom (h : HasSameElements R B) (π : R →+* F) (hk : RespectsScalars π) : ringHomOfAlgHom h (algHomOfRingHom h π hk) = π := by
  ext f; simp

theorem algHomOfRingHom_ringHomOfAlgHom (h : HasSameElements R B) (Q : B →ₐ[k] F) (hk : RespectsScalars (ringHomOfAlgHom h Q)) : algHomOfRingHom h (ringHomOfAlgHom h Q) hk = Q := by
  ext x; simp

theorem compatible_ringHomOfAlgHom (h : HasSameElements R B) (Q : B →ₐ[k] F) : RespectsScalars (ringHomOfAlgHom h Q) := by
  intro c f hf
  rw [ringHomOfAlgHom_apply]
  have : h.ringEquiv f = algebraMap k B c := Subtype.ext (by simpa using hf)
  rw [this, AlgHom.commutes]

theorem ringHomOfAlgHom_injective (h : HasSameElements R B) {Q Q' : B →ₐ[k] F} (he : ringHomOfAlgHom h Q = ringHomOfAlgHom h Q') : Q = Q' := by
  rw [← algHomOfRingHom_ringHomOfAlgHom h Q (compatible_ringHomOfAlgHom h Q), ← algHomOfRingHom_ringHomOfAlgHom h Q' (compatible_ringHomOfAlgHom h Q')]
  congr 1

noncomputable def algHomOfRingHomOrDefault (h : HasSameElements R B) (π : R →+* F) (Q : B →ₐ[k] F) : B →ₐ[k] F := by
  classical exact if hk : RespectsScalars π then algHomOfRingHom h π hk else Q

theorem ringHomOfAlgHom_algHomOfRingHomWithDefault (h : HasSameElements R B) {π : R →+* F} (hk : RespectsScalars π) (Q : B →ₐ[k] F) : ringHomOfAlgHom h (algHomOfRingHomOrDefault h π Q) = π := by
  classical
  simp only [algHomOfRingHomOrDefault, dif_pos hk]; exact ringHomOfAlgHom_algHomOfRingHom h π hk

end
end Desingularization.LogResolution.PushedBall.ChartPointTower

import Desingularization.SemistableReduction.AbhyankarInequality.Henselization
import Desingularization.SemistableReduction.AbhyankarInequality.LocalMonomializationProperties
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions.DerivationKernelField
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

section
variable {M : IntermediateField k Ω}

def kerField (D : Derivation k M Ω) : IntermediateField k Ω where
  carrier := {x | ∃ h : x ∈ M, D ⟨x, h⟩ = 0}
  mul_mem' {a b} ha hb := by
    obtain ⟨ha, ha'⟩ := ha; obtain ⟨hb, hb'⟩ := hb
    refine ⟨M.mul_mem ha hb, ?_⟩
    have : (⟨a * b, M.mul_mem ha hb⟩ : M) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
    rw [this, D.leibniz, ha', hb']; simp
  one_mem' := ⟨M.one_mem, by
    have : (⟨1, M.one_mem⟩ : M) = 1 := rfl
    rw [this]; exact D.map_one_eq_zero⟩
  add_mem' {a b} ha hb := by
    obtain ⟨ha, ha'⟩ := ha; obtain ⟨hb, hb'⟩ := hb
    refine ⟨M.add_mem ha hb, ?_⟩
    have : (⟨a + b, M.add_mem ha hb⟩ : M) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
    rw [this, map_add, ha', hb', add_zero]
  zero_mem' := ⟨M.zero_mem, by
    have : (⟨0, M.zero_mem⟩ : M) = 0 := rfl
    rw [this]; exact D.map_zero⟩
  algebraMap_mem' c := ⟨M.algebraMap_mem c, by
    have : (⟨algebraMap k Ω c, M.algebraMap_mem c⟩ : M) = algebraMap k M c := rfl
    rw [this]; exact D.map_algebraMap c⟩
  inv_mem' a ha := by
    obtain ⟨ha, ha'⟩ := ha
    refine ⟨M.inv_mem ha, ?_⟩
    have : (⟨a⁻¹, M.inv_mem ha⟩ : M) = (⟨a, ha⟩ : M)⁻¹ := rfl
    rw [this, D.leibniz_inv, ha']; simp

def conjDerivation (σ : M ≃ₐ[k] M) (D : Derivation k M Ω) (hD : ∀ a, D a ∈ M) (ν : Ω) :
    Derivation k M Ω :=
  Derivation.mk'
    { toFun := fun x => ν * (σ ⟨D (σ.symm x), hD _⟩ : Ω)
      map_add' := fun x y => by
        have : (⟨D (σ.symm (x + y)), hD _⟩ : M) = ⟨D (σ.symm x), hD _⟩ + ⟨D (σ.symm y), hD _⟩ :=
          Subtype.ext (by simp [map_add])
        rw [this, map_add]; push_cast; ring
      map_smul' := fun c x => by
        have : (⟨D (σ.symm (c • x)), hD _⟩ : M) = c • ⟨D (σ.symm x), hD _⟩ :=
          Subtype.ext (by simp [map_smul])
        simp only [RingHom.id_apply]
        rw [this, map_smul]
        simp only [Algebra.smul_def]
        rw [IntermediateField.coe_mul]
        have e : ((algebraMap k M c : M) : Ω) = algebraMap k Ω c := rfl
        rw [e]; ring }
    (fun x y => by
      have : (⟨D (σ.symm (x * y)), hD _⟩ : M) =
          σ.symm x * ⟨D (σ.symm y), hD _⟩ + σ.symm y * ⟨D (σ.symm x), hD _⟩ :=
        Subtype.ext (by simp [map_mul, D.leibniz, Algebra.smul_def])
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [this, map_add, map_mul, map_mul, σ.apply_symm_apply, σ.apply_symm_apply]
      simp only [Algebra.smul_def, IntermediateField.algebraMap_apply]
      push_cast; ring)

theorem conjDerivation_apply (σ : M ≃ₐ[k] M) (D : Derivation k M Ω) (hD : ∀ a, D a ∈ M) (ν : Ω) (x : M) :
    conjDerivation σ D hD ν x = ν * (σ ⟨D (σ.symm x), hD _⟩ : Ω) := rfl

end
end Desingularization.SemistableReduction.ImmediateExtensions.DerivationKernelField

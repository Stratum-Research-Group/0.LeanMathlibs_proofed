import Mathlib
import Foliation.AllRanks.Local.Slicing.FreeStronglyGoodTransferIndEtale
import Foliation.AllRanks.Local.Slicing.StronglyGoodFlatDescent
import Foliation.Curves.LocalToGlobal.EssentiallyEtaleFacts
import Foliation.Curves.GaloisCharts.GoodDerivationFlatEtale

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts CodimOne.PowerSeries

section Gen

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def fractionSubfield (A : Subalgebra k E) : Subfield E where
  carrier := {z | ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ z = a / b}
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
    exact ⟨a * c, A.mul_mem ha hc, b * d, A.mul_mem hb hd, mul_ne_zero hb0 hd0, by rw [div_mul_div_comm]⟩
  one_mem' := ⟨1, A.one_mem, 1, A.one_mem, one_ne_zero, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
    exact ⟨a * d + b * c, A.add_mem (A.mul_mem ha hd) (A.mul_mem hb hc), b * d, A.mul_mem hb hd,
      mul_ne_zero hb0 hd0, by rw [div_add_div _ _ hb0 hd0]⟩
  zero_mem' := ⟨0, A.zero_mem, 1, A.one_mem, one_ne_zero, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
    exact ⟨-a, A.neg_mem ha, b, hb, hb0, by rw [neg_div]⟩
  inv_mem' := by
    rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
    by_cases h : a = 0
    · exact ⟨0, A.zero_mem, 1, A.one_mem, one_ne_zero, by simp [h]⟩
    · exact ⟨b, hb, a, ha, h, by rw [inv_div]⟩

theorem mem_fractionSubfield_iff {A : Subalgebra k E} {z : E} : z ∈ fractionSubfield A ↔ ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ z = a / b :=
  Iff.rfl

theorem mem_fractionSubfield_of_mem (A : Subalgebra k E) {z : E} (hz : z ∈ A) : z ∈ fractionSubfield A :=
  ⟨z, hz, 1, A.one_mem, one_ne_zero, by simp⟩

theorem derivation_apply_adjoin_mem {A B : Subalgebra k E} (hAB : A ≤ B) (σ : Set A) (θ : Derivation k E E)
    (h : ∀ l ∈ σ, θ (l : E) ∈ B) : ∀ a ∈ Algebra.adjoin k σ, θ (a : E) ∈ B := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap r =>
    have : ((algebraMap k A r : A) : E) = algebraMap k E r := rfl
    rw [this, Derivation.map_algebraMap]; exact B.zero_mem
  | add x y _ _ hx hy => rw [Subalgebra.coe_add, map_add]; exact B.add_mem hx hy
  | mul x y _ _ hx hy =>
    rw [Subalgebra.coe_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact B.add_mem (B.mul_mem (hAB x.2) hy) (B.mul_mem (hAB y.2) hx)

theorem derivation_apply_mem_of_localization_generators {A B : Subalgebra k E} (hAB : A ≤ B) (σ : Set A)
    (hσ : ∀ s : A, ∃ t ∈ Algebra.adjoin k σ, IsUnit t ∧ s * t ∈ Algebra.adjoin k σ) (θ : Derivation k E E)
    (h : ∀ l ∈ σ, θ (l : E) ∈ B) : ∀ s ∈ A, θ s ∈ B := by
  intro s hs
  obtain ⟨t, ht, ⟨u, rfl⟩, hst⟩ := hσ ⟨s, hs⟩
  have h1 := derivation_apply_adjoin_mem hAB σ θ h _ ht
  have h2 := derivation_apply_adjoin_mem hAB σ θ h _ hst
  have hu : ((u : A) : E) * ((u⁻¹ : Aˣ) : A) = 1 := by
    rw [← Subalgebra.coe_mul, Units.mul_inv, Subalgebra.coe_one]
  have e : θ s = ((u⁻¹ : Aˣ) : A) * θ (((⟨s, hs⟩ : A) * (u : A) : A) : E) -
      ((u⁻¹ : Aˣ) : A) * s * θ ((u : A) : E) := by
    rw [Subalgebra.coe_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    simp only
    linear_combination (-(θ s)) * hu
  rw [e]
  have hv : (((u⁻¹ : Aˣ) : A) : E) ∈ B := hAB ((u⁻¹ : Aˣ) : A).2
  exact B.sub_mem (B.mul_mem hv h2) (B.mul_mem (B.mul_mem hv (hAB hs)) h1)

theorem derivation_eq_zero_of_localization_generators {A : Subalgebra k E} (σ : Set A)
    (hσ : ∀ s : A, ∃ t ∈ Algebra.adjoin k σ, IsUnit t ∧ s * t ∈ Algebra.adjoin k σ)
    {M : Type*} [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]
    (D : Derivation k A M) (h : ∀ l ∈ σ, D l = 0) : ∀ s, D s = 0 := by
  have had : ∀ a ∈ Algebra.adjoin k σ, D a = 0 := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact h x hx
    | algebraMap r => exact D.map_algebraMap r
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  intro s
  obtain ⟨t, ht, ⟨u, rfl⟩, hst⟩ := hσ s
  have e1 := had _ hst
  rw [Derivation.leibniz, had _ ht, smul_zero, zero_add] at e1
  have : ((u⁻¹ : Aˣ) : A) • ((u : A) • D s) = D s := by
    rw [smul_smul, Units.inv_mul, one_smul]
  rw [← this, e1, smul_zero]

end Gen

section Ext

variable {k E : Type u} [Field k] [Field E] [Algebra k E] {A B : Subalgebra k E} [Algebra A B]
  [IsScalarTower k A B] [IsScalarTower A B E]

theorem coe_algebraMap_inclusion (a : A) : ((algebraMap A B a : B) : E) = a := by
  have := IsScalarTower.algebraMap_apply A B E a
  exact this.symm

variable [Algebra.FormallyEtale A B]

noncomputable def extendDerivation (X : Derivation k A A) : Derivation k B B :=
  Classical.choose (Curves.GaloisCharts.derivation_extend_of_formallyEtale (R := k) (S := A) (T := B) (M := B) ((Algebra.linearMap A B).compDer X))

theorem extendDerivation_algebraMap (X : Derivation k A A) (a : A) : extendDerivation (B := B) X (algebraMap A B a) = algebraMap A B (X a) := by
  have := Classical.choose_spec
    (Curves.GaloisCharts.derivation_extend_of_formallyEtale (R := k) (S := A) (T := B) (M := B) ((Algebra.linearMap A B).compDer X)) a
  rw [extendDerivation, this]; rfl

theorem derivationToField_ext_of_formallyEtale (D₁ D₂ : Derivation k B E) (h : ∀ a : A, D₁ (algebraMap A B a) = D₂ (algebraMap A B a)) :
    D₁ = D₂ :=
  Curves.GaloisCharts.derivation_ext_of_formallyUnramified (R := k) (S := A) (T := B) (M := E) D₁ D₂ h

theorem derivation_ext_of_formallyEtale (D₁ D₂ : Derivation k B B) (h : ∀ a : A, D₁ (algebraMap A B a) = D₂ (algebraMap A B a)) :
    D₁ = D₂ :=
  Curves.GaloisCharts.derivation_ext_of_formallyUnramified (R := k) (S := A) (T := B) (M := B) D₁ D₂ h

theorem isDerivationExtension_extendDerivation (TT : Submodule A (Derivation k A A)) : GoodLocus.IsDerivationExtension TT (extendDerivation (A := A) (B := B)) := by
  refine ⟨fun X _ Y _ => ?_, fun c X _ => ?_, fun X _ f => extendDerivation_algebraMap (B := B) X f, fun X _ Y _ => ?_⟩
  · apply derivation_ext_of_formallyEtale (A := A); intro a
    rw [Derivation.add_apply, extendDerivation_algebraMap, extendDerivation_algebraMap, extendDerivation_algebraMap, Derivation.add_apply, map_add]
  · apply derivation_ext_of_formallyEtale (A := A); intro a
    rw [Derivation.smul_apply, extendDerivation_algebraMap, extendDerivation_algebraMap, Derivation.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]
  · apply derivation_ext_of_formallyEtale (A := A); intro a
    rw [Derivation.commutator_apply, extendDerivation_algebraMap, extendDerivation_algebraMap, extendDerivation_algebraMap, extendDerivation_algebraMap,
      extendDerivation_algebraMap, Derivation.commutator_apply, map_sub]

theorem derivation_eq_zero_on_extension_of_eq_zero (θ : Derivation k E E) (h : ∀ a ∈ A, θ a = 0) : ∀ b ∈ B, θ b = 0 := by
  have := derivationToField_ext_of_formallyEtale (A := A) (B := B) (θ.compAlgebraMap B) 0 (fun a => by
    rw [Derivation.compAlgebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact (h a a.2).trans (by simp))
  intro b hb
  have h2 := congrArg (fun D : Derivation k B E => D ⟨b, hb⟩) this
  simpa [Derivation.compAlgebraMap_apply] using h2

theorem derivation_apply_eq_extendDerivation_restrict (θ : Derivation k E E) (h : ∀ a ∈ A, θ a ∈ A) (b : B) :
    θ b = ((extendDerivation (B := B) (derivationRestrict A θ h) b : B) : E) := by
  have := derivationToField_ext_of_formallyEtale (A := A) (B := B) (θ.compAlgebraMap B)
    ((Algebra.linearMap B E).compDer (extendDerivation (B := B) (derivationRestrict A θ h))) (fun a => by
      rw [Derivation.compAlgebraMap_apply, ← IsScalarTower.algebraMap_apply]
      show θ (algebraMap A E a) = ((extendDerivation (B := B) _ (algebraMap A B a) : B) : E)
      rw [extendDerivation_algebraMap, coe_algebraMap_inclusion]
      rfl)
  have h2 := congrArg (fun D : Derivation k B E => D b) this
  simpa [Derivation.compAlgebraMap_apply] using h2

theorem derivation_mapsTo_extension_of_mapsTo (θ : Derivation k E E) (h : ∀ a ∈ A, θ a ∈ A) : ∀ b ∈ B, θ b ∈ B := fun b hb => by
  rw [derivation_apply_eq_extendDerivation_restrict θ h ⟨b, hb⟩]; exact Subtype.prop _

end Ext

end Foliation.AllRanks.Local.Slicing

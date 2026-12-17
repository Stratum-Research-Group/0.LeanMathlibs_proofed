import Mathlib
import Foliation.AllRanks.Local.GoodLocus.LieAlgebraJordanLemmas
namespace Foliation.AllRanks.Local.LieAndTame end Foliation.AllRanks.Local.LieAndTame

universe u v w

namespace Foliation.AllRanks.Local.IndEtale

attribute [local instance] LieRing.ofAssociativeRing

def _root_.Foliation.AllRanks.Local.LieAndTame.MatrixLieSubalgebraAbelianOfNoNilpotent : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (N : ℕ)
    (g : Submodule K (Matrix (Fin N) (Fin N) K)),
    (∀ x ∈ g, ∀ y ∈ g, x * y - y * x ∈ g) → (∀ x ∈ g, IsNilpotent x → x = 0) →
    ∀ x ∈ g, ∀ y ∈ g, x * y = y * x

def _root_.Foliation.AllRanks.Local.LieAndTame.RepresentationCommOfNoNilpotent : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (V : Type v) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (W : Type w) [AddCommGroup W] [Module K W] (ρ : W →ₗ[K] Module.End K V),
    (∀ x y : W, ∃ z : W, ρ z = ρ x * ρ y - ρ y * ρ x) → (∀ x : W, IsNilpotent (ρ x) → x = 0) →
    ∀ x y : W, ρ x * ρ y = ρ y * ρ x

def _root_.Foliation.AllRanks.Local.LieAndTame.LieAlgebraAbelianOfNoNilpotentAction : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (L : Type v) [LieRing L] [LieAlgebra K L]
    (M : Type w) [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] [FiniteDimensional K M],
    (∀ x : L, IsNilpotent (LieModule.toEnd K L M x) → x = 0) → IsLieAbelian L

theorem _root_.Foliation.AllRanks.Local.LieAndTame.representationCommOfNoNilpotent : LieAndTame.RepresentationCommOfNoNilpotent.{u, v, w} := by
  intro K _ _ _ V _ _ _ W _ _ ρ hcl hnil x y
  refine GoodLocus.commute_of_lieSubalgebra_without_nilpotents K V (LinearMap.range ρ) ?_ ?_ (ρ x) ⟨x, rfl⟩ (ρ y) ⟨y, rfl⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    obtain ⟨z, hz⟩ := hcl a b
    exact ⟨z, hz⟩
  · rintro _ ⟨a, rfl⟩ ha
    rw [hnil a ha, map_zero]

theorem _root_.Foliation.AllRanks.Local.LieAndTame.matrixLieSubalgebraAbelianOfNoNilpotent : LieAndTame.MatrixLieSubalgebraAbelianOfNoNilpotent.{u} := by
  intro K _ _ _ N g hcl hnil x hx y hy
  let e : Matrix (Fin N) (Fin N) K ≃ₐ[K] Module.End K (Fin N → K) := Matrix.toLinAlgEquiv'
  let ρ : g →ₗ[K] Module.End K (Fin N → K) := e.toLinearMap.comp g.subtype
  have hρ : ∀ a : g, ρ a = e (a : Matrix (Fin N) (Fin N) K) := fun _ => rfl
  have key := LieAndTame.representationCommOfNoNilpotent K (Fin N → K) g ρ ?_ ?_ ⟨x, hx⟩ ⟨y, hy⟩
  · rw [hρ, hρ, ← map_mul, ← map_mul] at key
    exact e.injective key
  · intro a b
    refine ⟨⟨a * b - b * a, hcl a a.2 b b.2⟩, ?_⟩
    simp only [hρ, map_sub, map_mul]
  · intro a ha
    rw [hρ] at ha
    have h2 : IsNilpotent (a : Matrix (Fin N) (Fin N) K) := by
      have := ha.map e.symm
      simpa using this
    exact Subtype.ext (hnil a a.2 h2)

theorem _root_.Foliation.AllRanks.Local.LieAndTame.lieAlgebraAbelianOfNoNilpotentAction : LieAndTame.LieAlgebraAbelianOfNoNilpotentAction.{u, v, w} := by
  intro K _ _ _ L _ _ M _ _ _ _ _ hnil
  let ρ : L →ₗ[K] Module.End K M := (LieModule.toEnd K L M : L →ₗ⁅K⁆ Module.End K M).toLinearMap
  have hρ : ∀ a : L, ρ a = LieModule.toEnd K L M a := fun _ => rfl
  have hbr : ∀ a b : L, LieModule.toEnd K L M ⁅a, b⁆ =
      LieModule.toEnd K L M a * LieModule.toEnd K L M b - LieModule.toEnd K L M b * LieModule.toEnd K L M a := by
    intro a b
    rw [LieHom.map_lie, Ring.lie_def]
  refine ⟨fun a b => ?_⟩
  have key := LieAndTame.representationCommOfNoNilpotent K M L ρ (fun a b => ⟨⁅a, b⁆, by rw [hρ, hρ, hρ, hbr]⟩)
    (fun a ha => hnil a (by rw [← hρ]; exact ha)) a b
  apply hnil
  rw [hbr]
  rw [hρ, hρ] at key
  rw [key, sub_self]
  exact IsNilpotent.zero

end Foliation.AllRanks.Local.IndEtale

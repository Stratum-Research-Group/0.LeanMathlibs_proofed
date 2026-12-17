import Mathlib

open Set Pointwise
open scoped commutatorElement

namespace Desingularization.AbsorbingWords

section
variable {κ : Type*} (Γ : Type*) [Group Γ] [MulAction Γ κ] (M : Matroid κ)

def IndepOver (C A B : Set κ) : Prop :=
  M.eRk (C ∪ A ∪ B) + M.eRk A = M.eRk (C ∪ A) + M.eRk (A ∪ B)

def IsFiniteRankFlat (A : Set κ) : Prop := M.IsFlat A ∧ M.IsRkFinite A

structure IsHomogeneousMatroidAction : Prop where
  ground : M.E = univ
  eRk_smul : ∀ (σ : Γ) (S : Set κ), M.eRk (σ • S) = M.eRk S
  closure_smul : ∀ (σ : Γ) (S : Set κ), M.closure (σ • S) = σ • M.closure S
  free : ∀ A B C : Set κ, M.IsRkFinite A → M.IsRkFinite B → M.IsRkFinite C →
    ∃ σ ∈ fixingSubgroup Γ A, IndepOver M (σ • C) A B
  stat : ∀ (A B C : Set κ) (σ : Γ), IsFiniteRankFlat M A → M.IsRkFinite B → M.IsRkFinite C →
    σ ∈ fixingSubgroup Γ A → IndepOver M C A B → IndepOver M (σ • C) A B →
    ∃ τ ∈ fixingSubgroup Γ (A ∪ B), ∀ x ∈ C, τ • x = σ • x
  canon : ∀ A B D C : Set κ, IsFiniteRankFlat M A → IsFiniteRankFlat M B → A ⊆ D → B ⊆ D → M.IsRkFinite D →
    M.IsRkFinite C → IndepOver M C A D → IndepOver M C B D → IndepOver M C (A ∩ B) D

variable {Y : Type*} [MulAction Γ Y]

def leastSupport (y : Y) : Set κ := ⋂₀ {A | IsFiniteRankFlat M A ∧ MulAction.Supports Γ A y}

noncomputable def relRank (A : Set κ) (y : Y) : ℕ∞ := M.eRk (leastSupport Γ M y ∪ A) - M.eRk A

def fixingOrbit (A : Set κ) (y : Y) : Set Y := {x | ∃ σ ∈ fixingSubgroup Γ A, σ • y = x}

variable (Y) in
def HasBoundedRankSupport (n : ℕ) : Prop :=
  ∀ y : Y, ∃ A : Set κ, M.IsFlat A ∧ M.eRk A ≤ n ∧ MulAction.Supports Γ A y

variable {G : Type*} [Group G] [MulDistribMulAction Γ G]

def typeRatioSubgroup (A : Set κ) (g : G) : Subgroup G :=
  Subgroup.closure {z | ∃ x ∈ fixingOrbit Γ A g, ∃ y ∈ fixingOrbit Γ A g, z = x * y⁻¹}

def IsConnected (H : Subgroup G) : Prop := ∃ (A : Set κ) (g : G), IsFiniteRankFlat M A ∧ H = typeRatioSubgroup Γ A g

noncomputable def infSupRelRank (H : Subgroup G) : ℕ∞ :=
  ⨅ (A : Set κ) (_ : IsFiniteRankFlat M A), ⨆ (h : G) (_ : h ∈ H), relRank Γ M A h

def IsGeneric (A : Set κ) (H : Subgroup G) (x : G) : Prop := x ∈ H ∧ relRank Γ M A x = infSupRelRank Γ M H

end

universe u v w

def AlgebraicMatroidGeometry : Prop :=
  ∀ (κ₀ : Type u) (κ : Type v) [Field κ₀] [Field κ] [Algebra κ₀ κ] [IsAlgClosed κ],
    ¬ (AlgebraicIndependent.matroid κ₀ κ).IsRkFinite univ →
    IsHomogeneousMatroidAction (κ ≃ₐ[κ₀] κ) (AlgebraicIndependent.matroid κ₀ κ)

def ConnectedHullGenericProperties : Prop :=
  ∀ (κ : Type u) (Γ : Type v) [Group Γ] [MulAction Γ κ] (M : Matroid κ), IsHomogeneousMatroidAction Γ M →
  ∀ (G : Type w) [Group G] [MulDistribMulAction Γ G] (n : ℕ), HasBoundedRankSupport Γ M G n →
  ∀ (A : Set κ) (g : G), IsFiniteRankFlat M A →
    infSupRelRank Γ M (typeRatioSubgroup Γ A g) ≤ n ∧
    ∀ B : Set κ, IsFiniteRankFlat M B → A ⊆ B →
      (∃ x, IsGeneric Γ M B (typeRatioSubgroup Γ A g) x) ∧
      (∀ h ∈ typeRatioSubgroup Γ A g, relRank Γ M B h ≤ infSupRelRank Γ M (typeRatioSubgroup Γ A g)) ∧
      (∀ x y, IsGeneric Γ M B (typeRatioSubgroup Γ A g) x → IsGeneric Γ M B (typeRatioSubgroup Γ A g) y → y ∈ fixingOrbit Γ B x) ∧
      (∀ x, IsGeneric Γ M B (typeRatioSubgroup Γ A g) x → typeRatioSubgroup Γ B x = typeRatioSubgroup Γ A g) ∧
      (∀ h ∈ typeRatioSubgroup Γ A g, ∃ y z, IsGeneric Γ M B (typeRatioSubgroup Γ A g) y ∧ IsGeneric Γ M B (typeRatioSubgroup Γ A g) z ∧
        h = y * z⁻¹) ∧
      (∀ g' ∈ fixingOrbit Γ A g, IndepOver M (leastSupport Γ M g') A B → typeRatioSubgroup Γ B g' = typeRatioSubgroup Γ A g)

def ConnectedSubgroupDimStrictMono : Prop :=
  ∀ (κ : Type u) (Γ : Type v) [Group Γ] [MulAction Γ κ] (M : Matroid κ), IsHomogeneousMatroidAction Γ M →
  ∀ (G : Type w) [Group G] [MulDistribMulAction Γ G] (n : ℕ), HasBoundedRankSupport Γ M G n →
  ∀ H : Subgroup G, IsConnected Γ M H →
    (∀ H' : Subgroup G, IsConnected Γ M H' → H' ≤ H → infSupRelRank Γ M H' ≤ infSupRelRank Γ M H ∧
      (infSupRelRank Γ M H ≤ infSupRelRank Γ M H' → H' = H)) ∧
    (infSupRelRank Γ M H = 0 → H = ⊥) ∧ ((H : Set G).Finite → H = ⊥)

def SSupConnectedSubgroups : Prop :=
  ∀ (κ : Type u) (Γ : Type v) [Group Γ] [MulAction Γ κ] (M : Matroid κ), IsHomogeneousMatroidAction Γ M →
  ∀ (G : Type w) [Group G] [MulDistribMulAction Γ G] (n : ℕ), HasBoundedRankSupport Γ M G n →
  ∀ S : Set (Subgroup G), (∀ H ∈ S, IsConnected Γ M H) →
    IsConnected Γ M (sSup S) ∧ ∃ T ⊆ S, T.Finite ∧ sSup T = sSup S

def ConnectedSubgroupCommutatorPow : Prop :=
  ∀ (κ : Type u) (Γ : Type v) [Group Γ] [MulAction Γ κ] (M : Matroid κ), IsHomogeneousMatroidAction Γ M →
  ∀ (G : Type w) [Group G] [MulDistribMulAction Γ G] (n : ℕ), HasBoundedRankSupport Γ M G n →
  ∀ H : Subgroup G, IsConnected Γ M H →
    (∀ h' : G, IsConnected Γ M (Subgroup.closure {z | ∃ h ∈ H, z = ⁅h, h'⁆})) ∧
    (∀ H' : Subgroup G, IsConnected Γ M ⁅H, H'⁆) ∧
    ∀ p : ℕ, IsConnected Γ M (Subgroup.closure {z | ∃ h ∈ H, z = h ^ p} ⊔ ⁅H, H⁆)

def NilpotentOfSolvablePrimePowExponent : Prop :=
  ∀ (κ : Type u) (Γ : Type v) [Group Γ] [MulAction Γ κ] (M : Matroid κ), IsHomogeneousMatroidAction Γ M →
  ∀ (G : Type w) [Group G] [MulDistribMulAction Γ G] (n : ℕ), HasBoundedRankSupport Γ M G n →
  ∀ (p m : ℕ), p.Prime → ∀ H : Subgroup G, IsConnected Γ M H → Group.IsSolvable H →
    (∀ h ∈ H, h ^ p ^ m = 1) → Group.IsNilpotent H

def SphericallyComplete (F : Type*) [PseudoMetricSpace F] : Prop :=
  ∀ S : Set (F × ℝ), S.Nonempty →
    (∀ a ∈ S, ∀ b ∈ S, (Metric.closedBall a.1 a.2 ∩ Metric.closedBall b.1 b.2).Nonempty) →
    (⋂ a ∈ S, Metric.closedBall a.1 a.2).Nonempty

def SmallEmbeddingExtendsToRingEquiv : Prop :=
  ∀ (F : Type u) [NormedField F] [IsUltrametricDist F] [IsAlgClosed F], SphericallyComplete F →
  ∀ (L : Subfield F) (σ : L →+* F), (∀ x : L, x ≠ 0 → ‖σ x - x‖ < ‖(x : F)‖) →
    ∃ ρ : F ≃+* F, (∀ x : F, x ≠ 0 → ‖ρ x - x‖ < ‖x‖) ∧ ∀ x : L, ρ x = σ x

end Desingularization.AbsorbingWords

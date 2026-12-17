import Mathlib

open Set Pointwise
open scoped commutatorElement

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords

section
variable {κ : Type*} (Γ : Type*) [Group Γ] [MulAction Γ κ] (M : Matroid κ)

def IsIndepOver (C A B : Set κ) : Prop :=
  M.eRk (C ∪ A ∪ B) + M.eRk A = M.eRk (C ∪ A) + M.eRk (A ∪ B)

def IsFiniteRankFlat (A : Set κ) : Prop := M.IsFlat A ∧ M.IsRkFinite A

structure IsHomogeneousMatroidAction : Prop where
  ground : M.E = univ
  eRk_smul : ∀ (σ : Γ) (S : Set κ), M.eRk (σ • S) = M.eRk S
  closure_smul : ∀ (σ : Γ) (S : Set κ), M.closure (σ • S) = σ • M.closure S
  free : ∀ A B C : Set κ, M.IsRkFinite A → M.IsRkFinite B → M.IsRkFinite C →
    ∃ σ ∈ fixingSubgroup Γ A, IsIndepOver M (σ • C) A B
  stat : ∀ (A B C : Set κ) (σ : Γ), IsFiniteRankFlat M A → M.IsRkFinite B → M.IsRkFinite C →
    σ ∈ fixingSubgroup Γ A → IsIndepOver M C A B → IsIndepOver M (σ • C) A B →
    ∃ τ ∈ fixingSubgroup Γ (A ∪ B), ∀ x ∈ C, τ • x = σ • x
  canon : ∀ A B D C : Set κ, IsFiniteRankFlat M A → IsFiniteRankFlat M B → A ⊆ D → B ⊆ D → M.IsRkFinite D →
    M.IsRkFinite C → IsIndepOver M C A D → IsIndepOver M C B D → IsIndepOver M C (A ∩ B) D

variable {Y : Type*} [MulAction Γ Y]

def leastSupport (y : Y) : Set κ := ⋂₀ {A | IsFiniteRankFlat M A ∧ MulAction.Supports Γ A y}

noncomputable def relRank (A : Set κ) (y : Y) : ℕ∞ := M.eRk (leastSupport Γ M y ∪ A) - M.eRk A

def typeOrbit (A : Set κ) (y : Y) : Set Y := {x | ∃ σ ∈ fixingSubgroup Γ A, σ • y = x}

variable (Y) in
def HasBoundedSupport (n : ℕ) : Prop :=
  ∀ y : Y, ∃ A : Set κ, M.IsFlat A ∧ M.eRk A ≤ n ∧ MulAction.Supports Γ A y

variable {G : Type*} [Group G] [MulDistribMulAction Γ G]

def connectedSubgroup (A : Set κ) (g : G) : Subgroup G :=
  Subgroup.closure {z | ∃ x ∈ typeOrbit Γ A g, ∃ y ∈ typeOrbit Γ A g, z = x * y⁻¹}

def IsConnectedSubgroup (H : Subgroup G) : Prop := ∃ (A : Set κ) (g : G), IsFiniteRankFlat M A ∧ H = connectedSubgroup Γ A g

noncomputable def genericDim (H : Subgroup G) : ℕ∞ :=
  ⨅ (A : Set κ) (_ : IsFiniteRankFlat M A), ⨆ (h : G) (_ : h ∈ H), relRank Γ M A h

def IsGenericOver (A : Set κ) (H : Subgroup G) (x : G) : Prop := x ∈ H ∧ relRank Γ M A x = genericDim Γ M H

end

universe u v w

def AlgebraicMatroidIsHomogeneous : Prop :=
  ∀ (κ₀ : Type u) (κ : Type v) [Field κ₀] [Field κ] [Algebra κ₀ κ] [IsAlgClosed κ],
    ¬ (AlgebraicIndependent.matroid κ₀ κ).IsRkFinite univ →
    IsHomogeneousMatroidAction (κ ≃ₐ[κ₀] κ) (AlgebraicIndependent.matroid κ₀ κ)

def GenericsOfConnectedSubgroup : Prop :=
  ∀ (κ : Type u) (Γ : Type v) [Group Γ] [MulAction Γ κ] (M : Matroid κ), IsHomogeneousMatroidAction Γ M →
  ∀ (G : Type w) [Group G] [MulDistribMulAction Γ G] (n : ℕ), HasBoundedSupport Γ M G n →
  ∀ (A : Set κ) (g : G), IsFiniteRankFlat M A →
    genericDim Γ M (connectedSubgroup Γ A g) ≤ n ∧
    ∀ B : Set κ, IsFiniteRankFlat M B → A ⊆ B →
      (∃ x, IsGenericOver Γ M B (connectedSubgroup Γ A g) x) ∧
      (∀ h ∈ connectedSubgroup Γ A g, relRank Γ M B h ≤ genericDim Γ M (connectedSubgroup Γ A g)) ∧
      (∀ x y, IsGenericOver Γ M B (connectedSubgroup Γ A g) x → IsGenericOver Γ M B (connectedSubgroup Γ A g) y → y ∈ typeOrbit Γ B x) ∧
      (∀ x, IsGenericOver Γ M B (connectedSubgroup Γ A g) x → connectedSubgroup Γ B x = connectedSubgroup Γ A g) ∧
      (∀ h ∈ connectedSubgroup Γ A g, ∃ y z, IsGenericOver Γ M B (connectedSubgroup Γ A g) y ∧ IsGenericOver Γ M B (connectedSubgroup Γ A g) z ∧
        h = y * z⁻¹) ∧
      (∀ g' ∈ typeOrbit Γ A g, IsIndepOver M (leastSupport Γ M g') A B → connectedSubgroup Γ B g' = connectedSubgroup Γ A g)

def ConnectedSubgroupDimMonotone : Prop :=
  ∀ (κ : Type u) (Γ : Type v) [Group Γ] [MulAction Γ κ] (M : Matroid κ), IsHomogeneousMatroidAction Γ M →
  ∀ (G : Type w) [Group G] [MulDistribMulAction Γ G] (n : ℕ), HasBoundedSupport Γ M G n →
  ∀ H : Subgroup G, IsConnectedSubgroup Γ M H →
    (∀ H' : Subgroup G, IsConnectedSubgroup Γ M H' → H' ≤ H → genericDim Γ M H' ≤ genericDim Γ M H ∧
      (genericDim Γ M H ≤ genericDim Γ M H' → H' = H)) ∧
    (genericDim Γ M H = 0 → H = ⊥) ∧ ((H : Set G).Finite → H = ⊥)

def ConnectedSubgroupSupClosed : Prop :=
  ∀ (κ : Type u) (Γ : Type v) [Group Γ] [MulAction Γ κ] (M : Matroid κ), IsHomogeneousMatroidAction Γ M →
  ∀ (G : Type w) [Group G] [MulDistribMulAction Γ G] (n : ℕ), HasBoundedSupport Γ M G n →
  ∀ S : Set (Subgroup G), (∀ H ∈ S, IsConnectedSubgroup Γ M H) →
    IsConnectedSubgroup Γ M (sSup S) ∧ ∃ T ⊆ S, T.Finite ∧ sSup T = sSup S

def ConnectedSubgroupCommutatorClosed : Prop :=
  ∀ (κ : Type u) (Γ : Type v) [Group Γ] [MulAction Γ κ] (M : Matroid κ), IsHomogeneousMatroidAction Γ M →
  ∀ (G : Type w) [Group G] [MulDistribMulAction Γ G] (n : ℕ), HasBoundedSupport Γ M G n →
  ∀ H : Subgroup G, IsConnectedSubgroup Γ M H →
    (∀ h' : G, IsConnectedSubgroup Γ M (Subgroup.closure {z | ∃ h ∈ H, z = ⁅h, h'⁆})) ∧
    (∀ H' : Subgroup G, IsConnectedSubgroup Γ M ⁅H, H'⁆) ∧
    ∀ p : ℕ, IsConnectedSubgroup Γ M (Subgroup.closure {z | ∃ h ∈ H, z = h ^ p} ⊔ ⁅H, H⁆)

def SolvableConnectedTorsionIsNilpotent : Prop :=
  ∀ (κ : Type u) (Γ : Type v) [Group Γ] [MulAction Γ κ] (M : Matroid κ), IsHomogeneousMatroidAction Γ M →
  ∀ (G : Type w) [Group G] [MulDistribMulAction Γ G] (n : ℕ), HasBoundedSupport Γ M G n →
  ∀ (p m : ℕ), p.Prime → ∀ H : Subgroup G, IsConnectedSubgroup Γ M H → Group.IsSolvable H →
    (∀ h ∈ H, h ^ p ^ m = 1) → Group.IsNilpotent H

def SphericallyComplete (F : Type*) [PseudoMetricSpace F] : Prop :=
  ∀ S : Set (F × ℝ), S.Nonempty →
    (∀ a ∈ S, ∀ b ∈ S, (Metric.closedBall a.1 a.2 ∩ Metric.closedBall b.1 b.2).Nonempty) →
    (⋂ a ∈ S, Metric.closedBall a.1 a.2).Nonempty

def ExtendsNearIdentityEmbedding : Prop :=
  ∀ (F : Type u) [NormedField F] [IsUltrametricDist F] [IsAlgClosed F], SphericallyComplete F →
  ∀ (L : Subfield F) (σ : L →+* F), (∀ x : L, x ≠ 0 → ‖σ x - x‖ < ‖(x : F)‖) →
    ∃ ρ : F ≃+* F, (∀ x : F, x ≠ 0 → ‖ρ x - x‖ < ‖x‖) ∧ ∀ x : L, ρ x = σ x

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords

import Desingularization.HahnEmbedding.FiberGroupAction
import Desingularization.SemistableReduction.EquivariantFamilies.EquivariantSpecialization

open Set

namespace Desingularization.SemistableReduction.EquivariantActions.FiberGroupConjugation
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid

variable {k κ 𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} (S : Desingularization.AbsorbingWords.MoveSystem k κ 𝒜 Y Ξ I N n)

theorem exists_stabilizer_smul_eq_apply {y₀ : Y} {L' : IntermediateField k κ} (hL : S.L (S.xi y₀) ≤ L')
    (σ : κ ≃ₐ[L'] κ) : ∃ g : S.Stabilizer y₀, ∀ c, g • c = σ c := by
  obtain ⟨g, h1, h2⟩ := S.lift y₀ (σ.restrictScalars k) fun c hc => σ.commutes ⟨c, hL hc⟩
  exact ⟨Desingularization.AbsorbingWords.MoveSystem.Stabilizer.ofSmulEq S g h1, fun c => by rw [Desingularization.AbsorbingWords.MoveSystem.Stabilizer.smul_def, Desingularization.AbsorbingWords.MoveSystem.Stabilizer.val_ofSmulEq, h2]; rfl⟩

theorem smul_congr {y₀ : Y} {g g' : S.Stabilizer y₀} (hg : ∀ c : κ, g • c = g' • c) (γ : S.finiteRankSupportSubgroup y₀) :
    g • γ = g' • γ := by
  apply Desingularization.AbsorbingWords.MoveSystem.finiteRankSupportSubgroup.ext_of_apply_fiberBasePoint_eq S
  rw [Desingularization.AbsorbingWords.MoveSystem.finiteRankSupportSubgroup.smul_apply_fiberBasePoint, Desingularization.AbsorbingWords.MoveSystem.finiteRankSupportSubgroup.smul_apply_fiberBasePoint]
  obtain ⟨_, T, _, hT⟩ := γ.2
  have h1 := hT (g'⁻¹ * g) (fun c _ => by rw [mul_smul, hg, inv_smul_smul]) (S.fiberBasePoint y₀)
  rw [Desingularization.AbsorbingWords.MoveSystem.smul_fiberBasePoint] at h1
  conv_rhs => rw [h1]
  rw [mul_smul, smul_inv_smul]

def FiberGroupWithAutAction (y₀ : Y) (L' : IntermediateField k κ) (_ : S.L (S.xi y₀) ≤ L') : Type _ := S.finiteRankSupportSubgroup y₀

variable {S}

instance instGroupFiberGroupWithAutAction {y₀ : Y} {L' : IntermediateField k κ} {hL : S.L (S.xi y₀) ≤ L'} :
    Group (FiberGroupWithAutAction S y₀ L' hL) :=
  inferInstanceAs (Group (S.finiteRankSupportSubgroup y₀))

noncomputable def liftToStabilizer {y₀ : Y} {L' : IntermediateField k κ} (hL : S.L (S.xi y₀) ≤ L')
    (σ : κ ≃ₐ[L'] κ) : S.Stabilizer y₀ := Classical.choose (exists_stabilizer_smul_eq_apply S hL σ)

theorem liftStabilizer_smul {y₀ : Y} {L' : IntermediateField k κ} (hL : S.L (S.xi y₀) ≤ L')
    (σ : κ ≃ₐ[L'] κ) (c : κ) : liftToStabilizer hL σ • c = σ c := Classical.choose_spec (exists_stabilizer_smul_eq_apply S hL σ) c

def toFiberGroupWithAut {y₀ : Y} {L' : IntermediateField k κ} (hL : S.L (S.xi y₀) ≤ L') (γ : S.finiteRankSupportSubgroup y₀) :
    FiberGroupWithAutAction S y₀ L' hL := γ

def ofFiberGroupWithAut {y₀ : Y} {L' : IntermediateField k κ} {hL : S.L (S.xi y₀) ≤ L'} (γ : FiberGroupWithAutAction S y₀ L' hL) :
    S.finiteRankSupportSubgroup y₀ := γ

@[simp] theorem toFiniteRankSupportSubgroup_ofFiniteRankSupportSubgroup {y₀ : Y} {L' : IntermediateField k κ} (hL : S.L (S.xi y₀) ≤ L')
    (γ : S.finiteRankSupportSubgroup y₀) : ofFiberGroupWithAut (toFiberGroupWithAut hL γ) = γ := rfl

theorem toFiniteRankSupportSubgroup_mul {y₀ : Y} {L' : IntermediateField k κ} {hL : S.L (S.xi y₀) ≤ L'}
    (a b : FiberGroupWithAutAction S y₀ L' hL) : ofFiberGroupWithAut (a * b) = ofFiberGroupWithAut a * ofFiberGroupWithAut b := rfl

theorem toFiniteRankSupportSubgroup_one {y₀ : Y} {L' : IntermediateField k κ} {hL : S.L (S.xi y₀) ≤ L'} :
    ofFiberGroupWithAut (1 : FiberGroupWithAutAction S y₀ L' hL) = 1 := rfl

theorem toFiniteRankSupportSubgroup_injective {y₀ : Y} {L' : IntermediateField k κ} {hL : S.L (S.xi y₀) ≤ L'} :
    Function.Injective (ofFiberGroupWithAut (hL := hL)) := fun _ _ e => e

noncomputable instance instMulDistribMulActionAlgEquivFiberGroupWithAutAction
    {y₀ : Y} {L' : IntermediateField k κ} {hL : S.L (S.xi y₀) ≤ L'} :
    MulDistribMulAction (κ ≃ₐ[L'] κ) (FiberGroupWithAutAction S y₀ L' hL) where
  smul σ γ := toFiberGroupWithAut hL (liftToStabilizer hL σ • ofFiberGroupWithAut γ)
  one_smul γ := (smul_congr S (g' := 1) (fun c => by rw [liftStabilizer_smul, one_smul]; rfl)
    (ofFiberGroupWithAut γ)).trans (one_smul _ _)
  mul_smul σ τ γ := (smul_congr S (g' := liftToStabilizer hL σ * liftToStabilizer hL τ)
    (fun c => by rw [liftStabilizer_smul, mul_smul, liftStabilizer_smul, liftStabilizer_smul]; rfl)
    (ofFiberGroupWithAut γ)).trans (mul_smul _ _ _)
  smul_mul σ a b := smul_mul' (liftToStabilizer hL σ) (ofFiberGroupWithAut a) (ofFiberGroupWithAut b)
  smul_one σ := (smul_one (liftToStabilizer hL σ) : liftToStabilizer hL σ • (1 : S.finiteRankSupportSubgroup y₀) = 1)

theorem toFiniteRankSupportSubgroup_smul {y₀ : Y} {L' : IntermediateField k κ} {hL : S.L (S.xi y₀) ≤ L'}
    (σ : κ ≃ₐ[L'] κ) (γ : FiberGroupWithAutAction S y₀ L' hL) (g : S.Stabilizer y₀) (hg : ∀ c, g • c = σ c) :
    ofFiberGroupWithAut (σ • γ) = g • ofFiberGroupWithAut γ :=
  smul_congr S (g := liftToStabilizer hL σ) (g' := g) (fun c => by rw [liftStabilizer_smul, hg]) _

theorem hasBoundedRankSupport_of_stabilizer (y₀ : Y) :
    Desingularization.AbsorbingWords.HasBoundedRankSupport (κ ≃ₐ[S.L (S.xi y₀)] κ) (AlgebraicIndependent.matroid (S.L (S.xi y₀)) κ)
      (FiberGroupWithAutAction S y₀ (S.L (S.xi y₀)) le_rfl) n := by
  intro γ
  obtain ⟨A, h1, h2, h3⟩ := S.hasBoundedRankSupport_finiteRankSupportSubgroup y₀ γ
  refine ⟨A, h1, h2, fun σ hσ => toFiniteRankSupportSubgroup_injective ?_⟩
  rw [toFiniteRankSupportSubgroup_smul σ γ (liftToStabilizer le_rfl σ) (liftStabilizer_smul le_rfl σ)]
  exact h3 (liftToStabilizer le_rfl σ) (by intro a ha; rw [liftStabilizer_smul]; exact hσ ha)

end Desingularization.SemistableReduction.EquivariantActions.FiberGroupConjugation

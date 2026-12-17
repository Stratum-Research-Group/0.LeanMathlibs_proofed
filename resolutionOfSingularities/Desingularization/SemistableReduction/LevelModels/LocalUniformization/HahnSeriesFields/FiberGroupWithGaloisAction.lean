import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.FiberGroupAction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.EquivariantExtensionExistence

open Set

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.FiberGroup
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid

variable {k κ 𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} (S : MoveSystem k κ 𝒜 Y Ξ I N n)

theorem exists_stabilizer_smul_eq {y₀ : Y} {L' : IntermediateField k κ} (hL : S.L (S.xi y₀) ≤ L')
    (σ : κ ≃ₐ[L'] κ) : ∃ g : S.Stabilizer y₀, ∀ c, g • c = σ c := by
  obtain ⟨g, h1, h2⟩ := S.lift y₀ (σ.restrictScalars k) fun c hc => σ.commutes ⟨c, hL hc⟩
  exact ⟨MoveSystem.Stabilizer.mk S g h1, fun c => by rw [MoveSystem.Stabilizer.smul_def, MoveSystem.Stabilizer.val_mk, h2]; rfl⟩

theorem smul_congr {y₀ : Y} {g g' : S.Stabilizer y₀} (hg : ∀ c : κ, g • c = g' • c) (γ : S.finiteRankSupportSubgroup y₀) :
    g • γ = g' • γ := by
  apply MoveSystem.finiteRankSupportSubgroup.ext_basePoint S
  rw [MoveSystem.finiteRankSupportSubgroup.smul_apply_basePoint, MoveSystem.finiteRankSupportSubgroup.smul_apply_basePoint]
  obtain ⟨_, T, _, hT⟩ := γ.2
  have h1 := hT (g'⁻¹ * g) (fun c _ => by rw [mul_smul, hg, inv_smul_smul]) (S.basePoint y₀)
  rw [MoveSystem.smul_basePoint] at h1
  conv_rhs => rw [h1]
  rw [mul_smul, smul_inv_smul]

def FiberGroupWithGaloisAction (y₀ : Y) (L' : IntermediateField k κ) (_ : S.L (S.xi y₀) ≤ L') : Type _ := S.finiteRankSupportSubgroup y₀

variable {S}

instance instGroupFiberGroupWithGaloisAction {y₀ : Y} {L' : IntermediateField k κ} {hL : S.L (S.xi y₀) ≤ L'} :
    Group (FiberGroupWithGaloisAction S y₀ L' hL) :=
  inferInstanceAs (Group (S.finiteRankSupportSubgroup y₀))

noncomputable def liftToStabilizer {y₀ : Y} {L' : IntermediateField k κ} (hL : S.L (S.xi y₀) ≤ L')
    (σ : κ ≃ₐ[L'] κ) : S.Stabilizer y₀ := Classical.choose (exists_stabilizer_smul_eq S hL σ)

theorem liftToStabilizer_smul {y₀ : Y} {L' : IntermediateField k κ} (hL : S.L (S.xi y₀) ≤ L')
    (σ : κ ≃ₐ[L'] κ) (c : κ) : liftToStabilizer hL σ • c = σ c := Classical.choose_spec (exists_stabilizer_smul_eq S hL σ) c

def toFiberGroupWithGaloisAction {y₀ : Y} {L' : IntermediateField k κ} (hL : S.L (S.xi y₀) ≤ L') (γ : S.finiteRankSupportSubgroup y₀) :
    FiberGroupWithGaloisAction S y₀ L' hL := γ

def ofFiberGroupWithGaloisAction {y₀ : Y} {L' : IntermediateField k κ} {hL : S.L (S.xi y₀) ≤ L'} (γ : FiberGroupWithGaloisAction S y₀ L' hL) :
    S.finiteRankSupportSubgroup y₀ := γ

@[simp] theorem ofFiberGroupWithGaloisAction_toFiberGroupWithGaloisAction {y₀ : Y} {L' : IntermediateField k κ} (hL : S.L (S.xi y₀) ≤ L')
    (γ : S.finiteRankSupportSubgroup y₀) : ofFiberGroupWithGaloisAction (toFiberGroupWithGaloisAction hL γ) = γ := rfl

theorem ofFiberGroupWithGaloisAction_mul {y₀ : Y} {L' : IntermediateField k κ} {hL : S.L (S.xi y₀) ≤ L'}
    (a b : FiberGroupWithGaloisAction S y₀ L' hL) : ofFiberGroupWithGaloisAction (a * b) = ofFiberGroupWithGaloisAction a * ofFiberGroupWithGaloisAction b := rfl

theorem ofFiberGroupWithGaloisAction_one {y₀ : Y} {L' : IntermediateField k κ} {hL : S.L (S.xi y₀) ≤ L'} :
    ofFiberGroupWithGaloisAction (1 : FiberGroupWithGaloisAction S y₀ L' hL) = 1 := rfl

theorem ofFiberGroupWithGaloisAction_injective {y₀ : Y} {L' : IntermediateField k κ} {hL : S.L (S.xi y₀) ≤ L'} :
    Function.Injective (ofFiberGroupWithGaloisAction (hL := hL)) := fun _ _ e => e

noncomputable instance instMulDistribMulActionAlgEquivFiberGroupWithGaloisAction
    {y₀ : Y} {L' : IntermediateField k κ} {hL : S.L (S.xi y₀) ≤ L'} :
    MulDistribMulAction (κ ≃ₐ[L'] κ) (FiberGroupWithGaloisAction S y₀ L' hL) where
  smul σ γ := toFiberGroupWithGaloisAction hL (liftToStabilizer hL σ • ofFiberGroupWithGaloisAction γ)
  one_smul γ := (smul_congr S (g' := 1) (fun c => by rw [liftToStabilizer_smul, one_smul]; rfl)
    (ofFiberGroupWithGaloisAction γ)).trans (one_smul _ _)
  mul_smul σ τ γ := (smul_congr S (g' := liftToStabilizer hL σ * liftToStabilizer hL τ)
    (fun c => by rw [liftToStabilizer_smul, mul_smul, liftToStabilizer_smul, liftToStabilizer_smul]; rfl)
    (ofFiberGroupWithGaloisAction γ)).trans (mul_smul _ _ _)
  smul_mul σ a b := smul_mul' (liftToStabilizer hL σ) (ofFiberGroupWithGaloisAction a) (ofFiberGroupWithGaloisAction b)
  smul_one σ := (smul_one (liftToStabilizer hL σ) : liftToStabilizer hL σ • (1 : S.finiteRankSupportSubgroup y₀) = 1)

theorem ofFiberGroupWithGaloisAction_smul {y₀ : Y} {L' : IntermediateField k κ} {hL : S.L (S.xi y₀) ≤ L'}
    (σ : κ ≃ₐ[L'] κ) (γ : FiberGroupWithGaloisAction S y₀ L' hL) (g : S.Stabilizer y₀) (hg : ∀ c, g • c = σ c) :
    ofFiberGroupWithGaloisAction (σ • γ) = g • ofFiberGroupWithGaloisAction γ :=
  smul_congr S (g := liftToStabilizer hL σ) (g' := g) (fun c => by rw [liftToStabilizer_smul, hg]) _

theorem hasBoundedSupport_fiberGroupWithGaloisAction (y₀ : Y) :
    HasBoundedSupport (κ ≃ₐ[S.L (S.xi y₀)] κ) (AlgebraicIndependent.matroid (S.L (S.xi y₀)) κ)
      (FiberGroupWithGaloisAction S y₀ (S.L (S.xi y₀)) le_rfl) n := by
  intro γ
  obtain ⟨A, h1, h2, h3⟩ := S.hasBoundedSupport_finiteRankSupportSubgroup y₀ γ
  refine ⟨A, h1, h2, fun σ hσ => ofFiberGroupWithGaloisAction_injective ?_⟩
  rw [ofFiberGroupWithGaloisAction_smul σ γ (liftToStabilizer le_rfl σ) (liftToStabilizer_smul le_rfl σ)]
  exact h3 (liftToStabilizer le_rfl σ) (by intro a ha; rw [liftToStabilizer_smul]; exact hσ ha)

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.FiberGroup

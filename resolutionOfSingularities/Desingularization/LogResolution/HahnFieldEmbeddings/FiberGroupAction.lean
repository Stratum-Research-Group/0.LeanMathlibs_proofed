import Desingularization.HahnEmbedding.FiberGroupAction
import Desingularization.LogResolution.HahnFieldEmbeddings.WordExtension
open Set

namespace Desingularization.LogResolution.AdditiveWords.FiberGroupWords
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid

variable {k κ 𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} (S : Desingularization.AbsorbingWords.MoveSystem k κ 𝒜 Y Ξ I N n)

theorem exists_stabilizer_smul_eq {y₀ : Y} {L' : IntermediateField k κ} (hL : S.L (S.xi y₀) ≤ L')
    (σ : κ ≃ₐ[L'] κ) : ∃ g : S.Stabilizer y₀, ∀ c, g • c = σ c := by
  obtain ⟨g, h1, h2⟩ := S.lift y₀ (σ.restrictScalars k) fun c hc => σ.commutes ⟨c, hL hc⟩
  exact ⟨Desingularization.AbsorbingWords.MoveSystem.Stabilizer.ofSmulEq S g h1, fun c => by rw [Desingularization.AbsorbingWords.MoveSystem.Stabilizer.smul_def, Desingularization.AbsorbingWords.MoveSystem.Stabilizer.val_ofSmulEq, h2]; rfl⟩

theorem smul_finiteRankSupportSubgroup_congr {y₀ : Y} {g g' : S.Stabilizer y₀} (hg : ∀ c : κ, g • c = g' • c) (γ : S.finiteRankSupportSubgroup y₀) :
    g • γ = g' • γ := by
  apply Desingularization.AbsorbingWords.MoveSystem.finiteRankSupportSubgroup.ext_of_apply_fiberBasePoint_eq S
  rw [Desingularization.AbsorbingWords.MoveSystem.finiteRankSupportSubgroup.smul_apply_fiberBasePoint, Desingularization.AbsorbingWords.MoveSystem.finiteRankSupportSubgroup.smul_apply_fiberBasePoint]
  obtain ⟨_, T, _, hT⟩ := γ.2
  have h1 := hT (g'⁻¹ * g) (fun c _ => by rw [mul_smul, hg, inv_smul_smul]) (S.fiberBasePoint y₀)
  rw [Desingularization.AbsorbingWords.MoveSystem.smul_fiberBasePoint] at h1
  conv_rhs => rw [h1]
  rw [mul_smul, smul_inv_smul]

def FiberGroupOver (y₀ : Y) (L' : IntermediateField k κ) (_ : S.L (S.xi y₀) ≤ L') : Type _ := S.finiteRankSupportSubgroup y₀

variable {S}

instance instGroupFiberGroupOver {y₀ : Y} {L' : IntermediateField k κ} {hL : S.L (S.xi y₀) ≤ L'} :
    Group (FiberGroupOver S y₀ L' hL) :=
  inferInstanceAs (Group (S.finiteRankSupportSubgroup y₀))

noncomputable def stabilizerLift {y₀ : Y} {L' : IntermediateField k κ} (hL : S.L (S.xi y₀) ≤ L')
    (σ : κ ≃ₐ[L'] κ) : S.Stabilizer y₀ := Classical.choose (exists_stabilizer_smul_eq S hL σ)

theorem stabilizerLift_smul {y₀ : Y} {L' : IntermediateField k κ} (hL : S.L (S.xi y₀) ≤ L')
    (σ : κ ≃ₐ[L'] κ) (c : κ) : stabilizerLift hL σ • c = σ c := Classical.choose_spec (exists_stabilizer_smul_eq S hL σ) c

def toFiberGroupOver {y₀ : Y} {L' : IntermediateField k κ} (hL : S.L (S.xi y₀) ≤ L') (γ : S.finiteRankSupportSubgroup y₀) :
    FiberGroupOver S y₀ L' hL := γ

def ofFiberGroupOver {y₀ : Y} {L' : IntermediateField k κ} {hL : S.L (S.xi y₀) ≤ L'} (γ : FiberGroupOver S y₀ L' hL) :
    S.finiteRankSupportSubgroup y₀ := γ

@[simp] theorem ofFiberGroupOver_toFiberGroupOver {y₀ : Y} {L' : IntermediateField k κ} (hL : S.L (S.xi y₀) ≤ L')
    (γ : S.finiteRankSupportSubgroup y₀) : ofFiberGroupOver (toFiberGroupOver hL γ) = γ := rfl

theorem ofFiberGroupOver_mul {y₀ : Y} {L' : IntermediateField k κ} {hL : S.L (S.xi y₀) ≤ L'}
    (a b : FiberGroupOver S y₀ L' hL) : ofFiberGroupOver (a * b) = ofFiberGroupOver a * ofFiberGroupOver b := rfl

theorem ofFiberGroupOver_one {y₀ : Y} {L' : IntermediateField k κ} {hL : S.L (S.xi y₀) ≤ L'} :
    ofFiberGroupOver (1 : FiberGroupOver S y₀ L' hL) = 1 := rfl

theorem ofFiberGroupOver_injective {y₀ : Y} {L' : IntermediateField k κ} {hL : S.L (S.xi y₀) ≤ L'} :
    Function.Injective (ofFiberGroupOver (hL := hL)) := fun _ _ e => e

noncomputable instance instMulDistribMulActionAlgEquivFiberGroupOver
    {y₀ : Y} {L' : IntermediateField k κ} {hL : S.L (S.xi y₀) ≤ L'} :
    MulDistribMulAction (κ ≃ₐ[L'] κ) (FiberGroupOver S y₀ L' hL) where
  smul σ γ := toFiberGroupOver hL (stabilizerLift hL σ • ofFiberGroupOver γ)
  one_smul γ := (smul_finiteRankSupportSubgroup_congr S (g' := 1) (fun c => by rw [stabilizerLift_smul, one_smul]; rfl)
    (ofFiberGroupOver γ)).trans (one_smul _ _)
  mul_smul σ τ γ := (smul_finiteRankSupportSubgroup_congr S (g' := stabilizerLift hL σ * stabilizerLift hL τ)
    (fun c => by rw [stabilizerLift_smul, mul_smul, stabilizerLift_smul, stabilizerLift_smul]; rfl)
    (ofFiberGroupOver γ)).trans (mul_smul _ _ _)
  smul_mul σ a b := smul_mul' (stabilizerLift hL σ) (ofFiberGroupOver a) (ofFiberGroupOver b)
  smul_one σ := (smul_one (stabilizerLift hL σ) : stabilizerLift hL σ • (1 : S.finiteRankSupportSubgroup y₀) = 1)

theorem ofFiberGroupOver_smul_of_smul_eq {y₀ : Y} {L' : IntermediateField k κ} {hL : S.L (S.xi y₀) ≤ L'}
    (σ : κ ≃ₐ[L'] κ) (γ : FiberGroupOver S y₀ L' hL) (g : S.Stabilizer y₀) (hg : ∀ c, g • c = σ c) :
    ofFiberGroupOver (σ • γ) = g • ofFiberGroupOver γ :=
  smul_finiteRankSupportSubgroup_congr S (g := stabilizerLift hL σ) (g' := g) (fun c => by rw [stabilizerLift_smul, hg]) _

theorem hasBoundedRankSupport_fiberGroupOver (y₀ : Y) :
    Desingularization.AbsorbingWords.HasBoundedRankSupport (κ ≃ₐ[S.L (S.xi y₀)] κ) (AlgebraicIndependent.matroid (S.L (S.xi y₀)) κ)
      (FiberGroupOver S y₀ (S.L (S.xi y₀)) le_rfl) n := by
  intro γ
  obtain ⟨A, h1, h2, h3⟩ := S.hasBoundedRankSupport_finiteRankSupportSubgroup y₀ γ
  refine ⟨A, h1, h2, fun σ hσ => ofFiberGroupOver_injective ?_⟩
  rw [ofFiberGroupOver_smul_of_smul_eq σ γ (stabilizerLift le_rfl σ) (stabilizerLift_smul le_rfl σ)]
  exact h3 (stabilizerLift le_rfl σ) (by intro a ha; rw [stabilizerLift_smul]; exact hσ ha)

end Desingularization.LogResolution.AdditiveWords.FiberGroupWords

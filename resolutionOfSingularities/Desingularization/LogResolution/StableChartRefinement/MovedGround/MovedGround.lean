import Desingularization.LogResolution.StableChartRefinement.BaseFieldImage
import Desingularization.LogResolution.StableChartRefinement.PushforwardHypotheses
import Desingularization.LogResolution.StableChartRefinement.PushedBallLemmaSetup
import Desingularization.LogResolution.StableChartRefinement.ChartTower
import Desingularization.LogResolution.HahnFieldEmbeddings.LargeHahnField
open IntermediateField
universe u
namespace Desingularization.LogResolution.PushedBall.PushedHenselization.MovedGround
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.PushedFamilies

theorem movedGround_comp_inclusion {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω] {κ : Subfield Ω}
    {K L : IntermediateField k Ω} (hle : K ≤ L) (hK : ∀ c ∈ κ, c ∈ K) (Q : L →ₐ[k] Ω) :
    movedGround κ Q = movedGround κ (Q.comp (IntermediateField.inclusion hle)) := by
  ext z
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨c, hK _ hc⟩, hc, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨IntermediateField.inclusion hle c, hc, rfl⟩

section
variable {k κ : Type u} [Field k] [Desingularization.LogResolution.IsPerfectPrimeField k] [Field κ] [Algebra k κ] [IsAlgClosed κ] {p : ℕ} [Fact p.Prime]
  [CharP k p]
variable {κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)}
variable {K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {j : ℕ} {T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ} {N n nA : ℕ}
  {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {FF : Fin n → AutomorphismFamily κg (adjoinTuple K₀ T) a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T)) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1} {X : ChartTower p (adjoinTuple K₀ T) a FF ℓA}

theorem movedGround_embedding_eq_comp_inclusion (Y : PushedValuation X) (hKess : IsSmallFiniteTypeOverGround κg (adjoinTuple K₀ T)) :
    movedGround κg Y.Q = movedGround κg (Y.Q.comp (IntermediateField.inclusion (le_sup_left : adjoinTuple K₀ T ≤ adjoinTuple (adjoinTuple K₀ T) ![Y.u]))) :=
  movedGround_comp_inclusion _ hKess.mem_of_mem_ground Y.Q

theorem isSmallFiniteTypeOverGround_baseFieldImage (hw : ∀ c : k, c ≠ 0 → ‖algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c‖ = 1) (Y : PushedValuation X) (hKess : IsSmallFiniteTypeOverGround κg (adjoinTuple K₀ T))
    (hV : IsValuedFunctionFieldOverGround Y.pushedGround Y.Q.fieldRange) : IsSmallFiniteTypeOverGround Y.pushedGround (ThetaPush.baseFieldImage Y) := by
  have hgm := movedGround_embedding_eq_comp_inclusion Y hKess
  have h1 := hKess.fieldRange hw (Y.Q.comp (IntermediateField.inclusion (le_sup_left : adjoinTuple K₀ T ≤ adjoinTuple (adjoinTuple K₀ T) ![Y.u])))
    (fun c hc => hV.1.norm_le_one _ (by rw [PushedValuation.pushedGround, hgm]; exact ⟨c, hc, rfl⟩))
  rw [PushedValuation.pushedGround, hgm]
  exact h1

end
end Desingularization.LogResolution.PushedBall.PushedHenselization.MovedGround

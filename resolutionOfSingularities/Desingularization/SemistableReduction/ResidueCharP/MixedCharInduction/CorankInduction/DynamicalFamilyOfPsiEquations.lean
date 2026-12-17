import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FamilyPropertyOfSolvability
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.IdentityDiskConjugation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.DynamicalFamily
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PsiEquations
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.IsometricConjugation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.StabilityHypotheses
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ToricRefinementStable
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallForm
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability
namespace DynamicalFamily
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation hiding FamilyPreservesGenericPoints FamilyProperty FamilySolvesProperty familyProperty_of_familySolvesProperty
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem existsDynamicalFamily_of_familySolvesPsiEquations (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω)) (hS : FamilySolvesPsiEquations (X := X) (Y := Y))
    (hE : FamilyPreservesFirstPointsAndBalls (X := X) (Y := Y)) : ExistsDynamicalFamily (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH t ht g hG
  obtain ⟨hLev, hΘ, -, hCl, hE0, hE1, -, hb1, hsm, -, -, -, -, -, hGa, -⟩ := id hH
  obtain ⟨hs1, hs2⟩ := hS Z D J R₀ A₀ hH t ht g hG
  obtain ⟨he1, hgs⟩ := hE Z D J R₀ A₀ hH t ht g hG
  let F : CompatibleFamily D :=
    { φ := familyPoint Z true t
      φi := familyPoint Z false t
      φ_lev := ?_
      φi_φ := ?_
      Psi := fun Q s s' => X.Psi t Q.1 s s'
      close := ?_
      φ_E0 := ?_
      φ_E1 := ?_
      gsφ := ?_
      solve := hs1
      solve_inv := hs2 }
  refine ⟨F, rfl, rfl⟩
  · intro l hl Q hQ
    rw [hLev] at hQ ⊢
    exact ⟨⟨(X.m_lev l hl Q.1 hQ.1).2.1 true t, hQ.2⟩, ⟨(X.m_lev l hl Q.1 hQ.1).2.1 false t, hQ.2⟩⟩
  · intro Q hQ
    rw [hLev] at hQ
    exact ⟨Prod.ext ((X.m_inv Q.1 hQ.1 true).2 t) rfl, Prod.ext ((X.m_inv Q.1 hQ.1 false).2 t) rfl⟩
  · intro Q hQ s hs s' hs' hψ
    rw [hLev] at hQ
    rw [hCl, hΘ]
    exact ⟨X.close_φ Q.1 hQ.1 t s s' ((hsm s).mp hs) ((hsm s').mp hs') hψ, rfl⟩
  · intro P hP
    have hl : P ∈ D.Lev 6 := D.E0_lev P hP
    rw [hLev] at hl
    rw [hE0] at hP ⊢
    exact isConjugateOfIdentity_familyPoint hP1 hLF Z hGa t g hG P hP hl.1
  · intro Q hQ
    rw [hE1] at hQ ⊢
    exact he1 Q hQ
  · intro Q Q' hQ hQQ
    rw [hE1] at hQ
    rw [hb1] at hQQ ⊢
    exact hgs Q Q' hQ hQQ

end DynamicalFamily
end BallForm
end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation

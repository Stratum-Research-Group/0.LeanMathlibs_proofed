import Desingularization.LogResolution.StableChartRefinement.AdditiveSystemCharacters
import Desingularization.LogResolution.AdjoinedVariables.LetterPairsAndTowers
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords
namespace DominatingCharts

variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
variable {κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)}

theorem exists_shiftLetterData_of_existsInverseAdditiveLetterPair (hT : ExistsInverseAdditiveLetterPair.{u}) [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed κ] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hinf : Cardinal.aleph0 < Cardinal.mk κ)
    (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hV : IsValuedFunctionFieldOverGround κg K) (hF : IsFull (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) {N : ℕ} (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
    (ha : IsGaussTuple (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K.val a 1) {n : ℕ} (FF : Fin n → AutomorphismFamily κg K a) (hG : ∀ t, (FF t).HasGroupLaw)
    (t₀ : Fin n) (j₀ : Fin N) (sd : EntireAdditiveFamilyData (FF t₀) j₀) (ω : K)
    (hω : ∀ g : Polynomial k, g ≠ 0 → ‖((Polynomial.aeval ω g : K) : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ = 1)
    (hωs : ∀ t, (FF t).IsSemiInvariant ω) (hωf : (FF t₀).g ω = ω) :
    ∃ (e : ℕ) (Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) e), Nonempty (ShiftLetterData k (Desingularization.AbsorbingWords.RealHahnSeries κ) p K a FF Θ Θi) ∧
      ∀ f : K, (∀ t, (FF t).IsSemiInvariant f) → (FF t₀).g f = f → ∀ P s, PreservesValuation (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) P → (∀ i, ‖s i‖ ≤ 1) →
        Θ.act P s f = P f ∧ Θi.act P s f = P f := by
  obtain ⟨e, Θ, Θi, he, hgr, hg, hgi, hinv, -, hcont, hadd, hnn, hcomm, hfix, D, hψ⟩ :=
    hT k κ p hinf κg K hV hF N a ha n FF hG t₀ j₀ sd ω hω hωs hωf
  choose ψ hψ using hψ
  refine ⟨e, Θ, Θi, ⟨?_⟩, hfix⟩
  exact
    { e_pos := he
      grΘ := hgr
      gr := ⟨hg, hgi⟩
      inv := fun P s hP hs => hinv P s (fun f => hP f) hs
      cont := hcont
      add := hadd
      notNull := hnn
      comm := hcomm
      D := D
      ψ := ψ
      ψ_mem := fun t => (hψ t).1
      ψ_deg := fun t => (hψ t).2.1
      ψ_lead := fun t => ⟨(hψ t).2.2.1, (hψ t).2.2.2.1⟩
      ψ_near := fun t z hz hl Q₁ Q₂ h1 h2 =>
        (hψ t).2.2.2.2 z hz (fun l => by rw [← additiveSystemValue_eq_characterEval]; exact hl l) Q₁ Q₂ h1 h2 }

end DominatingCharts
end Desingularization.LogResolution.PushedBall

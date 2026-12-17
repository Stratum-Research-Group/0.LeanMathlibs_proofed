import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ThetaCompatibility
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.WordEvaluationProperty
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TowerEvaluationAtZeroOfLE
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartTowerInducingWords
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart
namespace TowerData
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExtensionTransfer Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → ParameterFamily K a}
  {nA : ℕ} {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e} {p : ℕ}

theorem length_exactPairLeft_le_four (r : Fin (2 + n + n)) : (exactPairLeft n nA e r).length ≤ 4 := by
  induction r using Fin.addCases with
  | left r =>
    induction r using Fin.addCases with
    | left r => simp only [exactPairLeft, Fin.append_left]; fin_cases r <;> simp
    | right t => simp [exactPairLeft]
  | right t => simp [exactPairLeft]

theorem length_exactPairRight_le_four (r : Fin (2 + n + n)) : (exactPairRight n nA e r).length ≤ 4 := by simp [exactPairRight]

theorem length_nearPairLeft_le_four (r : Fin (1 + n + n + nA)) : (nearPairLeft n nA e r).length ≤ 4 := by
  induction r using Fin.addCases with
  | left r =>
    induction r using Fin.addCases with
    | left r =>
      induction r using Fin.addCases with
      | left r => simp only [nearPairLeft, Fin.append_left]; fin_cases r; simp
      | right t => simp [nearPairLeft]
    | right t => simp [nearPairLeft]
  | right t => simp [nearPairLeft]

theorem length_nearPairRight_le_four (r : Fin (1 + n + n + nA)) : (nearPairRight n nA e r).length ≤ 4 := by
  induction r using Fin.addCases with
  | left r =>
    induction r using Fin.addCases with
    | left r =>
      induction r using Fin.addCases with
      | left r => simp only [nearPairRight, Fin.append_left]; fin_cases r; simp
      | right t => simp [nearPairRight]
    | right t => simp [nearPairRight]
  | right t => simp [nearPairRight]

noncomputable def words (TH : ThetaPushProperties k Ω p K a FF Θ Θi) (Lt : AdjoinedLetters K a FF ℓA Θ Θi) (hq : 0 < p ^ TH.D)
    (hE : ∀ r (P : adjoinParams K a →ₐ[k] Ω) z, IsIsometricPoint (adjoinValuation K a) P → (∀ m, ‖z m‖ ≤ 1) →
      evalWord (fun i s Q => (letters Lt i).act Q s) (exactPairLeft n nA e r) z P =
        evalWord (fun i s Q => (letters Lt i).act Q s) (exactPairRight n nA e r) z P)
    (hLo : ∀ r l, ∀ d ∈ (nearLowerTerms (nA := nA) TH r l).support, d.degree < p ^ TH.D ∧
      ((nearLowerTerms (nA := nA) TH r l).coeff d).totalDegree + d.degree ≤ p ^ TH.D)
    (θ : ℝ≥0) (hθ : θ < 1) (z₀ : Fin (e + e) → Ω) (hz₀ : IsGaussPoint (restrictPoint (adjoinParams K a).val (adjoinValuation K a).integer) z₀)
    (hN : ∀ r (z' : Fin e → Ω), (∀ l, z' l ^ (p ^ TH.D) +
        eval₂ (evalPoint (restrictPoint (adjoinParams K a).val (adjoinValuation K a).integer) z₀) z' (nearLowerTerms (nA := nA) TH r l) = 0) → ∀ f,
      ‖evalWord (fun i s Q => (letters Lt i).act Q s) (nearPairLeft n nA e r) (Fin.append z₀ z') (adjoinParams K a).val f -
        evalWord (fun i s Q => (letters Lt i).act Q s) (nearPairRight n nA e r) (Fin.append z₀ z') (adjoinParams K a).val f‖₊ ≤ θ * adjoinValuation K a f) :
    WordRelationSystem k (adjoinValuation K a) Ω (numLetters n nA) e (e + e) e 4 where
  ℓ := letters Lt
  ne := 2 + n + n
  E₁ := exactPairLeft n nA e
  E₂ := exactPairRight n nA e
  E_len r := ⟨length_exactPairLeft_le_four r, length_exactPairRight_le_four r⟩
  E_eq := hE
  nr := 1 + n + n + nA
  N₁ := nearPairLeft n nA e
  N₂ := nearPairRight n nA e
  N_len r := ⟨length_nearPairLeft_le_four r, length_nearPairRight_le_four r⟩
  q := p ^ TH.D
  q_pos := hq
  Lo := nearLowerTerms TH
  Lo_deg := hLo
  θ := θ
  θ_lt := hθ
  P₀ := (adjoinParams K a).val
  P₀_iso := fun _ => rfl
  z₀ := z₀
  gauss := hz₀
  near := hN

end TowerData
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart

import Desingularization.SemistableReduction.StableCharts.LetterTowerConditions
import Desingularization.SemistableReduction.StableCharts.WordRelationsUltrametric
import Desingularization.SemistableReduction.StableCharts.EvaluationAtZeroInclusion
import Desingularization.SemistableReduction.StableCharts.ChartTowerRelations
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.TowerOverChart
namespace WordRelations
open Desingularization.SemistableReduction.FormalFlows.HenselianExtensionMap Desingularization.SemistableReduction.LocalMonomialization

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → IsometricFamily K a}
  {nA : ℕ} {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}

theorem firstWords_length_le_four (r : Fin (2 + n + n)) : (exactWordsLeft n nA e r).length ≤ 4 := by
  induction r using Fin.addCases with
  | left r =>
    induction r using Fin.addCases with
    | left r => simp only [exactWordsLeft, Fin.append_left]; fin_cases r <;> simp
    | right t => simp [exactWordsLeft]
  | right t => simp [exactWordsLeft]

theorem secondWords_length_le_four (r : Fin (2 + n + n)) : (exactWordsRight n nA e r).length ≤ 4 := by simp [exactWordsRight]

theorem nearWordsLeft_length_le_four (r : Fin (1 + n + n + nA)) : (nearWordsLeft n nA e r).length ≤ 4 := by
  induction r using Fin.addCases with
  | left r =>
    induction r using Fin.addCases with
    | left r =>
      induction r using Fin.addCases with
      | left r => simp only [nearWordsLeft, Fin.append_left]; fin_cases r; simp
      | right t => simp [nearWordsLeft]
    | right t => simp [nearWordsLeft]
  | right t => simp [nearWordsLeft]

theorem nearWordsRight_length_le_four (r : Fin (1 + n + n + nA)) : (nearWordsRight n nA e r).length ≤ 4 := by
  induction r using Fin.addCases with
  | left r =>
    induction r using Fin.addCases with
    | left r =>
      induction r using Fin.addCases with
      | left r => simp only [nearWordsRight, Fin.append_left]; fin_cases r; simp
      | right t => simp [nearWordsRight]
    | right t => simp [nearWordsRight]
  | right t => simp [nearWordsRight]

noncomputable def wordRelations (TH : ThetaPushAxioms k Ω p K a FF Θ Θi) (Lt : ExtendedLetters K a FF ℓA Θ Θi) (hq : 0 < p ^ TH.D)
    (hE : ∀ r (P : adjoinTuple K a →ₐ[k] Ω) z, IsPointOverValuation (adjoinValuation K a) P → (∀ m, ‖z m‖ ≤ 1) →
      evalWord (fun i s Q => (letters Lt i).act Q s) (exactWordsLeft n nA e r) z P =
        evalWord (fun i s Q => (letters Lt i).act Q s) (exactWordsRight n nA e r) z P)
    (hLo : ∀ r l, ∀ d ∈ (nearLowerTerms (nA := nA) TH r l).support, d.degree < p ^ TH.D ∧
      ((nearLowerTerms (nA := nA) TH r l).coeff d).totalDegree + d.degree ≤ p ^ TH.D)
    (θ : ℝ≥0) (hθ : θ < 1) (z₀ : Fin (e + e) → Ω) (hz₀ : Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint (adjoinTuple K a).val (adjoinValuation K a).integer) z₀)
    (hN : ∀ r (z' : Fin e → Ω), (∀ l, z' l ^ (p ^ TH.D) +
        eval₂ (Desingularization.HenselianFunctions.evalPoint (restrictPoint (adjoinTuple K a).val (adjoinValuation K a).integer) z₀) z' (nearLowerTerms (nA := nA) TH r l) = 0) → ∀ f,
      ‖evalWord (fun i s Q => (letters Lt i).act Q s) (nearWordsLeft n nA e r) (Fin.append z₀ z') (adjoinTuple K a).val f -
        evalWord (fun i s Q => (letters Lt i).act Q s) (nearWordsRight n nA e r) (Fin.append z₀ z') (adjoinTuple K a).val f‖₊ ≤ θ * adjoinValuation K a f) :
    ActionWordRelationData k (adjoinValuation K a) Ω (numLetters n nA) e (e + e) e 4 where
  ℓ := letters Lt
  ne := 2 + n + n
  E₁ := exactWordsLeft n nA e
  E₂ := exactWordsRight n nA e
  E_len r := ⟨firstWords_length_le_four r, secondWords_length_le_four r⟩
  E_eq := hE
  nr := 1 + n + n + nA
  N₁ := nearWordsLeft n nA e
  N₂ := nearWordsRight n nA e
  N_len r := ⟨nearWordsLeft_length_le_four r, nearWordsRight_length_le_four r⟩
  q := p ^ TH.D
  q_pos := hq
  Lo := nearLowerTerms TH
  Lo_deg := hLo
  θ := θ
  θ_lt := hθ
  P₀ := (adjoinTuple K a).val
  P₀_iso := fun _ => rfl
  z₀ := z₀
  gauss := hz₀
  near := hN

end WordRelations
end Desingularization.SemistableReduction.FormalFlows.TowerOverChart

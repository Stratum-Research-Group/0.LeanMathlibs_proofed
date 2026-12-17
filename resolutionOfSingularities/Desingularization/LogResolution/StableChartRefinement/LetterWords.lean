import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.ChartPointTower
import Desingularization.LogResolution.StableChartRefinement.GaussExtension
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower
open Desingularization.LogResolution.LocalMonomialization

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

noncomputable abbrev adjoinValuation (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) : Valuation (adjoinTuple K a) ℝ≥0 :=
  Desingularization.restrict (normValuation Ω) (adjoinTuple K a)

noncomputable abbrev baseInclusion (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) : K →ₐ[k] adjoinTuple K a :=
  inclusion le_sup_left

structure ExtendedLetters (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) {n : ℕ} (FF : Fin n → AutomorphismFamily κg K a)
    {nA : ℕ} (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1) {e : ℕ} (Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e) where
  he : 0 < e
  Θ' : Bool → ParametrizedPointMap k (adjoinValuation K a) Ω e
  φ' : Bool → Fin n → ParametrizedPointMap k (adjoinValuation K a) Ω e
  A' : Fin nA → ParametrizedPointMap k (adjoinValuation K a) Ω e
  hΘ : ∀ b P s, IsIsometricPoint (adjoinValuation K a) P → (∀ i, ‖s i‖ ≤ 1) →
    (∀ f : K, (Θ' b).act P s (baseInclusion K a f) = (if b then Θ else Θi).act (P.comp (baseInclusion K a)) s f) ∧
    ∀ i (f : adjoinTuple K a), (f : Ω) = a i → (Θ' b).act P s f = P f
  hA : ∀ l P s, IsIsometricPoint (adjoinValuation K a) P → (∀ i, ‖s i‖ ≤ 1) →
    (∀ f : K, (A' l).act P s (baseInclusion K a f) = (ℓA l).act (P.comp (baseInclusion K a)) ![s ⟨0, he⟩] f) ∧
    ∀ i (f : adjoinTuple K a), (f : Ω) = a i → (A' l).act P s f = P f
  hφ : ∀ b t P s (j : Ω ≃ₐ[k] Ω), (∀ z, ‖j z‖ = ‖z‖) → (∀ f : adjoinTuple K a, j f = P f) →
    ∀ f : adjoinTuple K a, (φ' b t).act P s f = j ((if b then (FF t).g else (FF t).g.symm) f)
  gr : (∀ b, (Θ' b).gr = groundComapSubfield κg (adjoinTuple K a)) ∧ (∀ b t, (φ' b t).gr = groundComapSubfield κg (adjoinTuple K a)) ∧ ∀ l, (A' l).gr = groundComapSubfield κg (adjoinTuple K a)

section
variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e}

abbrev numLetters (n nA : ℕ) : ℕ := 2 + n + n + nA

def letters (Lt : ExtendedLetters K a FF ℓA Θ Θi) : Fin (numLetters n nA) → ParametrizedPointMap k (adjoinValuation K a) Ω e :=
  Fin.append (Fin.append (Fin.append (fun b : Fin 2 => Lt.Θ' (decide (b = 0))) (Lt.φ' true)) (Lt.φ' false)) Lt.A'

def thetaLetterIndex (n nA : ℕ) (b : Bool) : Fin (numLetters n nA) := Fin.castAdd nA (Fin.castAdd n (Fin.castAdd n (if b then 0 else 1)))
def phiLetterIndex (n nA : ℕ) (b : Bool) (t : Fin n) : Fin (numLetters n nA) :=
  if b then Fin.castAdd nA (Fin.castAdd n (Fin.natAdd 2 t)) else Fin.castAdd nA (Fin.natAdd (2 + n) t)
def letterIndex (n nA : ℕ) (l : Fin nA) : Fin (numLetters n nA) := Fin.natAdd (2 + n + n) l

def paramForm (e M : ℕ) (f : Fin e → Fin M) : Fin e → Fin M → ℤ := fun i m => if m = f i then 1 else 0

def exactPairForm (e : ℕ) : Fin e → Fin (e + e) → ℤ := paramForm e (e + e) (Fin.castAdd e)
def nearPairForm (e : ℕ) : Fin e → Fin (e + e + e) → ℤ := paramForm e _ fun i => Fin.castAdd e (Fin.castAdd e i)
def secondParamForm (e : ℕ) : Fin e → Fin (e + e + e) → ℤ := paramForm e _ fun i => Fin.castAdd e (Fin.natAdd e i)
def paramFormLastBlock (e : ℕ) : Fin e → Fin (e + e + e) → ℤ := paramForm e _ fun i => Fin.natAdd (e + e) i

def exactWordsLeft (n nA e : ℕ) : Fin (2 + n + n) → LetterWord (numLetters n nA) e (e + e) :=
  Fin.append (Fin.append ![[(thetaLetterIndex n nA true, exactPairForm e), (thetaLetterIndex n nA false, exactPairForm e)], [(thetaLetterIndex n nA false, exactPairForm e), (thetaLetterIndex n nA true, exactPairForm e)]]
    (fun t => [(phiLetterIndex n nA true t, 0), (phiLetterIndex n nA false t, 0)])) (fun t => [(phiLetterIndex n nA false t, 0), (phiLetterIndex n nA true t, 0)])
def exactWordsRight (n nA e : ℕ) : Fin (2 + n + n) → LetterWord (numLetters n nA) e (e + e) := fun _ => []

def nearWordsLeft (n nA e : ℕ) : Fin (1 + n + n + nA) → LetterWord (numLetters n nA) e (e + e + e) :=
  Fin.append (Fin.append (Fin.append ![[(thetaLetterIndex n nA true, nearPairForm e), (thetaLetterIndex n nA true, secondParamForm e)]]
    (fun t => [(phiLetterIndex n nA true t, 0), (thetaLetterIndex n nA true, nearPairForm e)]))
    (fun t => [(phiLetterIndex n nA true t, 0), (thetaLetterIndex n nA true, nearPairForm e), (phiLetterIndex n nA false t, 0), (thetaLetterIndex n nA false, paramFormLastBlock e)]))
    (fun l => [(letterIndex n nA l, secondParamForm e), (thetaLetterIndex n nA true, nearPairForm e)])
def nearWordsRight (n nA e : ℕ) : Fin (1 + n + n + nA) → LetterWord (numLetters n nA) e (e + e + e) :=
  Fin.append (Fin.append (Fin.append ![[(thetaLetterIndex n nA true, nearPairForm e + secondParamForm e)]]
    (fun t => [(thetaLetterIndex n nA true, paramFormLastBlock e), (phiLetterIndex n nA true t, 0)])) (fun _ => []))
    (fun l => [(thetaLetterIndex n nA true, nearPairForm e), (letterIndex n nA l, secondParamForm e)])

variable {p : ℕ}

def coeffInteger (TH : ShiftLetterData k Ω p K a FF Θ Θi) (t : Fin n) (l : Fin e) (j : Fin e ⊕ Fin e) (i : ℕ) : (adjoinValuation K a).integer :=
  ⟨⟨(TH.ψ t l j).coeff i, (TH.ψ_mem t l j i).1⟩, by
    change ‖(TH.ψ t l j).coeff i‖₊ ≤ 1
    exact_mod_cast (TH.ψ_mem t l j i).2⟩

noncomputable def familyLowerTerms (TH : ShiftLetterData k Ω p K a FF Θ Θi) (t : Fin n) (l : Fin e) :
    MvPolynomial (Fin e) (MvPolynomial (Fin (e + e)) (adjoinValuation K a).integer) :=
  ∑ j : Fin e, ∑ i ∈ Finset.range (TH.D + 1),
    (C (C (coeffInteger TH t l (Sum.inl j) i) * X (Fin.castAdd e j) ^ (p ^ i)) +
      if j = l ∧ i = TH.D then 0 else C (C (coeffInteger TH t l (Sum.inr j) i)) * X j ^ (p ^ i))

noncomputable def nearLowerTerms (TH : ShiftLetterData k Ω p K a FF Θ Θi) :
    Fin (1 + n + n + nA) → Fin e → MvPolynomial (Fin e) (MvPolynomial (Fin (e + e)) (adjoinValuation K a).integer) :=
  Fin.append (Fin.append (Fin.append (fun _ _ => 0) (familyLowerTerms TH)) (familyLowerTerms TH)) (fun _ _ => 0)

def WordsHold (TH : ShiftLetterData k Ω p K a FF Θ Θi) (Lt : ExtendedLetters K a FF ℓA Θ Θi) : Prop :=
  (∀ r (P : adjoinTuple K a →ₐ[k] Ω) z, IsIsometricPoint (adjoinValuation K a) P → (∀ m, ‖z m‖ ≤ 1) →
    evalWord (fun i s Q => (letters Lt i).act Q s) (exactWordsLeft n nA e r) z P = evalWord (fun i s Q => (letters Lt i).act Q s) (exactWordsRight n nA e r) z P) ∧
  (∀ r l, ∀ d ∈ (nearLowerTerms (nA := nA) TH r l).support, d.degree < p ^ TH.D ∧
    ((nearLowerTerms (nA := nA) TH r l).coeff d).totalDegree + d.degree ≤ p ^ TH.D) ∧
  ∃ θ : ℝ≥0, θ < 1 ∧ ∃ z₀ : Fin (e + e) → Ω, Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint (adjoinTuple K a).val (adjoinValuation K a).integer) z₀ ∧
    ∀ r (z' : Fin e → Ω), (∀ l, z' l ^ (p ^ TH.D) +
        eval₂ (Desingularization.HenselianFunctions.evalPoint (restrictPoint (adjoinTuple K a).val (adjoinValuation K a).integer) z₀) z' (nearLowerTerms (nA := nA) TH r l) = 0) → ∀ f,
      ‖evalWord (fun i s Q => (letters Lt i).act Q s) (nearWordsLeft n nA e r) (Fin.append z₀ z') (adjoinTuple K a).val f -
        evalWord (fun i s Q => (letters Lt i).act Q s) (nearWordsRight n nA e r) (Fin.append z₀ z') (adjoinTuple K a).val f‖₊ ≤ θ * adjoinValuation K a f

end

variable (k Ω)
def WordsHoldForAll : Prop := ∀ κg : Subfield Ω, ∀ (p : ℕ) [Fact p.Prime] [CharP k p] [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω],
  IsLargeHahnField k Ω → ∀ (K : IntermediateField k Ω), IsValuedFunctionFieldOverGround κg K → ∀ (N : ℕ) (a : Fin N → Ω),
  IsGaussTuple (normValuation Ω) K.val a 1 → ∀ (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1),
  (∀ l, ∃ t j, IsLetterOfFamily (FF t) j (ℓA l)) → ∀ (e : ℕ) (Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e)
  (TH : ShiftLetterData k Ω p K a FF Θ Θi) (Lt : ExtendedLetters K a FF ℓA Θ Θi), WordsHold TH Lt

end Desingularization.LogResolution.PushedBall.ChartPointTower

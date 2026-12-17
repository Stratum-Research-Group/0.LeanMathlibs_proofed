import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PushTowers
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LaterChartDescent
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

noncomputable abbrev adjoinValuation (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) : Valuation (adjoinParams K a) ℝ≥0 :=
  restrictValuation (normValuation Ω) (adjoinParams K a)

noncomputable abbrev baseInclusion (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) : K →ₐ[k] adjoinParams K a :=
  inclusion le_sup_left

structure AdjoinedLetters (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) {n : ℕ} (FF : Fin n → ParameterFamily K a)
    {nA : ℕ} (ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1) {e : ℕ} (Θ Θi : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e) where
  he : 0 < e
  Θ' : Bool → EntireLetter k (adjoinValuation K a) Ω e
  φ' : Bool → Fin n → EntireLetter k (adjoinValuation K a) Ω e
  A' : Fin nA → EntireLetter k (adjoinValuation K a) Ω e
  hΘ : ∀ b P s, IsIsometricPoint (adjoinValuation K a) P → (∀ i, ‖s i‖ ≤ 1) →
    (∀ f : K, (Θ' b).act P s (baseInclusion K a f) = (if b then Θ else Θi).act (P.comp (baseInclusion K a)) s f) ∧
    ∀ i (f : adjoinParams K a), (f : Ω) = a i → (Θ' b).act P s f = P f
  hA : ∀ l P s, IsIsometricPoint (adjoinValuation K a) P → (∀ i, ‖s i‖ ≤ 1) →
    (∀ f : K, (A' l).act P s (baseInclusion K a f) = (ℓA l).act (P.comp (baseInclusion K a)) ![s ⟨0, he⟩] f) ∧
    ∀ i (f : adjoinParams K a), (f : Ω) = a i → (A' l).act P s f = P f
  hφ : ∀ b t P s (j : Ω ≃ₐ[k] Ω), (∀ z, ‖j z‖ = ‖z‖) → (∀ f : adjoinParams K a, j f = P f) →
    ∀ f : adjoinParams K a, (φ' b t).act P s f = j ((if b then (FF t).g else (FF t).g.symm) f)

section
variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → ParameterFamily K a}
  {nA : ℕ} {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e}

abbrev numLetters (n nA : ℕ) : ℕ := 2 + n + n + nA

def letters (Lt : AdjoinedLetters K a FF ℓA Θ Θi) : Fin (numLetters n nA) → EntireLetter k (adjoinValuation K a) Ω e :=
  Fin.append (Fin.append (Fin.append (fun b : Fin 2 => Lt.Θ' (decide (b = 0))) (Lt.φ' true)) (Lt.φ' false)) Lt.A'

def thetaIndex (n nA : ℕ) (b : Bool) : Fin (numLetters n nA) := Fin.castAdd nA (Fin.castAdd n (Fin.castAdd n (if b then 0 else 1)))
def familyIndex (n nA : ℕ) (b : Bool) (t : Fin n) : Fin (numLetters n nA) :=
  if b then Fin.castAdd nA (Fin.castAdd n (Fin.natAdd 2 t)) else Fin.castAdd nA (Fin.natAdd (2 + n) t)
def letterIndex (n nA : ℕ) (l : Fin nA) : Fin (numLetters n nA) := Fin.natAdd (2 + n + n) l

def coordForm (e M : ℕ) (f : Fin e → Fin M) : Fin e → Fin M → ℤ := fun i m => if m = f i then 1 else 0

def exactParamForm (e : ℕ) : Fin e → Fin (e + e) → ℤ := coordForm e (e + e) (Fin.castAdd e)
def nearParamForm (e : ℕ) : Fin e → Fin (e + e + e) → ℤ := coordForm e _ fun i => Fin.castAdd e (Fin.castAdd e i)
def nearOffsetForm (e : ℕ) : Fin e → Fin (e + e + e) → ℤ := coordForm e _ fun i => Fin.castAdd e (Fin.natAdd e i)
def nearTargetForm (e : ℕ) : Fin e → Fin (e + e + e) → ℤ := coordForm e _ fun i => Fin.natAdd (e + e) i

def exactPairLeft (n nA e : ℕ) : Fin (2 + n + n) → Word (numLetters n nA) e (e + e) :=
  Fin.append (Fin.append ![[(thetaIndex n nA true, exactParamForm e), (thetaIndex n nA false, exactParamForm e)], [(thetaIndex n nA false, exactParamForm e), (thetaIndex n nA true, exactParamForm e)]]
    (fun t => [(familyIndex n nA true t, 0), (familyIndex n nA false t, 0)])) (fun t => [(familyIndex n nA false t, 0), (familyIndex n nA true t, 0)])
def exactPairRight (n nA e : ℕ) : Fin (2 + n + n) → Word (numLetters n nA) e (e + e) := fun _ => []

def nearPairLeft (n nA e : ℕ) : Fin (1 + n + n + nA) → Word (numLetters n nA) e (e + e + e) :=
  Fin.append (Fin.append (Fin.append ![[(thetaIndex n nA true, nearParamForm e), (thetaIndex n nA true, nearOffsetForm e)]]
    (fun t => [(familyIndex n nA true t, 0), (thetaIndex n nA true, nearParamForm e)]))
    (fun t => [(familyIndex n nA true t, 0), (thetaIndex n nA true, nearParamForm e), (familyIndex n nA false t, 0), (thetaIndex n nA false, nearTargetForm e)]))
    (fun l => [(letterIndex n nA l, nearOffsetForm e), (thetaIndex n nA true, nearParamForm e)])
def nearPairRight (n nA e : ℕ) : Fin (1 + n + n + nA) → Word (numLetters n nA) e (e + e + e) :=
  Fin.append (Fin.append (Fin.append ![[(thetaIndex n nA true, nearParamForm e + nearOffsetForm e)]]
    (fun t => [(thetaIndex n nA true, nearTargetForm e), (familyIndex n nA true t, 0)])) (fun _ => []))
    (fun l => [(thetaIndex n nA true, nearParamForm e), (letterIndex n nA l, nearOffsetForm e)])

variable {p : ℕ}

def psiCoeffInteger (TH : ThetaPushProperties k Ω p K a FF Θ Θi) (t : Fin n) (l : Fin e) (j : Fin e ⊕ Fin e) (i : ℕ) : (adjoinValuation K a).integer :=
  ⟨⟨(TH.ψ t l j).coeff i, (TH.ψ_mem t l j i).1⟩, by
    change ‖(TH.ψ t l j).coeff i‖₊ ≤ 1
    exact_mod_cast (TH.ψ_mem t l j i).2⟩

noncomputable def psiLowerTerms (TH : ThetaPushProperties k Ω p K a FF Θ Θi) (t : Fin n) (l : Fin e) :
    MvPolynomial (Fin e) (MvPolynomial (Fin (e + e)) (adjoinValuation K a).integer) :=
  ∑ j : Fin e, ∑ i ∈ Finset.range (TH.D + 1),
    (C (C (psiCoeffInteger TH t l (Sum.inl j) i) * X (Fin.castAdd e j) ^ (p ^ i)) +
      if j = l ∧ i = TH.D then 0 else C (C (psiCoeffInteger TH t l (Sum.inr j) i)) * X j ^ (p ^ i))

noncomputable def nearLowerTerms (TH : ThetaPushProperties k Ω p K a FF Θ Θi) :
    Fin (1 + n + n + nA) → Fin e → MvPolynomial (Fin e) (MvPolynomial (Fin (e + e)) (adjoinValuation K a).integer) :=
  Fin.append (Fin.append (Fin.append (fun _ _ => 0) (psiLowerTerms TH)) (psiLowerTerms TH)) (fun _ _ => 0)

def WordsSatisfyRelations (TH : ThetaPushProperties k Ω p K a FF Θ Θi) (Lt : AdjoinedLetters K a FF ℓA Θ Θi) : Prop :=
  (∀ r (P : adjoinParams K a →ₐ[k] Ω) z, IsIsometricPoint (adjoinValuation K a) P → (∀ m, ‖z m‖ ≤ 1) →
    evalWord (fun i s Q => (letters Lt i).act Q s) (exactPairLeft n nA e r) z P = evalWord (fun i s Q => (letters Lt i).act Q s) (exactPairRight n nA e r) z P) ∧
  (∀ r l, ∀ d ∈ (nearLowerTerms (nA := nA) TH r l).support, d.degree < p ^ TH.D ∧
    ((nearLowerTerms (nA := nA) TH r l).coeff d).totalDegree + d.degree ≤ p ^ TH.D) ∧
  ∃ θ : ℝ≥0, θ < 1 ∧ ∃ z₀ : Fin (e + e) → Ω, IsGaussPoint (restrictPoint (adjoinParams K a).val (adjoinValuation K a).integer) z₀ ∧
    ∀ r (z' : Fin e → Ω), (∀ l, z' l ^ (p ^ TH.D) +
        eval₂ (evalPoint (restrictPoint (adjoinParams K a).val (adjoinValuation K a).integer) z₀) z' (nearLowerTerms (nA := nA) TH r l) = 0) → ∀ f,
      ‖evalWord (fun i s Q => (letters Lt i).act Q s) (nearPairLeft n nA e r) (Fin.append z₀ z') (adjoinParams K a).val f -
        evalWord (fun i s Q => (letters Lt i).act Q s) (nearPairRight n nA e r) (Fin.append z₀ z') (adjoinParams K a).val f‖₊ ≤ θ * adjoinValuation K a f

end

variable (k Ω)
def AllWordsSatisfyRelations : Prop := ∀ (p : ℕ) [Fact p.Prime] [CharP k p] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω],
  IsLargeExtension k Ω → ∀ (K : IntermediateField k Ω), IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) K) → ∀ (N : ℕ) (a : Fin N → Ω),
  IsGaussTuple (normValuation Ω) K.val a 1 → ∀ (n : ℕ) (FF : Fin n → ParameterFamily K a) (nA : ℕ) (ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1),
  (∀ l, ∃ t j, IsLetterOfFamily (FF t) j (ℓA l)) → ∀ (e : ℕ) (Θ Θi : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e)
  (TH : ThetaPushProperties k Ω p K a FF Θ Θi) (Lt : AdjoinedLetters K a FF ℓA Θ Θi), WordsSatisfyRelations TH Lt

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart

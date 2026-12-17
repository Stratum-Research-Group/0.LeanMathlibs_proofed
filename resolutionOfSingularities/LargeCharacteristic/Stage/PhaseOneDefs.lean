import LargeCharacteristic.Stage.Invariant

noncomputable section

universe u

open scoped ENNReal

namespace LargeCharacteristic

variable {k : Type u} [Field k] {d : ℕ} (I : StageInvariant k d)
variable {R : Type u} [CommRing R] [Algebra k R] {r : ℕ} (st : AffineStage R r)

namespace AffineStage

def ioAt (q : Ideal st.algebra) (hq : q.IsPrime) : Lex (ℕᵒᵈ × ℝ≥0∞) :=
  haveI := hq
  I.io (Localization.AtPrime q)

def epAt (q : Ideal st.algebra) (hq : q.IsPrime) (j : Fin r) : ℝ :=
  haveI := hq
  sSup {a : ℝ | 0 < a ∧ a ≤ 1 ∧
    algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j) ∈
      I.ideal (Localization.AtPrime q) a}

def phaseOneSigma (io₀ : Lex (ℕᵒᵈ × ℝ≥0∞)) (ep₀ : Fin r → ℝ) : Set (Ideal st.algebra) :=
  {q | ∃ hq : q.IsPrime, st.IsPoint q ∧ st.ioAt I q hq = io₀ ∧ st.epAt I q hq = ep₀}

def phaseOneSigmaIdeal (io₀ : Lex (ℕᵒᵈ × ℝ≥0∞)) (ep₀ : Fin r → ℝ) : Ideal st.algebra :=
  sInf (st.phaseOneSigma I io₀ ep₀)

def phaseOneCentreIdeal (io₀ : Lex (ℕᵒᵈ × ℝ≥0∞)) (ep₀ : Fin r → ℝ) (a : ℝ) : Ideal st.algebra :=
  ⨅ (n : Ideal st.algebra) (hn : n ∈ (st.phaseOneSigmaIdeal I io₀ ep₀).minimalPrimes),
    haveI : n.IsPrime := Ideal.IsMinimalPrime.isPrime hn
    (I.ideal (Localization.AtPrime n) a).comap (algebraMap st.algebra (Localization.AtPrime n))

end AffineStage

def generatedFiltration {A : Type*} [CommRing A] (G : ℝ → Ideal A) (a : ℝ) : Ideal A :=
  ⨆ (m : ℕ) (b : Fin m → ℝ) (_ : (∀ i, 0 < b i ∧ b i ≤ 1) ∧ a ≤ ∑ i, b i), ∏ i, G (b i)

def IsLevelSuccessor (FF : ℤ → Ideal st.algebra) (e : Fin r → ℕ) (st' : AffineStage R (r + 1)) :
    Prop :=
  ∀ (l : Fin r → ℤ) (c : ℤ) (a : R), a ∈ st'.J (Fin.snoc l c) ↔
    ∃ h : Laurent.monomial l a ∈ st.algebra,
      (⟨_, h⟩ : st.algebra) ∈ FF (∑ j, (e j : ℤ) * l j - c)

def IsLevelSuccessorGood (e : Fin r → ℕ) (st' : AffineStage R (r + 1)) : Prop :=
  ∀ Q' : Ideal st'.algebra, Q'.IsPrime →
    (IsGoodPrime st'.lam Q' ↔
      ((∃ (a : R) (hmem : Laurent.monomial (Fin.snoc st.lam (∑ j, (e j : ℤ) * st.lam j)) a ∈
          st'.algebra), (⟨_, hmem⟩ : st'.algebra) ∉ Q') ∧
        ∃ (l : Fin r → ℤ) (c : ℤ) (x : st'.algebra),
          (x : Laurent R (r + 1)).IsHomogeneousOfDegree (Fin.snoc l c) ∧
            c < ∑ j, (e j : ℤ) * l j ∧ x ∉ Q'))

end LargeCharacteristic

end

import LargeCharacteristic.Excellent.Defs
import LargeCharacteristic.Stage.PhaseOneDefs

noncomputable section

universe u

open scoped ENNReal

namespace LargeCharacteristic.Excellent

variable {k : Type u} [Field k] {d : ℕ} (I : ExcStageInvariant k d)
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
  {q | ∃ hq : q.IsPrime, st.IsPoint q ∧ ioAt I st q hq = io₀ ∧ epAt I st q hq = ep₀}

def phaseOneSigmaIdeal (io₀ : Lex (ℕᵒᵈ × ℝ≥0∞)) (ep₀ : Fin r → ℝ) : Ideal st.algebra :=
  sInf (phaseOneSigma I st io₀ ep₀)

def phaseOneCentreIdeal (io₀ : Lex (ℕᵒᵈ × ℝ≥0∞)) (ep₀ : Fin r → ℝ) (a : ℝ) : Ideal st.algebra :=
  ⨅ (n : Ideal st.algebra) (hn : n ∈ (phaseOneSigmaIdeal I st io₀ ep₀).minimalPrimes),
    haveI : n.IsPrime := Ideal.IsMinimalPrime.isPrime hn
    (I.ideal (Localization.AtPrime n) a).comap (algebraMap st.algebra (Localization.AtPrime n))

end AffineStage

end LargeCharacteristic.Excellent

end

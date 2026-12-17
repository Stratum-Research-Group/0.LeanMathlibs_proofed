import Desingularization.LogResolution.HahnFieldEmbeddings.BalancedWord
import Desingularization.LogResolution.HahnFieldEmbeddings.WordSetup
open Set MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.AdditiveWords.LetterSetup Desingularization.AbsorbingWords.ContinuousExtensionToClosure
universe u

section
variable {k K κ : Type u} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  (v' : Valuation K ℝ≥0) {n : ℕ}

noncomputable def residueIdealAway (U : MvPolynomial (Fin n) v'.integer) :
    Ideal (MvPolynomial (Option (Fin n)) v'.integer) :=
  Ideal.span ({p | ∃ r : v'.integer, v' (r : K) < 1 ∧ p = C r} ∪
    {X none * rename some U - 1})

noncomputable def pointAway (U : MvPolynomial (Fin n) v'.integer) (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ)
    (c : Fin n → Desingularization.AbsorbingWords.RealHahnSeries κ) : MvPolynomial (Option (Fin n)) v'.integer →+* Desingularization.AbsorbingWords.RealHahnSeries κ :=
  eval₂Hom (restrictPoint Q v'.integer) fun o =>
    Option.elim o (eval₂ (restrictPoint Q v'.integer) c U)⁻¹ c

def IsHenselianValueAt (γg : Subfield K) (U : MvPolynomial (Fin n) v'.integer) (P₀ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c₀ : Fin n → Desingularization.AbsorbingWords.RealHahnSeries κ)
    (x : Desingularization.AbsorbingWords.RealHahnSeries κ) : Prop :=
  ∃ g, PushedBall.IsPresentedFunction ((PushedBall.groundIn γg v'.integer).map MvPolynomial.C) (residueIdealAway v' U) g ∧ x = g (pointAway v' U P₀ c₀)

end

end Desingularization.LogResolution.AdditiveWords

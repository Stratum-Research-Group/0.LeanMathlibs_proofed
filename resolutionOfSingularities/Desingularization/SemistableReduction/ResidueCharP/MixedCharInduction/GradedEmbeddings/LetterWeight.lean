import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.LetterWeights
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianValueAlgebra
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussPointData
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.DenominatorInverse
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselSolutionMembership
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueBoundedSubring
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.AdmissibleOnIntegers
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveChain
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.SeriesOverPerfectSubring
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LocalizationEvaluation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EvalOnClosure
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.TransportedPoint
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.RangeClosure
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantParameters
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LetterStep
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.WordSetup
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianValue
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.SpecializationLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GradedClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Move
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Twist
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LeastMissingCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.CoefficientAutomorphism
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussPointIndependence
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueFieldOfPoint
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianValues
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField CoeffsInBaseField pointsOverValuation residueFieldImage
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.MoveChains hiding MoveChain GaussPointContext IsPointWithResidueIn blockConstants mapsIntegersToAdmissibleSubring_of_moveChain moveChain_apply_mul_prodLetterWeights prodLetterWeights prodLetterWeights_eq_of_isBalanced letterWeight
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure hiding residueFieldAdjoin
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
universe u

section
variable {k₀ k K κ : Type u} [Field k₀] [Field k] [Field K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k K] [Algebra k₀ κ] [Algebra k (OfResidueField κ)] [hT : CompatibleResidueGround k₀ k κ]
  {v : AbsoluteValue K ℝ} {v' : Valuation K ℝ≥0} {I : Type*} {N : ℕ} {E : I → Type u}
  [∀ i, NormedField (E i)] [∀ i, IsUltrametricDist (E i)] [∀ i, Algebra k (E i)]
  {T : ∀ i, GaussPointFamily k (E i) v N} {i₀ : I} {M : ℕ} {dv : Fin N → κ}

def IsOverWithBoundedResidues (P₀ : K →ₐ[k] OfResidueField κ) (α₀ : Fin (M * N) → κ) (Q : K →ₐ[k] OfResidueField κ) : Prop :=
  Q ∈ pointsOver k κ v ∧ residueImage Q ⊆ (residueBound P₀ α₀ : Set κ)

theorem isAdmissibleOnIntegers_of_moveChain (G : GaussPointData k κ v v' (M * N)) (hH : ∀ i, (T i).HasHenselianShape)
    (ρ ρi : ValuationAtlases.EntireLetter k v' (OfResidueField κ) 1) {j₀ : Fin N}
    (hρ : ∀ b a' Q Q', Q ∈ pointsOver k κ v → (T i₀).IsMove b a' Q Q' →
      Q' = (if b then ρ else ρi).act Q ![a' j₀]) (hdv : dv j₀ = G.t₀) :
    ∀ (l : List (((I × Bool) × Fin M) ⊕ Bool)) (Q Q' : K →ₐ[k] OfResidueField κ),
      MoveChain T i₀ G.α₀ dv (IsOverWithBoundedResidues (v := v) G.P₀ G.α₀) l Q Q' → IsOverWithBoundedResidues (v := v) G.P₀ G.α₀ Q →
        G.IsAdmissibleOnIntegers Q → G.IsAdmissibleOnIntegers Q'
  | [], Q, Q', h, _, hg => by rw [h]; exact hg
  | x :: l, Q, Q', ⟨Q₁, hOK₁, hs, hc⟩, hQ, hg => by
    refine isAdmissibleOnIntegers_of_moveChain G hH ρ ρi hρ hdv l Q₁ Q' hc hOK₁ ?_
    rcases x with ⟨⟨i, b⟩, j⟩ | b
    · exact G.isAdmissibleOnIntegers_of_isMove (T i) (hH i) b hQ.1 hg (fun f hf => hQ.2 ⟨f, hf, rfl⟩)
        (fun m => finProdFinEquiv (j, m)) hs
    · have e := hρ b _ Q Q₁ hQ.1 hs
      simp only [hdv] at e
      rw [e]
      exact G.isAdmissibleOnIntegers_act _ hQ.1 hg

variable (χ : I → (Fin N → OfResidueField κ) → OfResidueField κ) (α₀ : Fin (M * N) → κ)

noncomputable def letterWeight (b : Bool) : ((I × Bool) × Fin M) ⊕ Bool → OfResidueField κ
  | .inl ((i, b'), j) => if b' = b then χ i (blockConstants α₀ j) else 1
  | .inr _ => 1

noncomputable def letterWeightProd (b : Bool) (l : List (((I × Bool) × Fin M) ⊕ Bool)) : OfResidueField κ :=
  (l.map (letterWeight χ α₀ b)).prod

theorem letterWeightProd_eq_of_isBalanced {sh : List (((I × Bool) × Fin M) ⊕ Bool)} (h : IsBalanced sh) :
    letterWeightProd χ α₀ true sh = letterWeightProd χ α₀ false sh := by
  have e : (sh.map (Sum.map (fun t : (I × Bool) × Fin M => ((t.1.1, !t.1.2), t.2)) id)).map
      (letterWeight χ α₀ true) = sh.map (letterWeight χ α₀ false) := by
    rw [List.map_map]
    refine List.map_congr_left fun x _ => ?_
    rcases x with ⟨⟨i, b⟩, j⟩ | b
    · cases b <;> rfl
    · rfl
  rw [letterWeightProd, letterWeightProd, ← e]
  exact ((h.map (letterWeight χ α₀ true)).prod_eq).symm

variable {χ α₀}

theorem moveChain_apply_mul_letterWeightProd {OK : (K →ₐ[k] OfResidueField κ) → Prop} (hOK : ∀ Q, OK Q → Q ∈ pointsOver k κ v) {f : K}
    (hχ : ∀ i, ∀ Q ∈ pointsOver k κ v, ∀ a' Q', (T i).IsMove true a' Q Q' → Q' f = Q f * χ i a')
    (hΦ : (T i₀).Φ ((T i₀).ι f) = (T i₀).ι f) :
    ∀ (l : List (((I × Bool) × Fin M) ⊕ Bool)) (Q Q' : K →ₐ[k] OfResidueField κ), Q ∈ pointsOver k κ v →
      MoveChain T i₀ α₀ dv OK l Q Q' →
        Q' f * letterWeightProd χ α₀ false l = Q f * letterWeightProd χ α₀ true l ∧ (f ≠ 0 → letterWeightProd χ α₀ true l ≠ 0)
  | [], Q, Q', _, h => by
    rw [show Q' = Q from h]; simp [letterWeightProd]
  | x :: l, Q, Q', hQ, ⟨Q₁, hOK₁, hs, hc⟩ => by
    have hQ₁ := hOK _ hOK₁
    obtain ⟨ih1, ih2⟩ := moveChain_apply_mul_letterWeightProd hOK hχ hΦ l Q₁ Q' hQ₁ hc
    have hne : ∀ P ∈ pointsOver k κ v, f ≠ 0 → P f ≠ 0 := fun P hP hf e => by
      have := hP f; rw [e, norm_zero] at this
      exact hf ((map_eq_zero v).1 this.symm)
    rcases x with ⟨⟨i, b⟩, j⟩ | b
    · cases b
      · have e := hχ i Q₁ hQ₁ _ _ (isMove_not_swap (T i) hs)
        simp only [letterWeightProd, List.map_cons, List.prod_cons, letterWeight, if_true, if_false] at ih1 ih2 ⊢
        simp only [Bool.false_eq_true, if_false, one_mul] at ih2 ⊢
        refine ⟨?_, ih2⟩
        rw [e, mul_left_comm, ih1]; ring
      · have e := hχ i Q hQ _ _ hs
        simp only [letterWeightProd, List.map_cons, List.prod_cons, letterWeight] at ih1 ih2 ⊢
        simp only [Bool.true_eq_false, if_false, if_true, one_mul] at ih2 ⊢
        refine ⟨by rw [ih1, e]; ring, fun hf => mul_ne_zero ?_ (ih2 hf)⟩
        intro h0
        exact hne Q₁ hQ₁ hf (by rw [e, h0, mul_zero])
    · obtain ⟨jj, -, h2, -, h4⟩ := hs
      have hΦs : (T i₀).Φ.symm ((T i₀).ι f) = (T i₀).ι f := by
        conv_lhs => rw [← hΦ]
        exact (T i₀).Φ.symm_apply_apply _
      have e : Q₁ f = Q f := by
        rw [h4, ← h2]; cases b
        · simp only [Bool.false_eq_true, if_false]; rw [hΦs]
        · simp only [if_true]; rw [hΦ]
      simp only [letterWeightProd, List.map_cons, List.prod_cons, letterWeight, one_mul] at ih1 ih2 ⊢
      exact ⟨by rw [ih1, e], ih2⟩

end

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianValues

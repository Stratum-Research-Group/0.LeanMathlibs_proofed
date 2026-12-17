import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.MoveChain
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianValueAlgebra
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussPointData
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.DenominatorInverse
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselSolutionMembership
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueBoundedSubring
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.AdmissibleOnIntegers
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
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField RealHahnSeriesField.C CoeffsInBaseField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.MoveChains hiding MoveChain LetterMove blockConstants moveChain_append moveChain_comp_algEquiv moveChain_inverseWord letterMove_flipLetter
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
universe u

section
variable {k K κ : Type u} [Field k] [Field K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k K]
  [Algebra k (OfResidueField κ)]
  {v : AbsoluteValue K ℝ} {I : Type*} {N : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] (T : ∀ i, GaussPointFamily k (E i) v N) (i₀ : I) {M : ℕ} (α₀ : Fin (M * N) → κ)
  (dv : Fin N → κ)

noncomputable def blockConstants (j : Fin M) : Fin N → OfResidueField κ := fun m => TeichmullerSeries.teichmullerHom (α₀ (finProdFinEquiv (j, m)))

def LetterMove : ((I × Bool) × Fin M) ⊕ Bool → (K →ₐ[k] OfResidueField κ) → (K →ₐ[k] OfResidueField κ) → Prop
  | .inl ((i, b), j), Q, Q' => (T i).IsMove b (blockConstants α₀ j) Q Q'
  | .inr b, Q, Q' => (T i₀).IsMove b (fun m => TeichmullerSeries.teichmullerHom (dv m)) Q Q'

def MoveChain (OK : (K →ₐ[k] OfResidueField κ) → Prop) :
    List (((I × Bool) × Fin M) ⊕ Bool) → (K →ₐ[k] OfResidueField κ) → (K →ₐ[k] OfResidueField κ) → Prop
  | [], Q, Q' => Q' = Q
  | x :: l, Q, Q' => ∃ Q₁, OK Q₁ ∧ LetterMove T i₀ α₀ dv x Q Q₁ ∧ MoveChain OK l Q₁ Q'

variable {T i₀ α₀ dv}

theorem letterMove_flipLetter {x : ((I × Bool) × Fin M) ⊕ Bool} {Q Q' : K →ₐ[k] OfResidueField κ}
    (h : LetterMove T i₀ α₀ dv x Q Q') : LetterMove T i₀ α₀ dv (flipLetter x) Q' Q := by
  rcases x with ⟨⟨i, b⟩, j⟩ | b
  · exact isMove_not_swap (T i) h
  · exact isMove_not_swap (T i₀) h

theorem moveChain_append {OK : (K →ₐ[k] OfResidueField κ) → Prop} (l₁ l₂ : List (((I × Bool) × Fin M) ⊕ Bool))
    (Q Q'' : K →ₐ[k] OfResidueField κ) : MoveChain T i₀ α₀ dv OK (l₁ ++ l₂) Q Q'' ↔
      ∃ Q', MoveChain T i₀ α₀ dv OK l₁ Q Q' ∧ MoveChain T i₀ α₀ dv OK l₂ Q' Q'' := by
  induction l₁ generalizing Q with
  | nil =>
    refine ⟨fun h => ⟨Q, rfl, h⟩, ?_⟩
    rintro ⟨Q', e, h⟩
    change Q' = Q at e
    subst e
    exact h
  | cons x l ih =>
    constructor
    · rintro ⟨Q₁, hOK, hs, hc⟩
      obtain ⟨Q', h1, h2⟩ := (ih Q₁).1 hc
      exact ⟨Q', ⟨Q₁, hOK, hs, h1⟩, h2⟩
    · rintro ⟨Q', ⟨Q₁, hOK, hs, h1⟩, h2⟩
      exact ⟨Q₁, hOK, hs, (ih Q₁).2 ⟨Q', h1, h2⟩⟩

theorem moveChain_inverseWord {OK : (K →ₐ[k] OfResidueField κ) → Prop} :
    ∀ (l : List (((I × Bool) × Fin M) ⊕ Bool)) (Q Q' : K →ₐ[k] OfResidueField κ), OK Q →
      MoveChain T i₀ α₀ dv OK l Q Q' → MoveChain T i₀ α₀ dv OK (inverseWord l) Q' Q
  | [], Q, Q', _, h => by rw [h]; rfl
  | x :: l, Q, Q', hQ, ⟨Q₁, hOK, hs, hc⟩ => by
    have ih := moveChain_inverseWord l Q₁ Q' hOK hc
    rw [inverseWord, List.map_cons, List.reverse_cons]
    exact (moveChain_append _ _ _ _).2 ⟨Q₁, ih, ⟨Q, hQ, letterMove_flipLetter hs, rfl⟩⟩

theorem moveChain_map {OK : (K →ₐ[k] OfResidueField κ) → Prop} (γ : OfResidueField κ ≃ₐ[k] OfResidueField κ) (hγ : ∀ x, ‖γ x‖ = ‖x‖)
    (hα : ∀ i, γ (TeichmullerSeries.teichmullerHom (α₀ i)) = TeichmullerSeries.teichmullerHom (α₀ i)) (hd : ∀ m, γ (TeichmullerSeries.teichmullerHom (dv m)) = TeichmullerSeries.teichmullerHom (dv m))
    (hOK : ∀ Q, OK Q → OK ((γ : OfResidueField κ →ₐ[k] OfResidueField κ).comp Q)) :
    ∀ (l : List (((I × Bool) × Fin M) ⊕ Bool)) (Q Q' : K →ₐ[k] OfResidueField κ),
      MoveChain T i₀ α₀ dv OK l Q Q' →
        MoveChain T i₀ α₀ dv OK l ((γ : OfResidueField κ →ₐ[k] OfResidueField κ).comp Q) ((γ : OfResidueField κ →ₐ[k] OfResidueField κ).comp Q')
  | [], Q, Q', h => by rw [h]; rfl
  | x :: l, Q, Q', ⟨Q₁, hOK₁, hs, hc⟩ => by
    refine ⟨_, hOK _ hOK₁, ?_, moveChain_map γ hγ hα hd hOK l Q₁ Q' hc⟩
    rcases x with ⟨⟨i, b⟩, j⟩ | b
    · exact isMove_comp_algEquiv (T i) hs γ hγ fun m => hα _
    · exact isMove_comp_algEquiv (T i₀) hs γ hγ hd

end

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianValues

import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.IntegersToAdmissibleSubring
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianValueAlgebra
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussPointData
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.DenominatorInverse
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselSolutionMembership
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueBoundedSubring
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
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField RealHahnSeriesField.C RealHahnSeriesField.coeff_C_zero RealHahnSeriesField.norm_C_le_one CoeffsInBaseField pointsOverValuation
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.MoveChains hiding GaussPointContext
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure hiding residueFieldAdjoin
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
universe u

variable {k₀ k K κ : Type u} [Field k₀] [Field k] [Field K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k K] [Algebra k₀ κ] [Algebra k (OfResidueField κ)] [hT : CompatibleResidueGround k₀ k κ]
  {v' : Valuation K ℝ≥0} {n : ℕ} {v : AbsoluteValue K ℝ}

namespace GaussPointData
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField RealHahnSeriesField.C RealHahnSeriesField.coeff_C_zero RealHahnSeriesField.norm_C_le_one CoeffsInBaseField pointsOverValuation
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.MoveChains hiding GaussPointContext
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.MoveChains.GaussPointContext hiding MapsIntegersToAdmissibleSubring valuation_integer_le_one isIsometricPoint_of_mem_pointsOverValuation mapsIntegersToAdmissibleSubring_of_isMove mapsIntegersToAdmissibleSubring_act_C_lastConstant
variable (G : GaussPointData k κ v v' n)

def IsAdmissibleOnIntegers (Q : K →ₐ[k] OfResidueField κ) : Prop := ∀ f, v f ≤ 1 → Q f ∈ G.admissibleSubring

include G in
theorem isIsometricPoint_of_mem_pointsOver {Q : K →ₐ[k] OfResidueField κ} (hQ : Q ∈ pointsOver k κ v) : ValuationAtlases.IsIsometricPoint v' Q := fun f => by
  ext; simp only [coe_nnnorm]; rw [hQ f, G.hv f]

include G in
theorem valuation_integer_le_one (a : v'.integer) : v (a : K) ≤ 1 := by rw [G.hv]; exact_mod_cast a.2

theorem isAdmissibleOnIntegers_act (ρ : ValuationAtlases.EntireLetter k v' (OfResidueField κ) 1) {Q : K →ₐ[k] OfResidueField κ} (hQ : Q ∈ pointsOver k κ v)
    (hg : G.IsAdmissibleOnIntegers Q) : G.IsAdmissibleOnIntegers (ρ.act Q ![TeichmullerSeries.teichmullerHom G.t₀]) := by
  intro f hf
  by_cases f0 : f = 0
  · rw [f0, map_zero]; exact G.admissibleSubring.zero_mem
  obtain ⟨c, -, g, hg', hact⟩ := ρ.hf f f0
  rw [hact Q _ (G.isIsometricPoint_of_mem_pointsOver hQ) (fun i => by fin_cases i; exact TeichmullerSeries.norm_teichmullerHom_le_one _)]
  have h1 : ∀ a, ‖ValuationAtlases.evalPoint (ValuationAtlases.restrictPoint Q v'.integer) ![TeichmullerSeries.teichmullerHom G.t₀] a‖ ≤ 1 := fun a =>
    norm_eval₂_le_one _ _ (fun r => by
      show ‖Q (r : K)‖ ≤ 1
      rw [hQ, G.hv]; exact_mod_cast r.2) (fun i => by fin_cases i; exact TeichmullerSeries.norm_teichmullerHom_le_one _) a
  have hadm : ValuationAtlases.IsAdmissiblePoint (ValuationAtlases.extendedMaximalIdeal v' v'.integer 1)
      (ValuationAtlases.evalPoint (ValuationAtlases.restrictPoint Q v'.integer) ![TeichmullerSeries.teichmullerHom G.t₀]) := by
    refine ⟨h1, fun a ha => norm_lt_one_of_mem_span _ _ h1 ?_ a ha⟩
    rintro s ⟨r, hr, rfl⟩
    show ‖eval₂ (ValuationAtlases.restrictPoint Q v'.integer) _ (MvPolynomial.C r)‖ < 1
    rw [eval₂_C]
    show ‖Q (r : K)‖ < 1
    rw [hQ, G.hv]; exact_mod_cast hr
  refine G.admissibleSubring.mul_mem (hg f hf) (G.isHenselianFunction_apply_mem (R := MvPolynomial (Fin 1) v'.integer) ⟨_, hg'⟩ _ hadm
    fun b => ?_)
  · show eval₂ (ValuationAtlases.restrictPoint Q v'.integer) ![TeichmullerSeries.teichmullerHom G.t₀] b ∈ G.admissibleSubring
    refine MvPolynomial.eval₂_mem (s := G.admissibleSubring) (fun m _ => ?_) fun i => ?_
    · show Q ((b.coeff m : v'.integer) : K) ∈ G.admissibleSubring
      exact hg _ (G.valuation_integer_le_one _)
    · fin_cases i; exact G.teichmullerHom_lastConstant_mem

theorem isAdmissibleOnIntegers_of_isMove {E : Type u} [NormedField E] [IsUltrametricDist E] [Algebra k E] {N : ℕ}
    (T : GaussPointFamily k E v N) (hH : T.HasHenselianShape) (b : Bool) {Q Q' : K →ₐ[k] OfResidueField κ} (hQ : Q ∈ pointsOver k κ v)
    (hg : G.IsAdmissibleOnIntegers Q) (hres : ∀ f, ‖Q f‖ ≤ 1 → (Q f).coeff 0 ∈ residueBound G.P₀ G.α₀) (e : Fin N → Fin n)
    (hmv : T.IsMove b (fun i => TeichmullerSeries.teichmullerHom (G.α₀ (e i))) Q Q') : G.IsAdmissibleOnIntegers Q' := by
  obtain ⟨j, hj1, hj2, hj3, hj4⟩ := hmv
  have hjQ : (j.comp T.ι : K →ₐ[k] OfResidueField κ) = Q := AlgHom.ext hj2
  have hja : (fun i => j (T.a i)) = fun i => TeichmullerSeries.teichmullerHom (G.α₀ (e i)) := funext hj3
  have hev : ∀ r : MvPolynomial (Fin N) K, (∀ m, v (r.coeff m) ≤ 1) →
      j (GenericTuple.evalAtFamilyPoint T r) ∈ G.residueBoundedSubring := fun r hr => by
    rw [GenericTuple.evalAtFamilyPoint_eq_eval₂, ResidueFieldOfClass.map_eval₂, hjQ, hja]
    refine MvPolynomial.eval₂_mem (fun m _ => G.mem_residueBoundedSubring_iff.2 ⟨hg _ (hr m), hres _ ((hQ _).trans_le (hr m))⟩)
      fun i => G.mem_residueBoundedSubring_iff.2 ⟨G.teichmullerHom_constants_mem _, ?_⟩
    rw [TeichmullerSeries.coeff_teichmullerHom_zero]
    exact le_sup_right (a := hT.residueFieldOfPoint G.P₀) (IntermediateField.subset_adjoin k₀ _ ⟨_, rfl⟩)
  have hadj : ∀ c ∈ IntermediateField.adjoin k (Set.range T.ι ∪ Set.range T.a), ‖c‖ ≤ 1 →
      j c ∈ G.residueBoundedSubring := fun c hc hn => by
    obtain ⟨p, q, hp, hq, hqn, rfl⟩ := GenericTuple.exists_eq_evalAtFamilyPoint_div T hc hn
    rw [map_div₀, div_eq_mul_inv]
    exact G.residueBoundedSubring.mul_mem (hev p hp) (G.inv_mem_residueBoundedSubring (hev q hq) (by rw [hj1, hqn]))
  intro f hf
  have hx : ‖(if b then T.Φ else T.Φ.symm) (T.ι f)‖ ≤ 1 := by
    rw [GenericTuple.norm_automorphism_or_symm_apply, T.norm_ι]; exact hf
  obtain ⟨θ, θ₀, Gp, P₁, P₂, hG, hP1, hP2, hθ₀, hθ₀n, hd, hroot, hder, hP2n, hxe⟩ := hH _ hx
  have hjθ : j θ ∈ G.residueBoundedSubring := by
    refine G.root_mem_residueBoundedSubring (P := Gp.map (j : E →+* OfResidueField κ)) (θ₀ := j θ₀) (fun i => ?_) (hadj _ hθ₀ hθ₀n)
      ?_ ?_ ?_
    · rw [Polynomial.coeff_map]; exact hadj _ (hG i).1 (hG i).2
    · rw [← map_sub]; show ‖j (θ - θ₀)‖ < 1; rw [hj1]; exact hd
    · rw [Polynomial.eval_map]
      show Gp.eval₂ (j : E →+* OfResidueField κ) ((j : E →+* OfResidueField κ) θ) = 0
      rw [Polynomial.eval₂_at_apply, hroot, map_zero]
    · rw [Polynomial.derivative_map, Polynomial.eval_map]
      show ‖(Polynomial.derivative Gp).eval₂ (j : E →+* OfResidueField κ) ((j : E →+* OfResidueField κ) θ)‖ = 1
      rw [Polynomial.eval₂_at_apply]
      show ‖j _‖ = 1
      rw [hj1, hder]
  have hpol : ∀ P : Polynomial E, (∀ i, P.coeff i ∈ IntermediateField.adjoin k
      (Set.range T.ι ∪ Set.range T.a) ∧ ‖P.coeff i‖ ≤ 1) → j (P.eval θ) ∈ G.residueBoundedSubring := fun P hP => by
    have e : j (P.eval θ) = (P.map (j : E →+* OfResidueField κ)).eval (j θ) := by
      rw [Polynomial.eval_map]
      exact (Polynomial.eval₂_at_apply (p := P) (j : E →+* OfResidueField κ) θ).symm
    rw [e]
    exact GenericTuple.eval_mem_of_coeff_mem G.residueBoundedSubring (fun i => by rw [Polynomial.coeff_map]; exact hadj _ (hP i).1 (hP i).2) hjθ
  rw [hj4, hxe, map_div₀, div_eq_mul_inv]
  exact (G.residueBoundedSubring.mul_mem (hpol P₁ hP1) (G.inv_mem_residueBoundedSubring (hpol P₂ hP2) (by rw [hj1, hP2n]))).1

end GaussPointData
end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianValues

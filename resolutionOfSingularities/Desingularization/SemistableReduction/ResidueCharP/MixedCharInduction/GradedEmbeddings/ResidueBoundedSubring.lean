import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AdmissibleSubringWithResidue
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianValueAlgebra
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussPointData
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.DenominatorInverse
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselSolutionMembership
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
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField RealHahnSeriesField.coeff_add RealHahnSeriesField.coeff_neg RealHahnSeriesField.coeff_zero CoeffsInBaseField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.MoveChains hiding GaussPointContext coeff_one_zero
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure hiding residueFieldAdjoin
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass hiding coeff_zero_eq_of_norm_sub_lt_one coeff_zero_mul
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
universe u

variable {k₀ k K κ : Type u} [Field k₀] [Field k] [Field K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k K] [Algebra k₀ κ] [Algebra k (OfResidueField κ)] [hT : CompatibleResidueGround k₀ k κ]
  {v' : Valuation K ℝ≥0} {n : ℕ} {v : AbsoluteValue K ℝ}

namespace GaussPointData
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField RealHahnSeriesField.coeff_add RealHahnSeriesField.coeff_neg RealHahnSeriesField.coeff_zero CoeffsInBaseField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.MoveChains hiding GaussPointContext coeff_one_zero
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.MoveChains.GaussPointContext hiding admissibleSubringResidueIn norm_le_one_of_mem_admissibleSubringResidueIn isHenselianFunction_apply_mem_admissibleSubring inv_mem_admissibleSubringResidueIn mem_admissibleSubringResidueIn_iff root_mem_admissibleSubringResidueIn
variable (G : GaussPointData k κ v v' n)

theorem isHenselianFunction_apply_mem {R : Type u} [CommRing R] {J : Ideal R} {g : (R →+* OfResidueField κ) → OfResidueField κ}
    (hg : ValuationAtlases.IsHenselianFunction J g) (πR : R →+* OfResidueField κ) (hπ : ValuationAtlases.IsAdmissiblePoint J πR) (hR : ∀ b, πR b ∈ G.admissibleSubring) :
    g πR ∈ G.admissibleSubring := by
  obtain ⟨a, p, z, -, hz⟩ := hg
  obtain ⟨y, hy, -⟩ := ValuationAtlases.IsHenselianFunction.existsUnique_isHenselSolution p πR hπ
  rw [hz πR hπ y hy]
  exact MvPolynomial.eval₂_mem (fun i _ => hR _) fun l => G.mem_of_isHenselSolution p πR hπ hR y hy l

def residueBoundedSubring : Subring (OfResidueField κ) where
  carrier := {x | x ∈ G.admissibleSubring ∧ x.coeff 0 ∈ residueBound G.P₀ G.α₀}
  one_mem' := ⟨G.admissibleSubring.one_mem, by rw [coeff_zero_one]; exact one_mem _⟩
  zero_mem' := ⟨G.admissibleSubring.zero_mem, by rw [TeichmullerSeries.coeff_zero]; exact zero_mem _⟩
  add_mem' := fun {a b} ha hb => ⟨G.admissibleSubring.add_mem ha.1 hb.1, by
    rw [TeichmullerSeries.coeff_zero_add_of_norm_le_one (G.norm_le_one_of_mem_admissibleSubring ha.1) (G.norm_le_one_of_mem_admissibleSubring hb.1)]; exact add_mem ha.2 hb.2⟩
  mul_mem' := fun {a b} ha hb => ⟨G.admissibleSubring.mul_mem ha.1 hb.1, by
    rw [Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.coeff_zero_mul (G.norm_le_one_of_mem_admissibleSubring ha.1) (G.norm_le_one_of_mem_admissibleSubring hb.1)]; exact mul_mem ha.2 hb.2⟩
  neg_mem' := fun {a} ha => ⟨G.admissibleSubring.neg_mem ha.1, by
    rw [TeichmullerSeries.coeff_zero_neg_of_norm_le_one (G.norm_le_one_of_mem_admissibleSubring ha.1)]; exact neg_mem ha.2⟩

theorem mem_residueBoundedSubring_iff {x : OfResidueField κ} : x ∈ G.residueBoundedSubring ↔ x ∈ G.admissibleSubring ∧ x.coeff 0 ∈ residueBound G.P₀ G.α₀ := Iff.rfl

theorem norm_le_one_of_mem_residueBoundedSubring {x : OfResidueField κ} (hx : x ∈ G.residueBoundedSubring) : ‖x‖ ≤ 1 := G.norm_le_one_of_mem_admissibleSubring hx.1

theorem inv_mem_residueBoundedSubring {x : OfResidueField κ} (hx : x ∈ G.residueBoundedSubring) (h1 : ‖x‖ = 1) : x⁻¹ ∈ G.residueBoundedSubring := by
  refine ⟨G.inv_mem hx.1 h1 hx.2, ?_⟩
  have hx0 : x ≠ 0 := by intro e; rw [e, norm_zero] at h1; exact zero_ne_one h1
  have hi : ‖x⁻¹‖ = 1 := by rw [norm_inv, h1, inv_one]
  have e : (x⁻¹).coeff 0 * x.coeff 0 = 1 := by
    rw [← Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.coeff_zero_mul hi.le h1.le, inv_mul_cancel₀ hx0, coeff_zero_one]
  rw [eq_inv_of_mul_eq_one_left e]
  exact (residueBound G.P₀ G.α₀).inv_mem hx.2

theorem root_mem_residueBoundedSubring {P : Polynomial (OfResidueField κ)} (hc : ∀ i, P.coeff i ∈ G.residueBoundedSubring) {θ θ₀ : OfResidueField κ}
    (hθ₀ : θ₀ ∈ G.residueBoundedSubring) (hd : ‖θ - θ₀‖ < 1) (hr : P.eval θ = 0)
    (h1 : ‖P.derivative.eval θ‖ = 1) : θ ∈ G.residueBoundedSubring := by
  have hcn : ∀ i, ‖P.coeff i‖ ≤ 1 := fun i => G.norm_le_one_of_mem_residueBoundedSubring (hc i)
  have hθ₀n := G.norm_le_one_of_mem_residueBoundedSubring hθ₀
  have hθn : ‖θ‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (θ - θ₀) θ₀
    rw [sub_add_cancel] at this
    exact this.trans (max_le hd.le hθ₀n)
  have hd₀m : P.derivative.eval θ₀ ∈ G.residueBoundedSubring :=
    GenericTuple.eval_mem_of_coeff_mem G.residueBoundedSubring (GenericTuple.derivative_coeff_mem G.residueBoundedSubring hc) hθ₀
  have hd₀ : ‖P.derivative.eval θ₀‖ = 1 := by
    rw [← h1]
    refine GenericTuple.norm_eq_of_norm_sub_lt ?_
    rw [h1]
    exact (GenericTuple.norm_eval_sub_eval_le (GenericTuple.norm_derivative_coeff_le_one hcn) hθn hθ₀n).trans_lt (by rwa [norm_sub_rev])
  have hu := G.inv_mem_residueBoundedSubring hd₀m hd₀
  have hPθ₀ : ‖P.eval θ₀‖ < 1 := by
    have := GenericTuple.norm_eval_sub_eval_le hcn hθn hθ₀n
    rw [hr, sub_zero, norm_sub_rev] at this
    exact this.trans_lt hd
  have hHle : ∀ x ∈ G.admissibleSubring, ‖x‖ ≤ 1 := fun x hx => G.norm_le_one_of_mem_admissibleSubring hx
  have hHc : ((P.coeffs : Set (OfResidueField κ))) ⊆ G.admissibleSubring := fun c hc' => by
    obtain ⟨m, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hc'
    exact (hc m).1
  set Gh := P.toSubring G.admissibleSubring hHc
  have hGh : ∀ x : G.admissibleSubring, ((Gh.eval x : G.admissibleSubring) : OfResidueField κ) = Polynomial.eval (x : OfResidueField κ) P := fun x => by
    rw [← Polynomial.map_toSubring P G.admissibleSubring hHc, Polynomial.eval_map]
    exact (Polynomial.eval₂_at_apply (p := Gh) G.admissibleSubring.subtype x).symm
  have hGh' : ∀ x : G.admissibleSubring, ((Gh.derivative.eval x : G.admissibleSubring) : OfResidueField κ) =
      Polynomial.eval (x : OfResidueField κ) (Polynomial.derivative P) := fun x => by
    rw [← Polynomial.map_toSubring P G.admissibleSubring hHc, Polynomial.derivative_map, Polynomial.eval_map]
    exact (Polynomial.eval₂_at_apply (p := Polynomial.derivative Gh) G.admissibleSubring.subtype x).symm
  have hθ₀H : θ₀ ∈ G.admissibleSubring := hθ₀.1
  have hu' : (Polynomial.eval θ₀ (Polynomial.derivative P))⁻¹ ∈ G.admissibleSubring := hu.1
  let p : ValuationAtlases.HenselSystem G.admissibleSubring (normLtOneIdeal G.admissibleSubring hHle) :=
    { m := 1
      G := fun _ => Polynomial.aeval (X 0 : MvPolynomial (Fin 1) G.admissibleSubring) Gh
      y₀ := fun _ => ⟨θ₀, hθ₀H⟩
      hG := fun _ => by
        show ‖((aeval (fun _ => (⟨θ₀, hθ₀H⟩ : G.admissibleSubring))
          (Polynomial.aeval (X 0 : MvPolynomial (Fin 1) G.admissibleSubring) Gh) : G.admissibleSubring) : OfResidueField κ)‖ < 1
        rw [aeval_def, eval₂_aeval_X_zero, Algebra.algebraMap_self, Polynomial.eval₂_id, hGh]
        exact hPθ₀
      hJ := ⟨⟨_, hu'⟩, by
        show ‖((⟨_, hu'⟩ * (ValuationAtlases.jacobian _ _).det - 1 : G.admissibleSubring) : OfResidueField κ)‖ < 1
        rw [Matrix.det_unique]
        simp only [ValuationAtlases.jacobian, pderiv_aeval_X_zero, Fin.default_eq_zero]
        rw [aeval_def, eval₂_aeval_X_zero, Algebra.algebraMap_self, Polynomial.eval₂_id]
        rw [AddSubgroupClass.coe_sub, Subring.coe_mul, OneMemClass.coe_one]
        rw [hGh', inv_mul_cancel₀ (by intro e; rw [e, norm_zero] at hd₀; exact zero_ne_one hd₀),
          sub_self, norm_zero]
        exact one_pos⟩ }
  have hadm : ValuationAtlases.IsAdmissiblePoint (normLtOneIdeal G.admissibleSubring hHle) G.admissibleSubring.subtype := ⟨fun x => hHle _ x.2, fun x hx => hx⟩
  have hsol : p.IsHenselSolution G.admissibleSubring.subtype fun _ => θ := by
    refine ⟨fun _ => ?_, fun _ => hd⟩
    show eval₂ G.admissibleSubring.subtype (fun _ => θ) (Polynomial.aeval (X 0 : MvPolynomial (Fin 1) G.admissibleSubring) Gh) = 0
    rw [eval₂_aeval_X_zero, ← Polynomial.eval_map, Polynomial.map_toSubring]
    exact hr
  have hθH := G.mem_of_isHenselSolution p G.admissibleSubring.subtype hadm (fun b => b.2) _ hsol 0
  exact ⟨hθH, by rw [Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.coeff_zero_eq_of_norm_sub_lt_one hd]; exact hθ₀.2⟩

end GaussPointData
end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianValues

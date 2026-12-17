import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AdmissibleHenselSolution
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianValueAlgebra
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussPointData
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.DenominatorInverse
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
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField CoeffsInBaseField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.MoveChains hiding GaussPointContext
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure hiding mapCoeff
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
universe u

variable {k₀ k K κ : Type u} [Field k₀] [Field k] [Field K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k K] [Algebra k₀ κ] [Algebra k (OfResidueField κ)] [hT : CompatibleResidueGround k₀ k κ]
  {v' : Valuation K ℝ≥0} {n : ℕ} {v : AbsoluteValue K ℝ}

namespace GaussPointData
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField CoeffsInBaseField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.MoveChains hiding GaussPointContext
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.MoveChains.GaussPointContext hiding henselSolution_mem_admissibleSubring
variable (G : GaussPointData k κ v v' n)

theorem mem_of_isHenselSolution {R : Type u} [CommRing R] {J : Ideal R} (p : ValuationAtlases.HenselSystem R J) (πR : R →+* OfResidueField κ)
    (hπ : ValuationAtlases.IsAdmissiblePoint J πR) (hR : ∀ b, πR b ∈ G.admissibleSubring) (y : Fin p.m → OfResidueField κ) (hy : p.IsHenselSolution πR y)
    (l : Fin p.m) : y l ∈ G.admissibleSubring := by
  classical
  obtain ⟨u, hu⟩ := p.hJ
  obtain ⟨S, hSG, hSy, hSu⟩ : ∃ S : Finset R, (∀ i, ∀ d ∈ (p.G i).support, (p.G i).coeff d ∈ S) ∧
      (∀ l, p.y₀ l ∈ S) ∧ u ∈ S :=
    ⟨(Finset.univ.biUnion fun i => (p.G i).support.image fun d => (p.G i).coeff d) ∪
      Finset.univ.image p.y₀ ∪ {u},
      fun i d hd => Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hd⟩)),
      fun l => Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ l))),
      Finset.mem_union_right _ (Finset.mem_singleton_self u)⟩
  obtain ⟨U₀, hU, hall⟩ := G.exists_isAdmissibleDenominator_isHenselianValue (S.image πR) (fun x hx => by
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hx; exact hR b)
  have hex : ∀ b ∈ S, ∃ (g : (MvPolynomial (Option (Fin (n + 1))) v'.integer →+* OfResidueField κ) → OfResidueField κ)
      (a : MvPolynomial (Option (Fin (n + 1))) v'.integer),
      ValuationAtlases.IsHenselianFunctionWithResidue (denominatorIdeal v' (rename Fin.castSucc U₀)) g a ∧ g (G.gaussPoint U₀) = πR b := fun b hb => by
    obtain ⟨g, ⟨a, hg⟩, e⟩ := hall _ (Finset.mem_image_of_mem πR hb)
    exact ⟨g, a, hg, e.symm⟩
  choose! gs as hgs using hex
  let T : (MvPolynomial (Option (Fin (n + 1))) v'.integer →+* OfResidueField κ) →
      (MvPolynomial S (MvPolynomial (Option (Fin (n + 1))) v'.integer) →+* OfResidueField κ) :=
    fun π => eval₂Hom π fun s => gs s.1 π
  let τ : MvPolynomial S (MvPolynomial (Option (Fin (n + 1))) v'.integer) →+*
      MvPolynomial (Option (Fin (n + 1))) v'.integer ⧸ denominatorIdeal v' (rename Fin.castSucc U₀) :=
    eval₂Hom (Ideal.Quotient.mk _) fun s => Ideal.Quotient.mk _ (as s.1)
  have hA : ∀ b a, Ideal.Quotient.mk (denominatorIdeal v' (rename Fin.castSucc U₀)) a =
      Ideal.Quotient.mk (denominatorIdeal v' (rename Fin.castSucc U₀)) b →
      ValuationAtlases.IsHenselianFunctionWithResidue (denominatorIdeal v' (rename Fin.castSucc U₀))
        (fun π : MvPolynomial (Option (Fin (n + 1))) v'.integer →+* OfResidueField κ => π b) a := fun b a h =>
    ValuationAtlases.IsHenselianFunction.isHenselianFunctionWithResidue_of_sub_mem (ValuationAtlases.IsHenselianFunction.isHenselianFunctionWithResidue_apply b) (by rw [← Ideal.Quotient.eq]; exact h.symm)
  have hT : ∀ b a, Ideal.Quotient.mk _ a = τ b →
      ValuationAtlases.IsHenselianFunctionWithResidue (denominatorIdeal v' (rename Fin.castSucc U₀)) (fun π => T π b) a := fun b a h => by
    have := ValuationAtlases.IsHenselianFunction.isHenselianFunctionWithResidue_eval₂ (A := MvPolynomial (Option (Fin (n + 1))) v'.integer) (F := OfResidueField κ)
      (I := denominatorIdeal v' (rename Fin.castSucc U₀)) (B := MvPolynomial (Option (Fin (n + 1))) v'.integer)
      (fun π => π) (Ideal.Quotient.mk _) hA (σ := S) (fun π s => gs s.1 π) (fun s => as s.1)
      (fun s => (hgs s.1 s.2).1) b a (by rw [h]; rfl)
    exact this
  let G' : Fin p.m → MvPolynomial (Fin p.m) (MvPolynomial S (MvPolynomial (Option (Fin (n + 1))) v'.integer)) :=
    fun i => ∑ d ∈ (p.G i).support.attach, monomial d.1 (X ⟨(p.G i).coeff d.1, hSG i d.1 d.2⟩)
  have hmap : ∀ i, MvPolynomial.map (T (G.gaussPoint U₀)) (G' i) = MvPolynomial.map πR (p.G i) := fun i => by
    calc MvPolynomial.map (T (G.gaussPoint U₀)) (G' i) =
        ∑ d ∈ (p.G i).support.attach, monomial d.1 (πR ((p.G i).coeff d.1)) := by
          simp only [G', map_sum, map_monomial]
          refine Finset.sum_congr rfl fun d _ => ?_
          congr 1
          show eval₂ _ _ (X _) = _
          rw [eval₂_X]
          exact (hgs _ (hSG i d.1 d.2)).2
      _ = ∑ d ∈ (p.G i).support, monomial d (πR ((p.G i).coeff d)) :=
          Finset.sum_attach _ (fun d => monomial d (πR ((p.G i).coeff d)))
      _ = MvPolynomial.map πR (p.G i) := by
          conv_rhs => rw [(p.G i).as_sum]
          rw [map_sum]; simp only [map_monomial]
  have hev : ∀ i (w : Fin p.m → OfResidueField κ), eval₂ (T (G.gaussPoint U₀)) w (G' i) = eval₂ πR w (p.G i) :=
    fun i w => by rw [← eval_map, hmap, eval_map]
  have hevd : ∀ i j (w : Fin p.m → OfResidueField κ),
      eval₂ (T (G.gaussPoint U₀)) w (pderiv j (G' i)) = eval₂ πR w (pderiv j (p.G i)) := fun i j w => by
    rw [← eval_map, ← pderiv_map, hmap, pderiv_map, eval_map]
  have hy₀ : ∀ l, ValuationAtlases.IsHenselianFunctionWithResidue (denominatorIdeal v' (rename Fin.castSucc U₀)) (fun π => gs (p.y₀ l) π)
      (as (p.y₀ l)) := fun l => (hgs _ (hSy l)).1
  have hy₀v : (fun l => gs (p.y₀ l) (G.gaussPoint U₀)) = fun l => πR (p.y₀ l) :=
    funext fun l => (hgs _ (hSy l)).2
  have hadm := G.isAdmissiblePoint_gaussPoint hU
  have hres : ∀ i, eval₂ τ (fun l => Ideal.Quotient.mk (denominatorIdeal v' (rename Fin.castSucc U₀))
      (as (p.y₀ l))) (G' i) = 0 := fun i => by
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (eval₂ τ (fun l =>
      Ideal.Quotient.mk (denominatorIdeal v' (rename Fin.castSucc U₀)) (as (p.y₀ l))) (G' i))
    have hf := ValuationAtlases.IsHenselianFunction.isHenselianFunctionWithResidue_eval₂ (A := MvPolynomial (Option (Fin (n + 1))) v'.integer) (F := OfResidueField κ)
      (I := denominatorIdeal v' (rename Fin.castSucc U₀))
      (B := MvPolynomial S (MvPolynomial (Option (Fin (n + 1))) v'.integer)) T τ hT
      (σ := Fin p.m) (fun π l => gs (p.y₀ l) π) (fun l => as (p.y₀ l)) hy₀ (G' i) r hr
    have hv : ‖eval₂ (T (G.gaussPoint U₀)) (fun l => gs (p.y₀ l) (G.gaussPoint U₀)) (G' i)‖ < 1 := by
      rw [hy₀v, hev, eval₂_comp_aeval]; exact hπ.2 _ (p.hG i)
    rw [← hr]; exact Ideal.Quotient.eq_zero_iff_mem.2 (G.mem_denominatorIdeal_of_norm_apply_gaussPoint_lt_one hU hf hv)
  have hunit : IsUnit (Matrix.det (Matrix.of fun i j => eval₂ τ (fun l =>
      Ideal.Quotient.mk (denominatorIdeal v' (rename Fin.castSucc U₀)) (as (p.y₀ l))) (pderiv j (G' i)))) := by
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (eval₂ τ (fun l =>
      Ideal.Quotient.mk (denominatorIdeal v' (rename Fin.castSucc U₀)) (as (p.y₀ l)))
      (Matrix.of fun i j => pderiv j (G' i)).det)
    have hdr : Matrix.det (Matrix.of fun i j => eval₂ τ (fun l =>
        Ideal.Quotient.mk (denominatorIdeal v' (rename Fin.castSucc U₀)) (as (p.y₀ l))) (pderiv j (G' i))) =
        Ideal.Quotient.mk _ r := by
      rw [hr, ← coe_eval₂Hom, RingHom.map_det]; rfl
    have hf := ValuationAtlases.IsHenselianFunction.isHenselianFunctionWithResidue_eval₂ (A := MvPolynomial (Option (Fin (n + 1))) v'.integer) (F := OfResidueField κ)
      (I := denominatorIdeal v' (rename Fin.castSucc U₀))
      (B := MvPolynomial S (MvPolynomial (Option (Fin (n + 1))) v'.integer)) T τ hT
      (σ := Fin p.m) (fun π l => gs (p.y₀ l) π) (fun l => as (p.y₀ l)) hy₀
      (Matrix.of fun i j => pderiv j (G' i)).det r hr
    have hprod := ValuationAtlases.IsHenselianFunction.isHenselianFunctionWithResidue_add (ValuationAtlases.IsHenselianFunction.isHenselianFunctionWithResidue_mul (hgs u hSu).1 hf)
      (ValuationAtlases.IsHenselianFunction.isHenselianFunctionWithResidue_neg (ValuationAtlases.IsHenselianFunction.isHenselianFunctionWithResidue_apply (I := denominatorIdeal v' (rename Fin.castSucc U₀)) (F := OfResidueField κ) 1))
    have hD : eval₂ (T (G.gaussPoint U₀)) (fun l => gs (p.y₀ l) (G.gaussPoint U₀))
        (Matrix.of fun i j => pderiv j (G' i)).det = πR (ValuationAtlases.jacobian p.G p.y₀).det := by
      rw [← coe_eval₂Hom, RingHom.map_det, RingHom.map_det]
      congr 1; ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, coe_eval₂Hom, hy₀v,
        hevd, eval₂_comp_aeval, ValuationAtlases.jacobian]
    have hv : ‖gs u (G.gaussPoint U₀) * eval₂ (T (G.gaussPoint U₀)) (fun l => gs (p.y₀ l) (G.gaussPoint U₀))
        (Matrix.of fun i j => pderiv j (G' i)).det + -(G.gaussPoint U₀) 1‖ < 1 := by
      rw [hD, (hgs u hSu).2, map_one, ← sub_eq_add_neg, ← map_mul, ← map_one πR, ← map_sub]
      exact hπ.2 _ hu
    have hm := G.mem_denominatorIdeal_of_norm_apply_gaussPoint_lt_one hU hprod hv
    rw [hdr]
    refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk _ (as u)) ?_
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (denominatorIdeal v' (rename Fin.castSucc U₀))), Ideal.Quotient.eq,
      mul_comm]
    simpa [sub_eq_add_neg] using hm
  obtain ⟨Y, hY1, hY2⟩ := ValuationAtlases.IsHenselianFunction.henselianFunctionHensel (A := MvPolynomial (Option (Fin (n + 1))) v'.integer)
    (F := OfResidueField κ) (I := denominatorIdeal v' (rename Fin.castSucc U₀)) _ T τ hT p.m G' (fun l => as (p.y₀ l))
    hres hunit
  have hsol : p.IsHenselSolution πR (Y (G.gaussPoint U₀)) := by
    refine ⟨fun i => by rw [← hev]; exact hY2 _ hadm i, fun l => ?_⟩
    have h1 := (ValuationAtlases.IsHenselianFunction.norm_sub_lt_one_and_norm_le_one (hY1 l) _ hadm).1
    have h2 := (ValuationAtlases.IsHenselianFunction.norm_sub_lt_one_and_norm_le_one (hy₀ l) _ hadm).1
    rw [(hgs _ (hSy l)).2] at h2
    have e : Y (G.gaussPoint U₀) l - πR (p.y₀ l) = (Y (G.gaussPoint U₀) l - G.gaussPoint U₀ (as (p.y₀ l))) +
        -(πR (p.y₀ l) - G.gaussPoint U₀ (as (p.y₀ l))) := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 (by rw [norm_neg]; exact h2))
  rw [(ValuationAtlases.IsHenselianFunction.existsUnique_isHenselSolution p πR hπ).unique hy hsol]
  exact ⟨U₀, hU, fun π => Y π l, ⟨_, hY1 l⟩, rfl⟩

end GaussPointData
end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianValues

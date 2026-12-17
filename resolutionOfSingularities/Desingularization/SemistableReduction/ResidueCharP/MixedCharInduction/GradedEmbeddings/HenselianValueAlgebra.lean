import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HenselianValues
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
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
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding IsHenselianValue RealHahnSeriesField hahnField_sphericallyComplete pointWithInverse
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.MoveChains hiding isAdmissiblePoint_pointWithInverse eval₂_restrictPoint_eq_evalAt isHenselianFunctionWithResidue_mul_denominator isHenselianValue_add isHenselianValue_mul_denominator isHenselianValue_mul isHenselianValue_neg isHenselianValue_pointWithInverse instCompleteSpaceRealHahnSeriesField mem_denominatorIdeal_of_norm_lt_one norm_apply_integer_le_one pointWithInverse_C pointWithInverse_mul_comp_mulDenominatorPullback pointWithInverse_X_none pointWithInverse_rename_some pointWithInverse_X_some
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure hiding evalAt evalAt_apply
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
universe u

section
variable {k K κ : Type u} [Field k] [Field K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k K] [Algebra k (OfResidueField κ)]
  {v' : Valuation K ℝ≥0} {n : ℕ}

theorem pointWithInverse_C (U : MvPolynomial (Fin n) v'.integer) (Q : K →ₐ[k] OfResidueField κ) (c : Fin n → OfResidueField κ)
    (a : v'.integer) : pointWithInverse v' U Q c (C a) = Q a := by
  simp [pointWithInverse, ValuationAtlases.restrictPoint]

theorem pointWithInverse_X_some (U : MvPolynomial (Fin n) v'.integer) (Q : K →ₐ[k] OfResidueField κ) (c : Fin n → OfResidueField κ)
    (i : Fin n) : pointWithInverse v' U Q c (X (some i)) = c i := by
  simp [pointWithInverse]

theorem pointWithInverse_X_none (U : MvPolynomial (Fin n) v'.integer) (Q : K →ₐ[k] OfResidueField κ) (c : Fin n → OfResidueField κ) :
    pointWithInverse v' U Q c (X none) = (eval₂ (ValuationAtlases.restrictPoint Q v'.integer) c U)⁻¹ := by
  simp [pointWithInverse]

theorem pointWithInverse_rename_some (U : MvPolynomial (Fin n) v'.integer) (Q : K →ₐ[k] OfResidueField κ) (c : Fin n → OfResidueField κ)
    (p : MvPolynomial (Fin n) v'.integer) :
    pointWithInverse v' U Q c (rename some p) = eval₂ (ValuationAtlases.restrictPoint Q v'.integer) c p := by
  rw [pointWithInverse, coe_eval₂Hom, eval₂_rename]
  rfl

theorem eval₂_restrictPoint_eq_evalAt (Q : K →ₐ[k] OfResidueField κ) (c : Fin n → OfResidueField κ) (p : MvPolynomial (Fin n) v'.integer) :
    eval₂ (ValuationAtlases.restrictPoint Q v'.integer) c p = Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalAt Q c (map v'.integer.subtype p) := by
  rw [Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalAt_apply, eval₂_map]; rfl

theorem norm_apply_integer_le_one {Q : K →ₐ[k] OfResidueField κ} (hQ : ∀ f, ‖Q f‖ = v' f) (a : v'.integer) :
    ‖Q (a : K)‖ ≤ 1 := by
  rw [hQ]; exact_mod_cast a.2

theorem isAdmissiblePoint_pointWithInverse {U : MvPolynomial (Fin n) v'.integer} {Q : K →ₐ[k] OfResidueField κ} {c : Fin n → OfResidueField κ}
    (hQ : ∀ f, ‖Q f‖ = v' f) (hc : ∀ i, ‖c i‖ ≤ 1)
    (hU : ‖eval₂ (ValuationAtlases.restrictPoint Q v'.integer) c U‖ = 1) : ValuationAtlases.IsAdmissiblePoint (denominatorIdeal v' U) (pointWithInverse v' U Q c) := by
  have hU0 : eval₂ (ValuationAtlases.restrictPoint Q v'.integer) c U ≠ 0 := by
    intro h; rw [h, norm_zero] at hU; exact zero_ne_one hU
  have h1 : ∀ a, ‖pointWithInverse v' U Q c a‖ ≤ 1 := by
    intro a
    refine norm_eval₂_le_one _ _ (fun r => norm_apply_integer_le_one hQ r) ?_ a
    rintro (_ | i)
    · simp [hU]
    · exact hc i
  refine ⟨h1, norm_lt_one_of_mem_span _ _ h1 ?_⟩
  rintro s (⟨r, hr, rfl⟩ | hs)
  · rw [pointWithInverse_C, hQ]; exact_mod_cast hr
  · rw [Set.mem_singleton_iff] at hs
    subst hs
    rw [map_sub, map_mul, pointWithInverse_X_none, pointWithInverse_rename_some, map_one, inv_mul_cancel₀ hU0, sub_self, norm_zero]
    exact one_pos

theorem mem_denominatorIdeal_of_norm_lt_one {U : MvPolynomial (Fin n) v'.integer} {P₀ : K →ₐ[k] OfResidueField κ} {c₀ : Fin n → OfResidueField κ}
    (hP : ∀ f, ‖P₀ f‖ = v' f) (g₀ : IsGaussPoint P₀ c₀)
    (hU : ‖eval₂ (ValuationAtlases.restrictPoint P₀ v'.integer) c₀ U‖ = 1)
    {a : MvPolynomial (Option (Fin n)) v'.integer} (ha : ‖pointWithInverse v' U P₀ c₀ a‖ < 1) :
    a ∈ denominatorIdeal v' U := by
  obtain ⟨N, p, e⟩ := exists_mul_pow_eq_rename_mod_denominatorIdeal U a
  set q := Ideal.Quotient.mk (denominatorIdeal v' U)
  have hA := isAdmissiblePoint_pointWithInverse (U := U) hP g₀.1 hU
  have hb : a * rename some U ^ N - rename some p ∈ denominatorIdeal v' U := by
    rw [← Ideal.Quotient.eq]; rw [map_mul, map_pow]; exact e
  have hUn : ‖pointWithInverse v' U P₀ c₀ (rename some U)‖ = 1 := by rw [pointWithInverse_rename_some]; exact hU
  have hpn : ‖pointWithInverse v' U P₀ c₀ (rename some p)‖ < 1 := by
    have e2 : pointWithInverse v' U P₀ c₀ (rename some p) = pointWithInverse v' U P₀ c₀ a * pointWithInverse v' U P₀ c₀ (rename some U) ^ N -
        pointWithInverse v' U P₀ c₀ (a * rename some U ^ N - rename some p) := by
      rw [map_sub, map_mul, map_pow]; ring
    rw [e2]
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ (by rw [norm_neg]; exact hA.2 _ hb))
    rw [norm_mul, norm_pow, hUn, one_pow, mul_one]; exact ha
  have hcoef : ∀ m, v' ((coeff m p : v'.integer) : K) < 1 := fun m => by
    have h1 := g₀.2 (map v'.integer.subtype p) m
    rw [coeff_map, hP] at h1
    have h2 : ‖eval₂ (P₀ : K →+* OfResidueField κ) c₀ (map v'.integer.subtype p)‖ < 1 := by
      rw [← Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalAt_apply, ← eval₂_restrictPoint_eq_evalAt, ← pointWithInverse_rename_some]; exact hpn
    exact_mod_cast h1.trans_lt h2
  have h0 : q (rename some p) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (rename_some_mem_denominatorIdeal U p hcoef)
  have hz : q (X none) * q (rename some U) = 1 := by
    rw [← map_mul, ← map_one q, Ideal.Quotient.eq]
    exact Ideal.subset_span (Or.inr rfl)
  have hu : IsUnit (q (rename some U) ^ N) :=
    (IsUnit.of_mul_eq_one (q (X none)) (by rw [mul_comm]; exact hz)).pow N
  rw [h0] at e
  have : q a = 0 := by
    have := congrArg (· * (hu.unit⁻¹ : (MvPolynomial (Option (Fin n)) v'.integer ⧸ denominatorIdeal v' U)ˣ).1) e
    simpa [mul_assoc] using this
  exact Ideal.Quotient.eq_zero_iff_mem.1 this

instance instCompleteSpaceOfResidueField (κ : Type u) [Field κ] [TeichmullerSeries.Parameters κ] : CompleteSpace (OfResidueField κ) :=
  SphericallyComplete.completeSpace_of_sphericallyComplete (ofResidueFieldSphericallyComplete κ)

section
variable {U : MvPolynomial (Fin n) v'.integer} {P₀ : K →ₐ[k] OfResidueField κ} {c₀ : Fin n → OfResidueField κ}

theorem isHenselianValue_pointWithInverse (a : MvPolynomial (Option (Fin n)) v'.integer) :
    IsHenselianValue v' U P₀ c₀ (pointWithInverse v' U P₀ c₀ a) := ⟨fun π => π a, ⟨a, ValuationAtlases.IsHenselianFunction.isHenselianFunctionWithResidue_apply a⟩, rfl⟩

theorem isHenselianValue_add {x y : OfResidueField κ} (hx : IsHenselianValue v' U P₀ c₀ x) (hy : IsHenselianValue v' U P₀ c₀ y) :
    IsHenselianValue v' U P₀ c₀ (x + y) := by
  obtain ⟨g, ⟨a, hg⟩, rfl⟩ := hx
  obtain ⟨g', ⟨b, hg'⟩, rfl⟩ := hy
  exact ⟨fun π => g π + g' π, ⟨a + b, ValuationAtlases.IsHenselianFunction.isHenselianFunctionWithResidue_add hg hg'⟩, rfl⟩

theorem isHenselianValue_mul {x y : OfResidueField κ} (hx : IsHenselianValue v' U P₀ c₀ x) (hy : IsHenselianValue v' U P₀ c₀ y) :
    IsHenselianValue v' U P₀ c₀ (x * y) := by
  obtain ⟨g, ⟨a, hg⟩, rfl⟩ := hx
  obtain ⟨g', ⟨b, hg'⟩, rfl⟩ := hy
  exact ⟨fun π => g π * g' π, ⟨a * b, ValuationAtlases.IsHenselianFunction.isHenselianFunctionWithResidue_mul hg hg'⟩, rfl⟩

theorem isHenselianValue_neg {x : OfResidueField κ} (hx : IsHenselianValue v' U P₀ c₀ x) : IsHenselianValue v' U P₀ c₀ (-x) := by
  obtain ⟨g, ⟨a, hg⟩, rfl⟩ := hx
  exact ⟨fun π => - g π, ⟨-a, ValuationAtlases.IsHenselianFunction.isHenselianFunctionWithResidue_neg hg⟩, rfl⟩

end

theorem pointWithInverse_comp_mulDenominatorPullback (U U' : MvPolynomial (Fin n) v'.integer) (Q : K →ₐ[k] OfResidueField κ) (c : Fin n → OfResidueField κ)
    (hU' : eval₂ (ValuationAtlases.restrictPoint Q v'.integer) c U' ≠ 0) :
    (pointWithInverse v' (U * U') Q c).comp (mulDenominatorPullback U') = pointWithInverse v' U Q c := by
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun o => ?_)
  · simp only [RingHom.comp_apply, mulDenominatorPullback_C, pointWithInverse_C]
  · rcases o with _ | i
    · simp only [RingHom.comp_apply, mulDenominatorPullback_X_none, map_mul, pointWithInverse_X_none, pointWithInverse_rename_some, eval₂_mul, mul_inv]
      rw [mul_assoc, inv_mul_cancel₀ hU', mul_one]
    · simp [mulDenominatorPullback, pointWithInverse]

theorem isHenselianFunctionWithResidue_mul_denominator (U U' : MvPolynomial (Fin n) v'.integer) {g : (MvPolynomial (Option (Fin n)) v'.integer →+* OfResidueField κ) → OfResidueField κ} {b}
    (hg : ValuationAtlases.IsHenselianFunctionWithResidue (denominatorIdeal v' U) g b) :
    ValuationAtlases.IsHenselianFunctionWithResidue (denominatorIdeal v' (U * U')) (fun π => g (π.comp (mulDenominatorPullback U'))) (mulDenominatorPullback U' b) := by
  have hC := ValuationAtlases.IsHenselianFunction.henselianFunctionComp (A := MvPolynomial (Option (Fin n)) v'.integer) (F := OfResidueField κ)
    (I := denominatorIdeal v' (U * U'))
  refine (hC _ (denominatorIdeal v' U) (fun π => π.comp (mulDenominatorPullback U')) ((Ideal.Quotient.mk _).comp (mulDenominatorPullback U'))
    (fun b a hab => ?_) (fun b hb => ?_)).2 g b _ hg rfl
  · refine ValuationAtlases.IsHenselianFunction.isHenselianFunctionWithResidue_of_sub_mem (ValuationAtlases.IsHenselianFunction.isHenselianFunctionWithResidue_apply (mulDenominatorPullback U' b)) ?_
    rw [← Ideal.Quotient.eq]; exact hab.symm
  · exact Ideal.Quotient.eq_zero_iff_mem.2 (mulDenominatorPullback_mem_denominatorIdeal_mul U U' hb)

theorem isHenselianValue_mul_of_eval₂_ne_zero {U U' : MvPolynomial (Fin n) v'.integer} {P₀ : K →ₐ[k] OfResidueField κ} {c₀ : Fin n → OfResidueField κ}
    (hU' : eval₂ (ValuationAtlases.restrictPoint P₀ v'.integer) c₀ U' ≠ 0) {x : OfResidueField κ} (hx : IsHenselianValue v' U P₀ c₀ x) :
    IsHenselianValue v' (U * U') P₀ c₀ x := by
  obtain ⟨g, ⟨b, hg⟩, rfl⟩ := hx
  refine ⟨_, ⟨_, isHenselianFunctionWithResidue_mul_denominator U U' hg⟩, ?_⟩
  simp only [pointWithInverse_comp_mulDenominatorPullback U U' P₀ c₀ hU']

end

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianValues

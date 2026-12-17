import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamilyData
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftAction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ChartPolynomialRing
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianAction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ThetaCoordinate
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselizationImage
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftActionHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftActionLaws
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianActionSubring
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussTupleMul
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftActionInverse
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.IsometricShiftAction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.AdjoinParams
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
open MvPolynomial
open IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianShiftAction
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding IsGoodShiftRadius PreservesGradedClass AreInverseLetters IsCoordShift StartingFamilyData
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction hiding ParamPolyRing StandingHypotheses maxIdealExtension ring_subset startingAction startingAction_add startingAction_algEquiv_comp hasSameLeadingTerms_startingAction isStartingAction_startingAction startingAction_apply_u startingAction_zero exists_isometric_algEquiv_eq_startingAction isGaussPoint_restrictPoint_of_isGaussTuple isGaussTuple_of_le isGaussTuple_mul_of_norm_eq_one le_sup_adjoin_simple le_adjoinParams isIsometricPoint_iff param_mem_adjoinParams mem_sup_adjoin_simple isClose_of_eq preservesValuation_iff shiftLetter exists_parameterFamily_startingFamilyData coord_mem_ring coord_mem_sup_adjoin adjoinValuation isIsometricPoint_adjoinValuation_val
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
universe u

variable {k κ : Type u} [Field k] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k (OfResidueField κ)] [IsAlgClosed (OfResidueField κ)]
  [CompleteSpace (OfResidueField κ)]

theorem isClose_of_eq {K : IntermediateField k (OfResidueField κ)} {P Q : K →ₐ[k] OfResidueField κ} (h : P = Q) :
    IsClose P Q := ⟨0, zero_lt_one, fun f => by simp [h]⟩

theorem exists_parameterFamily_extending_shiftAction (hBig : IsLargeExtension k (OfResidueField κ)) (hHenselizationIsImmediateField : HenselianValuations.HenselizationIsImmediateField k (OfResidueField κ) (normValuation (OfResidueField κ)))
    (hHF : ValuationChartsAndHenselization.HenselizationProperties k (OfResidueField κ) (normValuation (OfResidueField κ))) (hPS : ValuationCharts.ExistsUniquePointWithCoordinates k (OfResidueField κ) (normValuation (OfResidueField κ)))
    (hB : HenselianFunctionsForCompleteAlgClosed.{u})
    {K : IntermediateField k (OfResidueField κ)} (Ch : ValuationChart (normValuation (OfResidueField κ)) K) (j : Fin Ch.c)
    {θ : OfResidueField κ} {G : Polynomial (OfResidueField κ)} (hstd : Ch.IsStandardEtalePresentation θ G)
    {r : ℝ≥0} (hr0 : 0 < r) (hr1 : r < 1) (hgood : ShiftDiscInSameGradedClass Ch j r)
    (hne : ∀ P b Q, PreservesValuation (normValuation (OfResidueField κ)) P → IsGaussTuple (normValuation (OfResidueField κ)) P ![b] (fun _ => r) →
      IsChartTranslate Ch j P b Q → ¬ IsClose P Q)
    {N : ℕ} (a : Fin N → OfResidueField κ) (j₀ : Fin N) (ha : IsGaussTuple (normValuation (OfResidueField κ)) K.val a 1)
    {u : OfResidueField κ} (hu : IsGaussTuple (normValuation (OfResidueField κ)) (adjoinParams K a).val ![u] (fun _ => r))
    (hfin : Algebra.trdeg k (adjoinParams (K ⊔ k⟮u⟯) a) < Cardinal.aleph0)
    (hfin' : Algebra.trdeg k (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)) < Cardinal.aleph0) :
    ∃ (Φ : ParameterFamily (K ⊔ k⟮u⟯) a) (_ : EntireAdditiveLetterData Φ j₀), Φ.HasGroupLaw ∧ Φ.ActsTriviallyOnGraded ∧ Φ.g u = u ∧
      (∀ i, Φ.g (Ch.coord i) = Ch.coord i + if i = Sum.inr (Sum.inl j) then u * a j₀ else 0) ∧
      ∀ x : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)),
        Φ.g x = shiftAction (C := Ch) (j := j) (r := r) (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)).val
          (1 * a j₀) x := by
  have H : StandingHypotheses Ch j r u := ⟨hgood, isGaussTuple_of_le (le_adjoinParams K a) hu, hr0, hr1, hPS⟩
  have hS : ExistsUniqueHenselSolution (ValuationRingPoly K u) (OfResidueField κ) (maximalExtendedIdeal K u) := hB.1 _ _ _
  have hO : HenselianFunctionOverconvergent.{u} := henselianFunctionOverconvergent_of_henselianFunction hB
  obtain ⟨b0, hb0⟩ := hBig.gauss (K ⊔ k⟮u⟯) hfin' 1 (fun _ => 1) (fun _ => one_pos)
  have hgp : ∃ s₀ : Fin 1 → OfResidueField κ,
      Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussPoint (restrictPoint (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)).val (adjoinValuation K u).integer) s₀ :=
    ⟨b0, isGaussPoint_of_isGaussTuple_one hb0⟩
  obtain ⟨g, hg1, hga, hgh, hgK, hgsK⟩ := exists_isometric_algEquiv_shiftAction (Ch := Ch) (j := j) hBig hHenselizationIsImmediateField hHF H hstd hS ha hu
    hfin j₀
  let ℓ := shiftLetter hO hgp H 1 (Or.inl rfl) hstd hS
  let ℓi := shiftLetter hO hgp H (-1) (Or.inr rfl) hstd hS
  have hℓ : ∀ P s, ℓ.act P s = shiftAction (C := Ch) (j := j) (r := r) P (1 * s 0) := fun _ _ => rfl
  have hℓi : ∀ P s, ℓi.act P s = shiftAction (C := Ch) (j := j) (r := r) P (-1 * s 0) := fun _ _ => rfl
  have haj : ‖a j₀‖ = 1 := by
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) (ha.1 j₀)
    simpa [normValuation_apply] using this
  have n1 : ∀ {s : OfResidueField κ}, ‖s‖ ≤ 1 → ‖(1 : OfResidueField κ) * s‖ ≤ 1 := fun h => by rwa [one_mul]
  have n2 : ∀ {s : OfResidueField κ}, ‖s‖ ≤ 1 → ‖(-1 : OfResidueField κ) * s‖ ≤ 1 := fun h => by
    rwa [norm_mul, norm_neg, norm_one, one_mul]
  let Φ : ParameterFamily (K ⊔ k⟮u⟯) a := ⟨g, hg1, hga, hgh⟩
  have hmv : ∀ b a' (Q Q' : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)) →ₐ[k] OfResidueField κ),
      Φ.IsTranslate b a' Q Q' → Q' = (if b then ℓ else ℓi).act Q ![a' j₀] := by
    rintro b a' Q Q' ⟨J, hJ1, hJ2, hJ3, hJ4⟩
    have hJc : (J : OfResidueField κ →ₐ[k] OfResidueField κ).comp (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)).val = Q :=
      AlgHom.ext hJ2
    cases b
    · have e := shiftAction_comp_algEquiv (C := Ch) (j := j) (r := r) H isIsometricPoint_val (n2 haj.le) J hJ1
      rw [hJc, map_mul, map_neg, map_one, hJ3] at e
      refine AlgHom.ext fun f => ?_
      rw [hJ4]
      show J (g.symm f) = shiftAction (C := Ch) (j := j) (r := r) Q (-1 * a' j₀) f
      rw [e, hgsK f]
      rfl
    · have e := shiftAction_comp_algEquiv (C := Ch) (j := j) (r := r) H isIsometricPoint_val (n1 haj.le) J hJ1
      rw [hJc, map_mul, map_one, hJ3] at e
      refine AlgHom.ext fun f => ?_
      rw [hJ4]
      show J (g f) = shiftAction (C := Ch) (j := j) (r := r) Q (1 * a' j₀) f
      rw [e, hgK f]
      rfl
  have hgr : PreservesGradedClass ℓ := fun P s hP hs => hasSameLeadingTerms_shiftAction H hP (n1 (hs 0))
  have hinv : IsInverseLetter ℓ ℓi := fun P s hP hs => by
    refine ⟨?_, ?_⟩
    · rw [hℓi, hℓ, shiftAction_add H hP (n2 (hs 0)) (n1 (hs 0)),
        show (-1 : OfResidueField κ) * s 0 + 1 * s 0 = 0 by ring, shiftAction_zero H hP]
    · rw [hℓ, hℓi, shiftAction_add H hP (n1 (hs 0)) (n2 (hs 0)),
        show (1 : OfResidueField κ) * s 0 + -1 * s 0 = 0 by ring, shiftAction_zero H hP]
  have hadd : ∀ (P : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)) →ₐ[k] OfResidueField κ) (s t : OfResidueField κ),
      PreservesValuation (normValuation (OfResidueField κ)) P → ‖s‖ ≤ 1 → ‖t‖ ≤ 1 →
      IsClose (ℓ.act (ℓ.act P ![t]) ![s]) (ℓ.act P ![s + t]) := fun P s t hP hs ht => by
    refine isClose_of_eq ?_
    rw [hℓ, hℓ, hℓ]
    simp only [Matrix.cons_val_zero]
    rw [shiftAction_add H (isIsometricPoint_restrictValuation_iff.2 (over_normValuation_iff.1 hP)) (n1 hs) (n1 ht)]
    congr 1; ring
  have hne' : ¬ IsClose (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)).val
      (ℓ.act (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)).val ![a j₀]) := by
    rintro ⟨θ', hθ', hN⟩
    have hsh := (shiftAction_isShiftFixingAdjoined_and_hasSameLeadingTerms (C := Ch) (j := j) (r := r) H isIsometricPoint_val (n1 haj.le)).1.1
    have e1 : ((K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)).val).comp
        (IntermediateField.inclusion (le_sup_adjoin_simple u)) = K.val :=
      AlgHom.ext fun x => by simp [IntermediateField.coe_inclusion]
    have e2 : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)).val ⟨u, mem_sup_adjoin_simple u⟩ * (1 * a j₀) = u * a j₀ := by
      simp
    rw [e1, e2] at hsh
    refine hne K.val (u * a j₀) _ (over_normValuation_iff.2 fun _ => rfl)
      (isGaussTuple_mul_of_norm_eq_one (le_adjoinParams K a) (param_mem_adjoinParams K a j₀) haj hu) hsh ⟨θ', hθ', fun f => ?_⟩
    have := hN (IntermediateField.inclusion (le_sup_adjoin_simple u) f)
    simpa [hℓ, IntermediateField.coe_inclusion] using this
  have hnorm2 : ∀ (a' a'' : Fin N → OfResidueField κ),
      IsGaussTuple (normValuation (OfResidueField κ)) (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)).val (Fin.append a' a'') 1 →
      ‖a' j₀‖ ≤ 1 ∧ ‖a'' j₀‖ ≤ 1 := fun a' a'' hG => by
    have h1 := congrArg (fun x : ℝ≥0 => (x : ℝ)) (hG.1 (Fin.castAdd N j₀))
    have h2 := congrArg (fun x : ℝ≥0 => (x : ℝ)) (hG.1 (Fin.natAdd N j₀))
    simp only [Fin.append_left, Fin.append_right, normValuation_apply, coe_nnnorm, Pi.one_apply,
      NNReal.coe_one] at h1 h2
    exact ⟨h1.le, h2.le⟩
  have hgrp : Φ.HasGroupLaw := by
    refine ⟨0, fun _ => by simp, fun a' a'' hG Q₁ Q₂ Q₃ h1 h2 h3 => ?_⟩
    obtain ⟨ha', ha''⟩ := hnorm2 a' a'' hG
    have e1 := hmv true a' _ Q₁ h1
    have e2 := hmv true a'' Q₁ Q₂ h2
    have e3 := hmv true _ _ Q₃ h3
    simp only [↓reduceIte, hℓ, Matrix.cons_val_zero] at e1 e2 e3
    refine isClose_of_eq ?_
    rw [e2, e1, e3, shiftAction_add H isIsometricPoint_val (n1 ha'') (n1 ha')]
    congr 1
    simp only [Pi.zero_apply, ZeroMemClass.coe_zero, zero_mul, add_zero]
    ring
  have hgtr : Φ.ActsTriviallyOnGraded := fun f hf hf0 => by
    have h0 : (⟨f, hf⟩ : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ))) ≠ 0 := fun h =>
      hf0 (congrArg Subtype.val h)
    have := hasSameLeadingTerms_shiftAction (C := Ch) (j := j) (r := r) H isIsometricPoint_val (n1 haj.le) _ h0
    show ‖g f - f‖ < ‖f‖
    rw [show f = ((⟨f, hf⟩ : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ))) : OfResidueField κ) from rfl, hgK]
    exact this
  have hgu : Φ.g u = u := by
    show g u = u
    have := hgK ⟨u, mem_sup_adjoin_simple u⟩
    rw [shiftAction_generator H isIsometricPoint_val (n1 haj.le)] at this
    exact this
  have hgt : ∀ i, Φ.g (Ch.coord i) = Ch.coord i + if i = Sum.inr (Sum.inl j) then u * a j₀ else 0 := by
    intro i
    show g (Ch.coord i) = _
    have h1 := hgK ⟨Ch.coord i, coord_mem_sup_adjoin Ch u i⟩
    have h2 := (shiftAction_isShiftFixingAdjoined_and_hasSameLeadingTerms (C := Ch) (j := j) (r := r) H isIsometricPoint_val (n1 haj.le)).1.1.2 i
      ⟨Ch.coord i, ring_subset Ch (t_mem_ring Ch i)⟩ rfl
    have e : IntermediateField.inclusion (le_sup_adjoin_simple u) (⟨Ch.coord i, ring_subset Ch (t_mem_ring Ch i)⟩ : K) =
        (⟨Ch.coord i, coord_mem_sup_adjoin Ch u i⟩ : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ))) :=
      Subtype.ext (by simp [IntermediateField.coe_inclusion])
    simp only [AlgHom.comp_apply, e] at h2
    rw [show Ch.coord i = ((⟨Ch.coord i, coord_mem_sup_adjoin Ch u i⟩ : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ))) :
      OfResidueField κ) from rfl, h1, h2]
    simp
  exact ⟨Φ, ⟨ℓ, ℓi, fun b a' Q Q' _ h => hmv b a' Q Q' h, hgr, hinv, hadd, hne'⟩, hgrp, hgtr, hgu, hgt,
    hgK⟩

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianShiftAction

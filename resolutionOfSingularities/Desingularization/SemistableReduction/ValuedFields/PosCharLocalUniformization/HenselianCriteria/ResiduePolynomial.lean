import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselianCriteria.CoefficientLift
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.AlgebraicHenselian
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.ResidueFieldFiniteType
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.ResidueField
open IntermediateField MvPolynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ResidueLifting
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation

variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω}

lemma residue_mem_of_mem_integers (c : C) : Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w (c : Ω) ∈ liftingBase w C := by
  by_cases h : w (c : Ω) ≤ 1
  · exact Subfield.subset_closure ⟨(c : Ω), ⟨(⊥ : IntermediateField C Ω).algebraMap_mem c, h⟩, rfl⟩
  · have : Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w (c : Ω) = 0 := dif_neg h
    rw [this]; exact Subfield.zero_mem _

noncomputable def toResidueField (c : C) : liftingBase w C := ⟨Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w (c : Ω), residue_mem_of_mem_integers c⟩

variable {n : ℕ}

noncomputable def reductionModMaximalIdeal (Q : MvPolynomial (Fin n) C) : MvPolynomial (Fin n) (liftingBase w C) :=
  ∑ d ∈ Q.support, monomial d (toResidueField (w := w) (Q.coeff d))

lemma coeff_residuePolynomial (Q : MvPolynomial (Fin n) C) (d : Fin n →₀ ℕ) (hd : d ∈ Q.support) :
    (reductionModMaximalIdeal (w := w) Q).coeff d = toResidueField (Q.coeff d) := by
  classical
  rw [reductionModMaximalIdeal, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq', if_pos hd]

lemma aeval_residuePolynomial (Wb : Fin n → residueFieldKaehler w) (Q : MvPolynomial (Fin n) C) :
    aeval Wb (reductionModMaximalIdeal (w := w) Q) = ∑ d ∈ Q.support, Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w ((Q.coeff d : C) : Ω) * ∏ l, Wb l ^ d l := by
  rw [reductionModMaximalIdeal, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]; rfl

theorem linearIndependent_of_residue_linearIndependent (K : IntermediateField (liftingBase w C) (residueFieldKaehler w)) (Wb : Fin n → K)
    (hind : AlgebraicIndependent (liftingBase w C) Wb) (W : Fin n → Ω) (hW1 : ∀ l, w (W l) ≤ 1)
    (hWr : ∀ l, Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w (W l) = (Wb l : residueFieldKaehler w)) :
    ∀ Q : MvPolynomial (Fin n) C, (∀ d, w ((Q.coeff d : C) : Ω) ≤ 1) →
      (∃ d, w ((Q.coeff d : C) : Ω) = 1) → w (evalWeight C W Q) = 1 := by
  intro Q hQ ⟨d0, hd0⟩
  have h := TameExtensionCompatibility.ResidueReduction.residue_aeval_generators hW1 Q hQ
  refine TameExtensionCompatibility.ResidueReduction.valuation_eq_one_of_residue_ne_zero h.1 ?_
  rw [h.2]
  have hsupp : d0 ∈ Q.support := by
    rw [mem_support_iff]; intro h0; rw [h0] at hd0; simp at hd0
  have hne : reductionModMaximalIdeal (w := w) Q ≠ 0 := by
    intro h0
    have h1 := coeff_residuePolynomial (w := w) Q d0 hsupp
    rw [h0, MvPolynomial.coeff_zero_apply] at h1
    have h2 : Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w ((Q.coeff d0 : C) : Ω) = 0 := (congrArg Subtype.val h1).symm
    exact (TameExtensionCompatibility.ResidueReduction.residue_eq_zero_iff (hQ d0)).1 h2 |>.ne (by rw [hd0])
  have hne' : aeval Wb (reductionModMaximalIdeal (w := w) Q) ≠ 0 := fun h0 => hne (algebraicIndependent_iff.1 hind _ h0)
  intro h0
  apply hne'
  apply Subtype.ext
  rw [Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.aeval_coe, aeval_residuePolynomial, ZeroMemClass.coe_zero, ← h0]
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 1
  exact Finset.prod_congr rfl fun l _ => by rw [← hWr l]; rfl

theorem degree_eq_separableDegree (L : IntermediateField C Ω) {r s : ℕ} (hI : invariant w L r s 0)
    (K : IntermediateField (liftingBase w C) (residueFieldKaehler w)) (hK : K.toSubfield = residueFieldAt w L) (Wb : Fin n → K)
    (hind : AlgebraicIndependent (liftingBase w C) Wb)
    (halg : ∀ y : K, IsAlgebraic (adjoin (liftingBase w C) (Set.range Wb)) y)
    (W : Fin n → Ω) (hWL : ∀ l, W l ∈ L) (hW1 : ∀ l, w (W l) ≤ 1)
    (hWr : ∀ l, Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w (W l) = (Wb l : residueFieldKaehler w)) : n = s := by
  classical
  have hv : ∀ c : C, restrictExtension w L (algebraMap C L c) = restrictChart w C c := fun _ => rfl
  have hmem : ∀ a ∈ L, w a ≤ 1 → Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w a ∈ K := fun a ha h1 => by
    show Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w a ∈ K.toSubfield
    rw [hK]; exact Subfield.subset_closure ⟨a, ⟨ha, h1⟩, rfl⟩
  apply le_antisymm
  · obtain ⟨x', hx'⟩ := hI.1.1
    let W' : Fin n → L := fun l => ⟨W l, hWL l⟩
    have hW' : Desingularization.SemistableReduction.PositiveCharUniformization.IsResidueAlgIndependent (restrictChart w C) (restrictExtension w L) W' := by
      intro P h1 h2
      show w ((aeval W' P : L) : Ω) = 1
      rw [Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.aeval_coe]; exact linearIndependent_of_residue_linearIndependent K Wb hind W hW1 hWr P h1 h2
    have := AbhyankarInequality.card_le hv (AbhyankarInequality.trdeg_eq hI.2.2) hx' hW'
    omega
  · obtain ⟨W'', hW''⟩ := hI.2.1.1
    have hW''Ω : ∀ Q : MvPolynomial (Fin s) C, (∀ d, w ((Q.coeff d : C) : Ω) ≤ 1) →
        (∃ d, w ((Q.coeff d : C) : Ω) = 1) → w (evalWeight C (fun l => (W'' l : Ω)) Q) = 1 := fun Q h1 h2 => by
      have := hW'' Q h1 h2
      change w ((aeval W'' Q : L) : Ω) = 1 at this
      rw [Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.aeval_coe] at this; exact this
    have hW''1 : ∀ l, w ((W'' l : L) : Ω) ≤ 1 := fun l => (valuation_eq_one_of_residue w hW''Ω l).le
    let T : Fin s → K := fun l => ⟨Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w (W'' l : Ω), hmem _ (W'' l).2 (hW''1 l)⟩
    have hT : AlgebraicIndependent (liftingBase w C) T := by
      rw [algebraicIndependent_iff]
      intro P hP
      by_contra hP0
      obtain ⟨d0, hd0⟩ := MvPolynomial.ne_zero_iff.1 hP0
      have hc : w (((liftMvPolynomial P).coeff d0 : C) : Ω) = 1 := by
        rw [coeff_mvPolynomialLift]
        refine TameExtensionCompatibility.ResidueReduction.valuation_eq_one_of_residue_ne_zero (residue_coeffLift _).1 ?_
        change Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w _ ≠ 0
        rw [(residue_coeffLift _).2]; exact fun h => hd0 (Subtype.ext h)
      have h1 := hW''Ω (liftMvPolynomial P) (valuation_mvPolynomialLift_le P) ⟨d0, hc⟩
      have h2 := (residue_eval_mvPolynomialLift (fun l => (W'' l : Ω)) hW''1 P).2
      have h3 : (MvPolynomial.aeval (fun l => Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w (W'' l : Ω)) P : residueFieldKaehler w) = 0 := by
        have := congrArg Subtype.val hP
        rw [Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.aeval_coe] at this; exact this
      rw [h3] at h2
      exact (TameExtensionCompatibility.ResidueReduction.residue_eq_zero_iff (le_of_eq h1)).1 h2 |>.ne (by rw [h1])
    have : FaithfulSMul (liftingBase w C) K :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap (liftingBase w C) K).injective
    obtain ⟨f, hf, hfi⟩ := Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.RankResidueTranscendence.algebraicIndependent_residue_lift (Set.range Wb) T hT
      (fun i => isAlgebraic_adjoin_iff.1 (halg (T i)))
    choose g hg using hf
    have hginj : Function.Injective g := fun i j hij =>
      hfi.injective (by rw [← hg i, ← hg j, hij])
    simpa using Fintype.card_le_of_injective g hginj

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ResidueLifting

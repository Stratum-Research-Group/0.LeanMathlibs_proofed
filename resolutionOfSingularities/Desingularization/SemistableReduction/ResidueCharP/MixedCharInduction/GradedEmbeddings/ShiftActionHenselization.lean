import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingActionHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftAction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ChartPolynomialRing
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianAction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ThetaCoordinate
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselizationImage
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftActionLaws
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianActionSubring
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.AdjoinParams
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
open MvPolynomial
open IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianShiftAction
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction hiding ParamPolyRing liftedPoly StandingHypotheses maxIdealExtension le_adjoin_theta_coord ring_subset startingAction isStartingAction_startingAction startingAction_theta startingAction_apply_u e_mul_u_mem_sup_adjoin norm_e_mul_u_lt_one norm_e_mul_le_one mem_of_generators_mem le_sup_adjoin_simple sup_adjoin_le_adjoinParams param_mem_adjoinParams_sup mem_sup_adjoin_simple shiftedCoordEvalHom shiftedRootHenselSystem eval_map_shiftedCoordEvalHom_mem_maxIdealExtension exists_mul_derivative_eval_sub_one_mem_maxIdealExtension evalPoint_C evalPoint_X evalPoint_mem_adjoinParams apply_mem_henselization coord_mem_ring thetaInValuationRing theta_mem_sup_adjoin norm_theta_le_one theta_mem_ring startingAction_theta_mem_henselization coord_mem_sup_adjoin adjoinValuation isIsometricPoint_adjoinValuation_val
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
universe u

variable {k κ : Type u} [Field k] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k (OfResidueField κ)]
  {K : IntermediateField k (OfResidueField κ)} {Ch : ValuationChart (normValuation (OfResidueField κ)) K} {j : Fin Ch.c} {r : ℝ≥0}
  {u : OfResidueField κ} {e : OfResidueField κ} {θ : OfResidueField κ} {G : Polynomial (OfResidueField κ)}
  {N : ℕ} {a : Fin N → OfResidueField κ} [IsAlgClosed (OfResidueField κ)]

theorem evalPoint_mem_adjoinParams (b : OfResidueField κ) (hb : b ∈ adjoinParams (K ⊔ k⟮u⟯) a) (q : ValuationRingPoly K u) :
    evalPoint (restrictPoint (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)).val (adjoinValuation K u).integer) ![b] q ∈
      adjoinParams (K ⊔ k⟮u⟯) a := by
  induction q using MvPolynomial.induction_on with
  | C v => rw [evalPoint_C]; exact sup_adjoin_le_adjoinParams K u a v.1.2
  | add p q hp hq => rw [RingHom.map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, Subsingleton.elim i 0, evalPoint_X]; exact mul_mem hp hb

theorem shiftAction_theta_mem_henselization (hHenselizationIsImmediateField : HenselianValuations.HenselizationIsImmediateField k (OfResidueField κ) (normValuation (OfResidueField κ)))
    (hHF : ValuationChartsAndHenselization.HenselizationProperties k (OfResidueField κ) (normValuation (OfResidueField κ))) (H : StandingHypotheses Ch j r u) (he : e = 1 ∨ e = -1)
    (hstd : Ch.IsStandardEtalePresentation θ G)
    (hS : ExistsUniqueHenselSolution (ValuationRingPoly K u) (OfResidueField κ) (maximalExtendedIdeal K u)) (b : OfResidueField κ) (hb : b ∈ adjoinParams (K ⊔ k⟮u⟯) a)
    (hb1 : ‖b‖ ≤ 1) :
    shiftAction (C := Ch) (j := j) (r := r) (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)).val (e * b)
      ⟨θ, theta_mem_sup_adjoin Ch u hstd⟩ ∈ henselization (normValuation (OfResidueField κ)) (adjoinParams (K ⊔ k⟮u⟯) a) := by
  set L := adjoinParams (K ⊔ k⟮u⟯) a
  set π := evalPoint (restrictPoint (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)).val (adjoinValuation K u).integer) ![b]
  have hs : ‖(![b] : Fin 1 → OfResidueField κ) 0‖ ≤ 1 := hb1
  have h1 := shiftAction_theta (r := r) H he hstd hS _ ![b] isIsometricPoint_val hs
  change shiftAction _ (e * (![b] : Fin 1 → OfResidueField κ) 0) _ ∈ _
  rw [h1]
  have hAdm : IsAdmissiblePoint (maximalExtendedIdeal K u) π :=
    HenselSolutions.isAdmissiblePoint_evalPoint (adjoinValuation K u) (adjoinValuation K u).integer le_rfl _ (fun x => isIsometricPoint_val x.1) _
      (fun i => by rw [Subsingleton.elim i 0]; exact hb1)
  set Gp := (liftedPolynomial Ch hstd).map (shiftedEvalHom Ch j e (mul_generator_mem_sup_adjoin H he) (norm_mul_generator_lt_one H he).le)
  have hLh : (L : Set (OfResidueField κ)) ⊆ henselization (normValuation (OfResidueField κ)) L := (hHenselizationIsImmediateField L).2.1
  have hθπ : π (C (thetaInValuationRing Ch u hstd)) = θ := by rw [evalPoint_C]; rfl
  have hev : ∀ (p : Polynomial (ValuationRingPoly K u)) y, (p.map π).eval (π y) = π (p.eval y) := fun p y =>
    (ringHom_eval_eq_eval_map π p y).symm
  have hc1 : ∀ i, (Gp.map π).coeff i ∈ henselization (normValuation (OfResidueField κ)) L ∧ normValuation (OfResidueField κ) ((Gp.map π).coeff i) ≤ 1 :=
    fun i => by
      rw [Polynomial.coeff_map]
      refine ⟨hLh (evalPoint_mem_adjoinParams b hb _), ?_⟩
      rw [normValuation_apply, ← NNReal.coe_le_coe]; exact hAdm.1 _
  have hθL : θ ∈ L := sup_adjoin_le_adjoinParams K u a (theta_mem_sup_adjoin Ch u hstd)
  have hθ1 : normValuation (OfResidueField κ) θ ≤ 1 := by
    rw [normValuation_apply, ← NNReal.coe_le_coe]; exact norm_theta_le_one Ch hstd
  have hval : ‖(Gp.map π).eval θ‖ < 1 := by
    rw [← hθπ, hev]
    exact hAdm.2 _ (liftedPolynomial_map_shiftedEvalHom_eval_mem Ch j u hstd e (mul_generator_mem_sup_adjoin H he) (norm_mul_generator_lt_one H he))
  have hder : ‖(Polynomial.derivative (Gp.map π)).eval θ‖ = 1 := by
    obtain ⟨c, hc⟩ := exists_mul_derivative_eval_sub_one_mem Ch j u hstd e (mul_generator_mem_sup_adjoin H he) (norm_mul_generator_lt_one H he)
    rw [Polynomial.derivative_map, ← hθπ, hev]
    have h2 := hAdm.2 _ hc
    rw [RingHom.map_sub, map_mul, map_one] at h2
    have h3 : ‖π c * π ((Polynomial.derivative Gp).eval (C (thetaInValuationRing Ch u hstd)))‖ = 1 := by
      have := norm_eq_of_norm_sub_lt (a := π c * π ((Polynomial.derivative Gp).eval (C (thetaInValuationRing Ch u hstd))))
        (b := 1) (by rw [norm_one]; exact h2)
      rw [this, norm_one]
    rw [norm_mul] at h3
    have h4 := hAdm.1 c
    have h5 := hAdm.1 ((Polynomial.derivative Gp).eval (C (thetaInValuationRing Ch u hstd)))
    nlinarith [norm_nonneg (π c), norm_nonneg (π ((Polynomial.derivative Gp).eval (C (thetaInValuationRing Ch u hstd))))]
  obtain ⟨θ', hθ', hroot', hnear⟩ := (hHF L).2.2.1 (Gp.map π) θ hc1 (hLh hθL) hθ1 (by
    rw [normValuation_apply, normValuation_apply, ← NNReal.coe_lt_coe]
    simp only [coe_nnnorm, NNReal.coe_pow]
    rw [hder]; simpa using hval)
  have hnear' : ‖θ' - π (C (thetaInValuationRing Ch u hstd))‖ < 1 := by
    rw [hθπ]
    rw [normValuation_apply, normValuation_apply, ← NNReal.coe_lt_coe, coe_nnnorm, coe_nnnorm, hder] at hnear
    exact hnear
  unfold shiftedRootPresentation
  rw [henselRootOfPoint_eq hS π hAdm θ' hroot' hnear']
  exact hθ'

theorem algHom_mem_henselization_of_shiftAction (hHenselizationIsImmediateField : HenselianValuations.HenselizationIsImmediateField k (OfResidueField κ) (normValuation (OfResidueField κ)))
    (hHF : ValuationChartsAndHenselization.HenselizationProperties k (OfResidueField κ) (normValuation (OfResidueField κ))) (H : StandingHypotheses Ch j r u) (he : e = 1 ∨ e = -1)
    (hstd : Ch.IsStandardEtalePresentation θ G)
    (hS : ExistsUniqueHenselSolution (ValuationRingPoly K u) (OfResidueField κ) (maximalExtendedIdeal K u)) {b : OfResidueField κ} (hb : b ∈ adjoinParams (K ⊔ k⟮u⟯) a)
    (hb1 : ‖b‖ ≤ 1) (ψ : adjoinParams (K ⊔ k⟮u⟯) a →ₐ[k] OfResidueField κ)
    (hψ1 : ∀ x, ψ (IntermediateField.inclusion (sup_adjoin_le_adjoinParams K u a) x) =
      shiftAction (C := Ch) (j := j) (r := r) (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)).val (e * b) x)
    (hψ2 : ∀ i, ψ ⟨a i, param_mem_adjoinParams_sup K u a i⟩ = a i) (x : adjoinParams (K ⊔ k⟮u⟯) a) :
    ψ x ∈ henselization (normValuation (OfResidueField κ)) (adjoinParams (K ⊔ k⟮u⟯) a) := by
  obtain ⟨E, hE⟩ := (hHenselizationIsImmediateField (adjoinParams (K ⊔ k⟮u⟯) a)).1
  have hLE : ∀ y ∈ adjoinParams (K ⊔ k⟮u⟯) a, y ∈ E := fun y hy => by
    have := (hHenselizationIsImmediateField (adjoinParams (K ⊔ k⟮u⟯) a)).2.1 hy
    rw [← hE] at this; exact this
  have hEh : ∀ y, y ∈ E → y ∈ henselization (normValuation (OfResidueField κ)) (adjoinParams (K ⊔ k⟮u⟯) a) := fun y hy => by
    have : y ∈ (E : Set (OfResidueField κ)) := hy
    rwa [hE] at this
  have hhE : ∀ y, y ∈ henselization (normValuation (OfResidueField κ)) (adjoinParams (K ⊔ k⟮u⟯) a) → y ∈ E := fun y hy => by
    have : y ∈ (E : Set (OfResidueField κ)) := by rw [hE]; exact hy
    exact this
  refine hEh _ ?_
  have hKL : ∀ y ∈ K, y ∈ adjoinParams (K ⊔ k⟮u⟯) a := fun y hy => sup_adjoin_le_adjoinParams K u a (le_sup_adjoin_simple u hy)
  have huL : u ∈ adjoinParams (K ⊔ k⟮u⟯) a := sup_adjoin_le_adjoinParams K u a (mem_sup_adjoin_simple u)
  have hSubsetAdjoinParams : insert θ (range Ch.coord) ∪ insert u (range a) ⊆ (adjoinParams (K ⊔ k⟮u⟯) a : Set (OfResidueField κ)) := by
    rintro s (hs | hs)
    · rcases hs with hs | ⟨l, hs⟩
      · rw [hs]; exact hKL _ (ring_subset Ch (theta_mem_ring Ch hstd))
      · rw [← hs]; exact hKL _ (ring_subset Ch (t_mem_ring Ch l))
    · rcases hs with hs | ⟨i, hs⟩
      · rw [hs]; exact huL
      · rw [← hs]; exact param_mem_adjoinParams_sup K u a i
  have hMS : adjoinParams (K ⊔ k⟮u⟯) a ≤ adjoin k (insert θ (range Ch.coord) ∪ insert u (range a)) := by
    refine sup_le (sup_le ?_ ?_) ?_
    · exact (le_adjoin_theta_coord hstd).trans (adjoin.mono k _ _ subset_union_left)
    · exact adjoin_le_iff.2 fun y hy => by
        rw [mem_singleton_iff.1 hy]; exact subset_adjoin k _ (Or.inr (mem_insert _ _))
    · exact adjoin_le_iff.2 fun y hy => subset_adjoin k _ (Or.inr (Or.inr hy))
  have hs1 : ‖(e * b)‖ ≤ 1 := norm_mul_le_one H he hb1
  have heb : e * b ∈ adjoinParams (K ⊔ k⟮u⟯) a := by
    rcases he with he | he <;> rw [he]
    · simpa using hb
    · simpa using neg_mem hb
  have hK : ∀ y (hy : y ∈ K ⊔ k⟮u⟯) (hy' : y ∈ adjoinParams (K ⊔ k⟮u⟯) a),
      ψ ⟨y, hy'⟩ = shiftAction (C := Ch) (j := j) (r := r) (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)).val
        (e * b) ⟨y, hy⟩ := fun y hy hy' => hψ1 ⟨y, hy⟩
  refine algHom_mem_of_mem_on_generators hSubsetAdjoinParams hMS ψ (fun s hs => ?_) x
  rcases hs with hs | hs
  · rcases hs with hs | ⟨l, hs⟩
    · have hs' : s ∈ K ⊔ k⟮u⟯ := by rw [hs]; exact theta_mem_sup_adjoin Ch u hstd
      rw [hK s hs' _]
      have e1 : (⟨s, hs'⟩ : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ))) = ⟨θ, theta_mem_sup_adjoin Ch u hstd⟩ :=
        Subtype.ext hs
      rw [e1]
      exact hhE _ (shiftAction_theta_mem_henselization hHenselizationIsImmediateField hHF H he hstd hS b hb hb1)
    · have hs' : s ∈ K ⊔ k⟮u⟯ := by rw [← hs]; exact coord_mem_sup_adjoin Ch u l
      rw [hK s hs' _]
      have h1 := (shiftAction_isShiftFixingAdjoined_and_hasSameLeadingTerms (C := Ch) (j := j) (r := r) H isIsometricPoint_val hs1).1.1.2 l
        ⟨Ch.coord l, ring_subset Ch (t_mem_ring Ch l)⟩ rfl
      simp only [AlgHom.comp_apply] at h1
      have e1 : (⟨s, hs'⟩ : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ))) =
          IntermediateField.inclusion (le_sup_adjoin_simple u) ⟨Ch.coord l, ring_subset Ch (t_mem_ring Ch l)⟩ :=
        Subtype.ext (by simpa using hs.symm)
      rw [e1, h1]
      refine hLE _ (add_mem (hKL _ (ring_subset Ch (t_mem_ring Ch l))) ?_)
      split_ifs
      · exact mul_mem huL heb
      · exact zero_mem _
  · rcases hs with hs | ⟨i, hs⟩
    · have hs' : s ∈ K ⊔ k⟮u⟯ := by rw [hs]; exact mem_sup_adjoin_simple u
      rw [hK s hs' _]
      have e1 : (⟨s, hs'⟩ : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ))) = ⟨u, mem_sup_adjoin_simple u⟩ :=
        Subtype.ext hs
      rw [e1, shiftAction_generator H isIsometricPoint_val hs1]
      exact hLE _ huL
    · have e1 : (⟨s, hSubsetAdjoinParams (Or.inr (Or.inr ⟨i, hs⟩))⟩ : adjoinParams (K ⊔ k⟮u⟯) a) = ⟨a i, param_mem_adjoinParams_sup K u a i⟩ :=
        Subtype.ext hs.symm
      rw [e1, hψ2 i]
      exact hLE _ (param_mem_adjoinParams_sup K u a i)

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianShiftAction

import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HenselianActionSubring
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftAction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ChartPolynomialRing
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianAction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ThetaCoordinate
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftActionLaws
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
noncomputable section

open Set
open MvPolynomial
open IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianShiftAction
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction hiding ParamPolyRing mem_ring_of_eq_localizationAtCenter ActsThroughHenselianFunction ActsThroughHenselianFunction.add ActsThroughHenselianFunction.algebraMap ActsThroughHenselianFunction.mul ActsThroughHenselianFunction.neg ActsThroughHenselianFunction.coord ActsThroughHenselianFunction.theta ActsThroughHenselianFunction.adjoined ActsThroughHenselianFunction.complementCoord actsThroughHenselianFunction_of_mem_ring actsThroughHenselianFunction_of_mem_adjoin exists_henselianFunction_residue_one_of_ne_zero henselianActionSubring StandingHypotheses maxIdealExtension norm_algebraMap_hahnGroundValuationRing_le_one startingAction hasSameLeadingTerms_startingAction norm_e_mul_le_one isIsometricPoint_iff mem_closure_henselianActionSubring mem_sup_adjoin_simple evalPoint_C toValuationRing norm_u adjoinValuation adjoinValuation_apply isIsometricPoint_adjoinValuation_val
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
universe u

variable {k κ : Type u} [Field k] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k (OfResidueField κ)]
  {K : IntermediateField k (OfResidueField κ)} {Ch : ValuationChart (normValuation (OfResidueField κ)) K} {j : Fin Ch.c} {r : ℝ≥0}
  {u : OfResidueField κ} {e : OfResidueField κ} {θ : OfResidueField κ} {G : Polynomial (OfResidueField κ)}

def henselianActionSubring (Ch : ValuationChart (normValuation (OfResidueField κ)) K) (j : Fin Ch.c) (r : ℝ≥0) (u e : OfResidueField κ) : Subring (OfResidueField κ) where
  carrier := {x | ActsHenselianly Ch j r u e x}
  zero_mem' := by simpa using ActsHenselianly.algebraMap (Ch := Ch) (j := j) (r := r) (u := u) (e := e) 0 (by simp)
  one_mem' := by simpa using ActsHenselianly.algebraMap (Ch := Ch) (j := j) (r := r) (u := u) (e := e) 1 (by simp)
  add_mem' := fun hx hy => ActsHenselianly.add hx hy
  mul_mem' := fun hx hy => ActsHenselianly.mul hx hy
  neg_mem' := fun hx => ActsHenselianly.neg hx

section
variable (H : StandingHypotheses Ch j r u) (he : e = 1 ∨ e = -1)
  (hstd : Ch.IsStandardEtalePresentation θ G)
  (hS : ExistsUniqueHenselSolution (ValuationRingPoly K u) (OfResidueField κ) (maximalExtendedIdeal K u))
include H he hstd hS

theorem actsHenselianly_of_mem_adjoin {x : OfResidueField κ} (hx : x ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation (OfResidueField κ))) (insert θ (insert Ch.x0 (range Ch.coord)))) :
    ActsHenselianly Ch j r u e x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | ⟨l, rfl⟩
    · exact ActsHenselianly.theta H he hstd hS
    · exact ActsHenselianly.complementCoord H he
    · exact ActsHenselianly.coord H he l
  | algebraMap c => exact ActsHenselianly.algebraMap (c : k) (norm_algebraMap_le_one c)
  | add x y _ _ hx hy => exact hx.add hy
  | mul x y _ _ hx hy => exact hx.mul hy

theorem actsHenselianly_of_mem_ring {x : OfResidueField κ} (hx : x ∈ Ch.R) : ActsHenselianly Ch j r u e x := by
  rw [hstd.2.2.2.2.2, ValuationCharts.RootsNearChartPoints.baseAlgebra_sup_adjoin_eq Ch θ] at hx
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hx
  have hn : ‖h‖ = 1 := by simpa [normValuation_apply] using congrArg (fun x : ℝ≥0 => (x : ℝ)) h1
  rw [div_eq_mul_inv]
  exact (actsHenselianly_of_mem_adjoin H he hstd hS hg).mul ((actsHenselianly_of_mem_adjoin H he hstd hS hh).inv_of_norm_eq_one hn)

theorem mem_closure_henselianActionSubring {f : OfResidueField κ} (hf : f ∈ K ⊔ k⟮u⟯) :
    f ∈ Subfield.closure (henselianActionSubring Ch j r u e : Set (OfResidueField κ)) := by
  let S := Subfield.closure (henselianActionSubring Ch j r u e : Set (OfResidueField κ))
  have hS1 : ∀ x, ActsHenselianly Ch j r u e x → x ∈ S := fun x hx => Subfield.subset_closure hx
  let E : IntermediateField k (OfResidueField κ) :=
    S.toIntermediateField fun c => by
      by_cases hc : ‖Algebra.algebraMap k (OfResidueField κ) c‖ ≤ 1
      · exact hS1 _ (ActsHenselianly.algebraMap c hc)
      · have hci : ‖Algebra.algebraMap k (OfResidueField κ) c⁻¹‖ ≤ 1 := by
          rw [map_inv₀, norm_inv]; exact inv_le_one_of_one_le₀ (not_le.1 hc).le
        have := S.inv_mem (hS1 _ (ActsHenselianly.algebraMap (Ch := Ch) (j := j) (r := r) (u := u) (e := e) c⁻¹ hci))
        rwa [map_inv₀, inv_inv] at this
  have hKE : K ≤ E := by
    intro f hf
    obtain ⟨B, hB, hR⟩ := Ch.aff
    obtain ⟨g, hg, h, hh, rfl⟩ := (hB.2.2 f).1 hf
    exact div_mem (hS1 _ (actsHenselianly_of_mem_ring H he hstd hS (mem_ring_of_mem_subalgebra Ch hR hg)))
      (hS1 _ (actsHenselianly_of_mem_ring H he hstd hS (mem_ring_of_mem_subalgebra Ch hR hh)))
  have huE : k⟮u⟯ ≤ E := adjoin_le_iff.2 fun x hx => by
    rw [mem_singleton_iff.1 hx]; exact hS1 _ (ActsHenselianly.generator H he)
  exact (sup_le hKE huE) hf

end

theorem isIsometricPoint_val : IsIsometricPoint (adjoinValuation K u) (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)).val :=
  isIsometricPoint_restrictValuation_iff.2 fun _ => rfl

section
variable [CompleteSpace (OfResidueField κ)] [IsAlgClosed (OfResidueField κ)]
  (hO : HenselianFunctionOverconvergent.{u}) (hgp : ∃ s₀ : Fin 1 → OfResidueField κ,
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussPoint (restrictPoint (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)).val (adjoinValuation K u).integer) s₀)
  (H : StandingHypotheses Ch j r u) (he : e = 1 ∨ e = -1)
include hO hgp H he

theorem exists_unit_factor_of_actsHenselianly {y : OfResidueField κ} (hy : ActsHenselianly Ch j r u e y) (hy0 : y ≠ 0) :
    ∃ (hx : y ∈ K ⊔ k⟮u⟯) (g : (ValuationRingPoly K u →+* OfResidueField κ) → OfResidueField κ), IsHenselianFunctionWithResidue (maximalExtendedIdeal K u) g 1 ∧
      ∀ (P : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)) →ₐ[k] OfResidueField κ) (s : Fin 1 → OfResidueField κ),
        IsIsometricPoint (adjoinValuation K u) P → ‖s 0‖ ≤ 1 →
        shiftAction (C := Ch) (j := j) (r := r) P (e * s 0) ⟨y, hx⟩ = P ⟨y, hx⟩ * g (evalPoint (restrictPoint P (adjoinValuation K u).integer) s) := by
  obtain ⟨hx, hv, h, hh, hact⟩ := hy
  obtain ⟨s₀, hs₀⟩ := hgp
  set yV := toValuationRing y hx hv
  let f := fun π : ValuationRingPoly K u →+* OfResidueField κ => h π + -π (C yV)
  have hf : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction (maximalExtendedIdeal K u) f := ⟨_, IsHenselianFunction.isHenselianFunctionWithResidue_add hh (IsHenselianFunction.isHenselianFunctionWithResidue_neg (IsHenselianFunction.isHenselianFunctionWithResidue_apply (C yV)))⟩
  let P₀ := restrictPoint (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)).val (adjoinValuation K u).integer
  have hP₀ : ∀ x : (adjoinValuation K u).integer, ‖P₀ x‖₊ = adjoinValuation K u x := fun x => by
    ext; rw [adjoinValuation_apply]; rfl
  have hs0 : ‖s₀ 0‖ ≤ 1 := hs₀.1 0
  have hval := hact _ s₀ isIsometricPoint_val hs0
  have hsg := hasSameLeadingTerms_shiftAction (C := Ch) (j := j) (r := r) H isIsometricPoint_val (norm_mul_le_one H he hs0)
  have hy0' : (⟨y, hx⟩ : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ))) ≠ 0 := fun h0 =>
    hy0 (congrArg Subtype.val h0)
  have hθ : ‖f (evalPoint P₀ s₀)‖₊ < adjoinValuation K u yV := by
    rw [← NNReal.coe_lt_coe, coe_nnnorm, adjoinValuation_apply]
    have := hsg _ hy0'
    simp only [f, P₀] at this ⊢
    rw [← hval, evalPoint_C, ← sub_eq_add_neg]
    exact this
  have hu0 : ∃ x : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)), x ≠ 0 ∧ adjoinValuation K u x < 1 := by
    refine ⟨⟨u, mem_sup_adjoin_simple u⟩, fun h0 => ?_, ?_⟩
    · have h1 := norm_generator H he
      have h2 : u = 0 := congrArg Subtype.val h0
      rw [h2, norm_zero] at h1
      exact absurd H.r0 (by rw [← NNReal.coe_pos, ← h1]; exact lt_irrefl 0)
    · rw [← NNReal.coe_lt_coe, adjoinValuation_apply, NNReal.coe_one]
      change ‖u‖ < 1
      rw [norm_generator H he]; exact_mod_cast H.r1
  obtain ⟨ρ, hρ, hmain⟩ := hO (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)) (adjoinValuation K u) (OfResidueField κ) 1 f hf P₀ s₀ _ yV
    hP₀ hs₀ le_rfl hθ hu0
  obtain ⟨S, hS1, hS2⟩ := hmain 1 (by simpa using hρ)
  obtain ⟨f', hf', hf'eq⟩ := hS2 (adjoinValuation K u).integer le_rfl fun x hx => hS1 x hx
  refine ⟨hx, fun π => π 1 + f' π, ?_, fun P s hP hs => ?_⟩
  · simpa using IsHenselianFunction.isHenselianFunctionWithResidue_add (IsHenselianFunction.isHenselianFunctionWithResidue_apply (I := maximalExtendedIdeal K u) (F := OfResidueField κ) 1) hf'
  · have e1 := hf'eq (restrictPoint P (adjoinValuation K u).integer) s (fun x => hP x.1)
      (fun i => by rw [Subsingleton.elim i 0]; exact hs)
    have e2 : (restrictPoint P (adjoinValuation K u).integer).comp (Subring.inclusion (le_refl (adjoinValuation K u).integer)) =
        restrictPoint P (adjoinValuation K u).integer := RingHom.ext fun _ => rfl
    have e3 : (fun i => restrictPoint P (adjoinValuation K u).integer 1 * s i) = s := funext fun i => by simp
    rw [e2, e3] at e1
    simp only [f] at e1
    rw [evalPoint_C] at e1
    have e4 : restrictPoint P (adjoinValuation K u).integer yV = P ⟨y, hx⟩ := rfl
    rw [e4] at e1
    change h _ + -P ⟨y, hx⟩ = _ at e1
    beta_reduce
    rw [hact P s hP hs, map_one]
    linear_combination e1

end

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianShiftAction

import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ThetaCoordinate
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete

universe u

variable {k κ : Type u} [Field k] [Field κ] [Algebra k (AbsorbingWords.RealHahnSeriesField κ)]
  {K : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)} {Ch : ValuationChart (normValuation (AbsorbingWords.RealHahnSeriesField κ)) K} {j : Fin Ch.c} {r : ℝ≥0}
  {u : AbsorbingWords.RealHahnSeriesField κ} {e : AbsorbingWords.RealHahnSeriesField κ} {θ : AbsorbingWords.RealHahnSeriesField κ} {G : Polynomial (AbsorbingWords.RealHahnSeriesField κ)}

def henselianActionSubring (Ch : ValuationChart (normValuation (AbsorbingWords.RealHahnSeriesField κ)) K) (j : Fin Ch.c) (r : ℝ≥0) (u e : AbsorbingWords.RealHahnSeriesField κ) : Subring (AbsorbingWords.RealHahnSeriesField κ) where
  carrier := {x | ActsThroughHenselianFunction Ch j r u e x}
  zero_mem' := by simpa using ActsThroughHenselianFunction.algebraMap (Ch := Ch) (j := j) (r := r) (u := u) (e := e) 0 (by simp)
  one_mem' := by simpa using ActsThroughHenselianFunction.algebraMap (Ch := Ch) (j := j) (r := r) (u := u) (e := e) 1 (by simp)
  add_mem' := fun hx hy => ActsThroughHenselianFunction.add hx hy
  mul_mem' := fun hx hy => ActsThroughHenselianFunction.mul hx hy
  neg_mem' := fun hx => ActsThroughHenselianFunction.neg hx

section
variable (H : StandingHypotheses Ch j r u) (he : e = 1 ∨ e = -1)
  (hstd : Ch.IsStandardEtalePresentation θ G)
  (hS : ExistsUniqueHenselSolution (ParamPolyRing K u) (AbsorbingWords.RealHahnSeriesField κ) (maxIdealExtension K u))
include H he hstd hS

theorem actsThroughHenselianFunction_of_mem_adjoin {x : AbsorbingWords.RealHahnSeriesField κ} (hx : x ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation (AbsorbingWords.RealHahnSeriesField κ))) (insert θ (insert Ch.x0 (range Ch.coord)))) :
    ActsThroughHenselianFunction Ch j r u e x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | ⟨l, rfl⟩
    · exact ActsThroughHenselianFunction.theta H he hstd hS
    · exact ActsThroughHenselianFunction.complementCoord H he
    · exact ActsThroughHenselianFunction.coord H he l
  | algebraMap c => exact ActsThroughHenselianFunction.algebraMap (c : k) (norm_algebraMap_hahnGroundValuationRing_le_one c)
  | add x y _ _ hx hy => exact hx.add hy
  | mul x y _ _ hx hy => exact hx.mul hy

theorem actsThroughHenselianFunction_of_mem_ring {x : AbsorbingWords.RealHahnSeriesField κ} (hx : x ∈ Ch.R) : ActsThroughHenselianFunction Ch j r u e x := by
  rw [hstd.2.2.2.2.2, ValuationCharts.RootsNearChartPoints.baseAlgebra_sup_adjoin_eq Ch θ] at hx
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hx
  have hn : ‖h‖ = 1 := by simpa [normValuation_apply] using congrArg (fun x : ℝ≥0 => (x : ℝ)) h1
  rw [div_eq_mul_inv]
  exact (actsThroughHenselianFunction_of_mem_adjoin H he hstd hS hg).mul ((actsThroughHenselianFunction_of_mem_adjoin H he hstd hS hh).inv_of_norm_eq_one hn)

theorem mem_closure_henselianActionSubring {f : AbsorbingWords.RealHahnSeriesField κ} (hf : f ∈ K ⊔ k⟮u⟯) :
    f ∈ Subfield.closure (henselianActionSubring Ch j r u e : Set (AbsorbingWords.RealHahnSeriesField κ)) := by
  let S := Subfield.closure (henselianActionSubring Ch j r u e : Set (AbsorbingWords.RealHahnSeriesField κ))
  have hS1 : ∀ x, ActsThroughHenselianFunction Ch j r u e x → x ∈ S := fun x hx => Subfield.subset_closure hx
  let E : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ) :=
    S.toIntermediateField fun c => by
      by_cases hc : ‖algebraMap k (AbsorbingWords.RealHahnSeriesField κ) c‖ ≤ 1
      · exact hS1 _ (ActsThroughHenselianFunction.algebraMap c hc)
      · have hci : ‖algebraMap k (AbsorbingWords.RealHahnSeriesField κ) c⁻¹‖ ≤ 1 := by
          rw [map_inv₀, norm_inv]; exact inv_le_one_of_one_le₀ (not_le.1 hc).le
        have := S.inv_mem (hS1 _ (ActsThroughHenselianFunction.algebraMap (Ch := Ch) (j := j) (r := r) (u := u) (e := e) c⁻¹ hci))
        rwa [map_inv₀, inv_inv] at this
  have hKE : K ≤ E := by
    intro f hf
    obtain ⟨B, hB, hR⟩ := Ch.aff
    obtain ⟨g, hg, h, hh, rfl⟩ := (hB.2.2 f).1 hf
    exact div_mem (hS1 _ (actsThroughHenselianFunction_of_mem_ring H he hstd hS (mem_ring_of_eq_localizationAtCenter Ch hR hg)))
      (hS1 _ (actsThroughHenselianFunction_of_mem_ring H he hstd hS (mem_ring_of_eq_localizationAtCenter Ch hR hh)))
  have huE : k⟮u⟯ ≤ E := adjoin_le_iff.2 fun x hx => by
    rw [mem_singleton_iff.1 hx]; exact hS1 _ (ActsThroughHenselianFunction.adjoined H he)
  exact (sup_le hKE huE) hf

end

theorem isIsometricPoint_adjoinValuation_val : IsIsometricPoint (adjoinValuation K u) (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)).val :=
  isIsometricPoint_iff.2 fun _ => rfl

section
variable [CompleteSpace (AbsorbingWords.RealHahnSeriesField κ)] [IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ)]
  (hO : HenselianFunctionOverconvergent.{u}) (hgp : ∃ s₀ : Fin 1 → AbsorbingWords.RealHahnSeriesField κ,
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussPoint (restrictPoint (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)).val (adjoinValuation K u).integer) s₀)
  (H : StandingHypotheses Ch j r u) (he : e = 1 ∨ e = -1)
include hO hgp H he

theorem exists_henselianFunction_residue_one_of_ne_zero {y : AbsorbingWords.RealHahnSeriesField κ} (hy : ActsThroughHenselianFunction Ch j r u e y) (hy0 : y ≠ 0) :
    ∃ (hx : y ∈ K ⊔ k⟮u⟯) (g : (ParamPolyRing K u →+* AbsorbingWords.RealHahnSeriesField κ) → AbsorbingWords.RealHahnSeriesField κ), IsHenselianFunctionWithResidue (maxIdealExtension K u) g 1 ∧
      ∀ (P : (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)) →ₐ[k] AbsorbingWords.RealHahnSeriesField κ) (s : Fin 1 → AbsorbingWords.RealHahnSeriesField κ),
        IsIsometricPoint (adjoinValuation K u) P → ‖s 0‖ ≤ 1 →
        startingAction (C := Ch) (j := j) (r := r) P (e * s 0) ⟨y, hx⟩ = P ⟨y, hx⟩ * g (evalPoint (restrictPoint P (adjoinValuation K u).integer) s) := by
  obtain ⟨hx, hv, h, hh, hact⟩ := hy
  obtain ⟨s₀, hs₀⟩ := hgp
  set yV := toValuationRing y hx hv
  let f := fun π : ParamPolyRing K u →+* AbsorbingWords.RealHahnSeriesField κ => h π + -π (C yV)
  have hf : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction (maxIdealExtension K u) f := ⟨_, IsHenselianFunction.isHenselianFunctionWithResidue_add hh (IsHenselianFunction.isHenselianFunctionWithResidue_neg (IsHenselianFunction.isHenselianFunctionWithResidue_apply (C yV)))⟩
  let P₀ := restrictPoint (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)).val (adjoinValuation K u).integer
  have hP₀ : ∀ x : (adjoinValuation K u).integer, ‖P₀ x‖₊ = adjoinValuation K u x := fun x => by
    ext; rw [adjoinValuation_apply]; rfl
  have hs0 : ‖s₀ 0‖ ≤ 1 := hs₀.1 0
  have hval := hact _ s₀ isIsometricPoint_adjoinValuation_val hs0
  have hsg := hasSameLeadingTerms_startingAction (C := Ch) (j := j) (r := r) H isIsometricPoint_adjoinValuation_val (norm_e_mul_le_one H he hs0)
  have hy0' : (⟨y, hx⟩ : (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ))) ≠ 0 := fun h0 =>
    hy0 (congrArg Subtype.val h0)
  have hθ : ‖f (evalPoint P₀ s₀)‖₊ < adjoinValuation K u yV := by
    rw [← NNReal.coe_lt_coe, coe_nnnorm, adjoinValuation_apply]
    have := hsg _ hy0'
    simp only [f, P₀] at this ⊢
    rw [← hval, evalPoint_C, ← sub_eq_add_neg]
    exact this
  have hu0 : ∃ x : (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)), x ≠ 0 ∧ adjoinValuation K u x < 1 := by
    refine ⟨⟨u, mem_sup_adjoin_simple u⟩, fun h0 => ?_, ?_⟩
    · have h1 := norm_u H he
      have h2 : u = 0 := congrArg Subtype.val h0
      rw [h2, norm_zero] at h1
      exact absurd H.r0 (by rw [← NNReal.coe_pos, ← h1]; exact lt_irrefl 0)
    · rw [← NNReal.coe_lt_coe, adjoinValuation_apply, NNReal.coe_one]
      change ‖u‖ < 1
      rw [norm_u H he]; exact_mod_cast H.r1
  obtain ⟨ρ, hρ, hRhoSpec⟩ := hO (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)) (adjoinValuation K u) (AbsorbingWords.RealHahnSeriesField κ) 1 f hf P₀ s₀ _ yV
    hP₀ hs₀ le_rfl hθ hu0
  obtain ⟨S, hS1, hS2⟩ := hRhoSpec 1 (by simpa using hρ)
  obtain ⟨f', hf', hf'eq⟩ := hS2 (adjoinValuation K u).integer le_rfl fun x hx => hS1 x hx
  refine ⟨hx, fun π => π 1 + f' π, ?_, fun P s hP hs => ?_⟩
  · simpa using IsHenselianFunction.isHenselianFunctionWithResidue_add (IsHenselianFunction.isHenselianFunctionWithResidue_apply (I := maxIdealExtension K u) (F := AbsorbingWords.RealHahnSeriesField κ) 1) hf'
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

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction

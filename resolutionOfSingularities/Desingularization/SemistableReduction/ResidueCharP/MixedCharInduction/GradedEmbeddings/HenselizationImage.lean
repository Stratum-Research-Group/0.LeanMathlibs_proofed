import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HenselizationImage
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftAction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ChartPolynomialRing
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianAction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ThetaCoordinate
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
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction hiding mem_ring_of_eq_localizationAtCenter le_adjoin_theta_coord mem_of_generators_mem mem_henselization_map image_henselization_subset
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
universe u

variable {k κ : Type u} [Field k] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k (OfResidueField κ)]

theorem algHom_mem_of_mem_on_generators {M T : IntermediateField k (OfResidueField κ)} {S : Set (OfResidueField κ)} (hSM : S ⊆ M)
    (hMS : M ≤ adjoin k S) (ψ : M →ₐ[k] OfResidueField κ) (hS : ∀ s (hs : s ∈ S), ψ ⟨s, hSM hs⟩ ∈ T)
    (x : M) : ψ x ∈ T := by
  let E : IntermediateField k (OfResidueField κ) :=
    { carrier := {y | ∃ hy : y ∈ M, ψ ⟨y, hy⟩ ∈ T}
      mul_mem' := fun {a b} ⟨ha, ha'⟩ ⟨hb, hb'⟩ => ⟨mul_mem ha hb, by
        have e1 : (⟨a * b, mul_mem ha hb⟩ : M) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
        rw [e1, map_mul]; exact mul_mem ha' hb'⟩
      add_mem' := fun {a b} ⟨ha, ha'⟩ ⟨hb, hb'⟩ => ⟨add_mem ha hb, by
        have e1 : (⟨a + b, add_mem ha hb⟩ : M) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
        rw [e1, map_add]; exact add_mem ha' hb'⟩
      algebraMap_mem' := fun c => ⟨M.algebraMap_mem c, by
        have e1 : (⟨algebraMap k (OfResidueField κ) c, M.algebraMap_mem c⟩ : M) = algebraMap k M c := rfl
        rw [e1, AlgHom.commutes]; exact T.algebraMap_mem c⟩
      inv_mem' := fun a ⟨ha, ha'⟩ => ⟨inv_mem ha, by
        have e1 : (⟨a⁻¹, inv_mem ha⟩ : M) = (⟨a, ha⟩ : M)⁻¹ := rfl
        rw [e1, map_inv₀]; exact inv_mem ha'⟩ }
  have hSE : S ⊆ E := fun s hs => ⟨hSM hs, hS s hs⟩
  obtain ⟨_, hx'⟩ := (hMS.trans (adjoin_le_iff.2 hSE)) x.2
  exact hx'

variable {K : IntermediateField k (OfResidueField κ)} {Ch : ValuationChart (normValuation (OfResidueField κ)) K}

theorem le_adjoin_theta_coord {θ : OfResidueField κ} {G : Polynomial (OfResidueField κ)} (hstd : Ch.IsStandardEtalePresentation θ G) :
    K ≤ adjoin k (insert θ (range Ch.coord)) := by
  intro f hf
  obtain ⟨B, hB, hR⟩ := Ch.aff
  obtain ⟨g, hg, h, hh, rfl⟩ := (hB.2.2 f).1 hf
  have hx0 : Ch.x0 ∈ adjoin k (insert θ (range Ch.coord)) := by
    have h0 : ∏ i, Ch.x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => Ch.valIndep.1 i
    rw [eq_div_of_mul_eq h0 Ch.prod_eq]
    exact div_mem (IntermediateField.algebraMap_mem _ _)
      (prod_mem fun i _ => subset_adjoin k _ (Or.inr ⟨Sum.inl i, rfl⟩))
  have hadj : ∀ y ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation (OfResidueField κ))) (insert θ (insert Ch.x0 (range Ch.coord))),
      y ∈ adjoin k (insert θ (range Ch.coord)) := fun y hy => by
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with rfl | rfl | ⟨l, rfl⟩
      exacts [subset_adjoin k _ (Or.inl rfl), hx0, subset_adjoin k _ (Or.inr ⟨l, rfl⟩)]
    | algebraMap c => exact IntermediateField.algebraMap_mem _ (c : k)
    | add _ _ _ _ hx hy => exact add_mem hx hy
    | mul _ _ _ _ hx hy => exact mul_mem hx hy
  have key : ∀ x ∈ Ch.R, x ∈ adjoin k (insert θ (range Ch.coord)) := fun x hx => by
    rw [hstd.2.2.2.2.2, ValuationCharts.RootsNearChartPoints.baseAlgebra_sup_adjoin_eq Ch θ] at hx
    obtain ⟨g', hg', h', hh', -, rfl⟩ := hx
    exact div_mem (hadj _ hg') (hadj _ hh')
  exact div_mem (key _ (mem_ring_of_mem_subalgebra Ch hR hg)) (key _ (mem_ring_of_mem_subalgebra Ch hR hh))

theorem map_mem_henselization_map (g : OfResidueField κ ≃ₐ[k] OfResidueField κ) (hg : ∀ z, ‖g z‖ = ‖z‖)
    (F : IntermediateField k (OfResidueField κ)) {x : OfResidueField κ} (hx : x ∈ henselization (normValuation (OfResidueField κ)) F) :
    g x ∈ henselization (normValuation (OfResidueField κ)) (F.map (g : OfResidueField κ →ₐ[k] OfResidueField κ)) := by
  refine ⟨?_, fun ε hε => ?_⟩
  · have hsep : (minpoly F x).Separable := hx.1
    let e := IntermediateField.equivMap F (g : OfResidueField κ →ₐ[k] OfResidueField κ)
    have hq : ((minpoly F x).map (e : F →+* F.map (g : OfResidueField κ →ₐ[k] OfResidueField κ))).Separable :=
      hsep.map
    refine hq.of_dvd (minpoly.dvd _ _ ?_)
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have h0 : Polynomial.aeval x (minpoly F x) = 0 := minpoly.aeval F x
    have hc : ((algebraMap (F.map (g : OfResidueField κ →ₐ[k] OfResidueField κ)) (OfResidueField κ)).comp
        (e : F →+* F.map (g : OfResidueField κ →ₐ[k] OfResidueField κ))) =
        (g : OfResidueField κ →+* OfResidueField κ).comp (algebraMap F (OfResidueField κ)) := by
      ext y; rfl
    rw [hc]
    have h2 := Polynomial.hom_eval₂ (minpoly F x) (algebraMap F (OfResidueField κ)) (g : OfResidueField κ →+* OfResidueField κ) x
    rw [Polynomial.aeval_def] at h0
    rw [h0, map_zero] at h2
    exact h2.symm
  · obtain ⟨c, hc, hc'⟩ := hx.2 ε hε
    refine ⟨g c, ⟨c, hc, rfl⟩, ?_⟩
    rw [← map_sub, normValuation_apply]
    rw [normValuation_apply] at hc'
    have hn : ‖g (x - c)‖₊ = ‖x - c‖₊ := by ext; exact hg _
    rwa [hn]

theorem image_henselization_subset (hHenselizationIsImmediateField : HenselianValuations.HenselizationIsImmediateField k (OfResidueField κ) (normValuation (OfResidueField κ))) (g : OfResidueField κ ≃ₐ[k] OfResidueField κ)
    (hg : ∀ z, ‖g z‖ = ‖z‖) (L : IntermediateField k (OfResidueField κ))
    (hL : ∀ x ∈ L, g x ∈ henselization (normValuation (OfResidueField κ)) L) :
    g '' henselization (normValuation (OfResidueField κ)) L ⊆ henselization (normValuation (OfResidueField κ)) L := by
  rintro _ ⟨x, hx, rfl⟩
  have h1 := map_mem_henselization_map g hg L hx
  refine (hHenselizationIsImmediateField L).2.2.1 (L.map (g : OfResidueField κ →ₐ[k] OfResidueField κ)) ?_ h1
  rintro _ ⟨y, hy, rfl⟩
  exact hL y hy

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianShiftAction

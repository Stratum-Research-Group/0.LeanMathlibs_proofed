import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingActionExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ValuedFieldPropositions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.LocalUniformizationReductions
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete

universe u

variable {k κ : Type u} [Field k] [Field κ] [Algebra k (AbsorbingWords.RealHahnSeriesField κ)]

theorem mem_of_generators_mem {M T : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)} {S : Set (AbsorbingWords.RealHahnSeriesField κ)} (hSubsetM : S ⊆ M)
    (hMS : M ≤ adjoin k S) (ψ : M →ₐ[k] AbsorbingWords.RealHahnSeriesField κ) (hS : ∀ s (hs : s ∈ S), ψ ⟨s, hSubsetM hs⟩ ∈ T)
    (x : M) : ψ x ∈ T := by
  let E : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ) :=
    { carrier := {y | ∃ hy : y ∈ M, ψ ⟨y, hy⟩ ∈ T}
      mul_mem' := fun {a b} ⟨ha, ha'⟩ ⟨hb, hb'⟩ => ⟨mul_mem ha hb, by
        have : (⟨a * b, mul_mem ha hb⟩ : M) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
        rw [this, map_mul]; exact mul_mem ha' hb'⟩
      add_mem' := fun {a b} ⟨ha, ha'⟩ ⟨hb, hb'⟩ => ⟨add_mem ha hb, by
        have : (⟨a + b, add_mem ha hb⟩ : M) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
        rw [this, map_add]; exact add_mem ha' hb'⟩
      algebraMap_mem' := fun c => ⟨M.algebraMap_mem c, by
        have : (⟨algebraMap k (AbsorbingWords.RealHahnSeriesField κ) c, M.algebraMap_mem c⟩ : M) = algebraMap k M c := rfl
        rw [this, AlgHom.commutes]; exact T.algebraMap_mem c⟩
      inv_mem' := fun a ⟨ha, ha'⟩ => ⟨inv_mem ha, by
        have : (⟨a⁻¹, inv_mem ha⟩ : M) = (⟨a, ha⟩ : M)⁻¹ := rfl
        rw [this, map_inv₀]; exact inv_mem ha'⟩ }
  have hSubsetE : S ⊆ E := fun s hs => ⟨hSubsetM hs, hS s hs⟩
  obtain ⟨hx, hx'⟩ := (hMS.trans (adjoin_le_iff.2 hSubsetE)) x.2
  exact hx'

variable {K : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)} {Ch : ValuationChart (normValuation (AbsorbingWords.RealHahnSeriesField κ)) K}

theorem le_adjoin_theta_coord {θ : AbsorbingWords.RealHahnSeriesField κ} {G : Polynomial (AbsorbingWords.RealHahnSeriesField κ)} (hstd : Ch.IsStandardEtalePresentation θ G) :
    K ≤ adjoin k (insert θ (range Ch.coord)) := by
  intro f hf
  obtain ⟨B, hB, hR⟩ := Ch.aff
  obtain ⟨g, hg, h, hh, rfl⟩ := (hB.2.2 f).1 hf
  have hx0 : Ch.x0 ∈ adjoin k (insert θ (range Ch.coord)) := by
    have h0 : ∏ i, Ch.x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => Ch.valIndep.1 i
    rw [eq_div_of_mul_eq h0 Ch.prod_eq]
    exact div_mem (IntermediateField.algebraMap_mem _ _)
      (prod_mem fun i _ => subset_adjoin k _ (Or.inr ⟨Sum.inl i, rfl⟩))
  have hadj : ∀ y ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation (AbsorbingWords.RealHahnSeriesField κ))) (insert θ (insert Ch.x0 (range Ch.coord))),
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
  exact div_mem (key _ (mem_ring_of_eq_localizationAtCenter Ch hR hg)) (key _ (mem_ring_of_eq_localizationAtCenter Ch hR hh))

theorem mem_henselization_map (g : AbsorbingWords.RealHahnSeriesField κ ≃ₐ[k] AbsorbingWords.RealHahnSeriesField κ) (hg : ∀ z, ‖g z‖ = ‖z‖)
    (F : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)) {x : AbsorbingWords.RealHahnSeriesField κ} (hx : x ∈ henselization (normValuation (AbsorbingWords.RealHahnSeriesField κ)) F) :
    g x ∈ henselization (normValuation (AbsorbingWords.RealHahnSeriesField κ)) (F.map (g : AbsorbingWords.RealHahnSeriesField κ →ₐ[k] AbsorbingWords.RealHahnSeriesField κ)) := by
  refine ⟨?_, fun ε hε => ?_⟩
  · have hsep : (minpoly F x).Separable := hx.1
    let e := IntermediateField.equivMap F (g : AbsorbingWords.RealHahnSeriesField κ →ₐ[k] AbsorbingWords.RealHahnSeriesField κ)
    have hq : ((minpoly F x).map (e : F →+* F.map (g : AbsorbingWords.RealHahnSeriesField κ →ₐ[k] AbsorbingWords.RealHahnSeriesField κ))).Separable :=
      hsep.map
    refine hq.of_dvd (minpoly.dvd _ _ ?_)
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have h0 : Polynomial.aeval x (minpoly F x) = 0 := minpoly.aeval F x
    have : ((algebraMap (F.map (g : AbsorbingWords.RealHahnSeriesField κ →ₐ[k] AbsorbingWords.RealHahnSeriesField κ)) (AbsorbingWords.RealHahnSeriesField κ)).comp
        (e : F →+* F.map (g : AbsorbingWords.RealHahnSeriesField κ →ₐ[k] AbsorbingWords.RealHahnSeriesField κ))) =
        (g : AbsorbingWords.RealHahnSeriesField κ →+* AbsorbingWords.RealHahnSeriesField κ).comp (algebraMap F (AbsorbingWords.RealHahnSeriesField κ)) := by
      ext y; rfl
    rw [this]
    have h2 := Polynomial.hom_eval₂ (minpoly F x) (algebraMap F (AbsorbingWords.RealHahnSeriesField κ)) (g : AbsorbingWords.RealHahnSeriesField κ →+* AbsorbingWords.RealHahnSeriesField κ) x
    rw [Polynomial.aeval_def] at h0
    rw [h0, map_zero] at h2
    exact h2.symm
  · obtain ⟨c, hc, hc'⟩ := hx.2 ε hε
    refine ⟨g c, ⟨c, hc, rfl⟩, ?_⟩
    rw [← map_sub, normValuation_apply]
    rw [normValuation_apply] at hc'
    have : ‖g (x - c)‖₊ = ‖x - c‖₊ := by ext; exact hg _
    rwa [this]

theorem image_henselization_subset (hHenselizationIsImmediateField : HenselianValuations.HenselizationIsImmediateField k (AbsorbingWords.RealHahnSeriesField κ) (normValuation (AbsorbingWords.RealHahnSeriesField κ))) (g : AbsorbingWords.RealHahnSeriesField κ ≃ₐ[k] AbsorbingWords.RealHahnSeriesField κ)
    (hg : ∀ z, ‖g z‖ = ‖z‖) (L : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ))
    (hL : ∀ x ∈ L, g x ∈ henselization (normValuation (AbsorbingWords.RealHahnSeriesField κ)) L) :
    g '' henselization (normValuation (AbsorbingWords.RealHahnSeriesField κ)) L ⊆ henselization (normValuation (AbsorbingWords.RealHahnSeriesField κ)) L := by
  rintro _ ⟨x, hx, rfl⟩
  have h1 := mem_henselization_map g hg L hx
  refine (hHenselizationIsImmediateField L).2.2.1 (L.map (g : AbsorbingWords.RealHahnSeriesField κ →ₐ[k] AbsorbingWords.RealHahnSeriesField κ)) ?_ h1
  rintro _ ⟨y, hy, rfl⟩
  exact hL y hy

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction

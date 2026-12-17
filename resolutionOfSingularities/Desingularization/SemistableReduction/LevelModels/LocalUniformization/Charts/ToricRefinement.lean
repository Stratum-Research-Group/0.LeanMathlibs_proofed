import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ToricRefinement.BoundedMonomialRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.HenselizationDescentProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartRefinementMonomial
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ValuedFieldPropositions
open scoped NNReal
universe u

namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.GroundToricRefinement

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {K : IntermediateField k Ω}

theorem exists_chartRescaling_isAdaptedMonomial_of_lt_one (hk : type_of% (Or.resolve_left (_ : HenselianValuations.IsAdmissibleBase k Ω w) _)) (C : ValuationChart w K)
    (Ψ : Finset Ω) (hΨ : ∀ ψ ∈ Ψ, C.IsMonomial ψ) (δ : ℝ≥0) (hδ : δ < 1) :
    ∃ D : ChartRescaling C, (∀ ψ ∈ Ψ, D.rescaledChart.IsAdaptedMonomial ψ) ∧ (∀ i, δ ≤ w (D.x' i)) ∧ δ ≤ w D.x0' := by
  have : IsAlgClosed k := hk.1
  have hπ0 : 0 < w (algebraMap k Ω C.π) := by
    rw [pos_iff_ne_zero, Valuation.ne_zero_iff]; exact (map_ne_zero _).2 C.pi_ne
  have hd := denseGroundValues_of_valuation_lt_one hπ0 C.pi_lt
  obtain ⟨t, ht, ht1, htQ⟩ := exists_lt_one_forall_mem_finset (Q := IsBoundedMonomial C) Ψ (fun ψ hψ => exists_isBoundedMonomial_of_isMonomial C (hΨ ψ hψ)) (max δ (1 / 2))
    (max_lt hδ (by norm_num))
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ((le_max_right δ (1 / 2)).trans ht)
  have pick : ∀ z : Ω, z ≠ 0 → w z < 1 → ∃ γ : k, γ ≠ 0 ∧ w z < w (algebraMap k Ω γ) ∧
      w (algebraMap k Ω γ) ≤ 1 ∧ t ≤ w z / w (algebraMap k Ω γ) := by
    intro z hz hz1
    have hz0 : 0 < w z := by rw [pos_iff_ne_zero, Valuation.ne_zero_iff]; exact hz
    have hlt : w z < min 1 (w z / t) :=
      lt_min hz1 (by rw [lt_div_iff₀ ht0]; exact mul_lt_of_lt_one_right hz0 ht1)
    obtain ⟨γ, hγ, h1, h2⟩ := hd (w z) (min 1 (w z / t)) hz0 hlt (min_le_left _ _)
    refine ⟨γ, hγ, h1, (h2.trans_le (min_le_left _ _)).le, ?_⟩
    rw [le_div_iff₀ (hz0.trans h1), mul_comm]
    exact ((lt_div_iff₀ ht0).1 (h2.trans_le (min_le_right _ _))).le
  have hx0 : C.x0 ≠ 0 := left_ne_zero_of_mul (by rw [C.prod_eq]; exact (map_ne_zero _).2 C.pi_ne)
  choose γ hγ using fun i => pick (C.x i) (C.valIndep.1 i) (C.x_mem i).2
  obtain ⟨γ₀, h0⟩ := pick C.x0 hx0 C.x0_mem.2
  have hne0 : algebraMap k Ω γ₀ ≠ 0 := (map_ne_zero _).2 h0.1
  have hne : ∀ i, algebraMap k Ω (γ i) ≠ 0 := fun i => (map_ne_zero _).2 (hγ i).1
  have hpos : ∀ z : Ω, z ≠ 0 → 0 < w z := fun z hz => by
    rw [pos_iff_ne_zero, Valuation.ne_zero_iff]; exact hz
  let D : ChartRescaling C :=
    { γ₀ := γ₀, γ := γ, x0' := C.x0 / algebraMap k Ω γ₀, x' := fun i => C.x i / algebraMap k Ω (γ i),
      h0 := h0.1, hγ := fun i => (hγ i).1, hle0 := h0.2.2.1, hle := fun i => (hγ i).2.2.1,
      heq0 := by rw [mul_div_assoc', mul_div_cancel_left₀ _ hne0]
      heq := fun i => by rw [mul_div_assoc', mul_div_cancel_left₀ _ (hne i)]
      hlt0 := by rw [map_div₀, div_lt_one ((hpos _ hx0).trans h0.2.1)]; exact h0.2.1
      hlt := fun i => by
        rw [map_div₀, div_lt_one ((hpos _ (C.valIndep.1 i)).trans (hγ i).2.1)]; exact (hγ i).2.1 }
  have hs0 : t ≤ w D.x0' := by
    show t ≤ w (C.x0 / algebraMap k Ω γ₀); rw [map_div₀]; exact h0.2.2.2
  have hs : ∀ i, t ≤ w (D.x' i) := fun i => by
    show t ≤ w (C.x i / algebraMap k Ω (γ i)); rw [map_div₀]; exact (hγ i).2.2.2
  refine ⟨D, fun ψ hψ => ?_, fun i => (le_max_left _ _).trans (ht.trans (hs i)),
    (le_max_left _ _).trans (ht.trans hs0)⟩
  obtain ⟨γψ, hγψ, e, he, he1, a, hψe, hb⟩ := htQ t le_rfl ψ hψ
  exact D.isAdaptedMonomial_of_valuation_lt_pow hs0 hs hγψ he he1 hψe hb

end Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.GroundToricRefinement

namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem existsToricRefinement_of_isAlgClosedNontrivialCountableValued (hk : type_of% (Or.resolve_left (_ : HenselianValuations.IsAdmissibleBase k Ω w) _)) :
    ExistsToricRefinement k Ω w := by
  classical
  intro K C Ψ hΨ δ hδ
  obtain ⟨D, hS, hx, h0⟩ := GroundToricRefinement.exists_chartRescaling_isAdaptedMonomial_of_lt_one hk C (Ψ ∪ (Ψ ×ˢ Ψ).image fun q => q.1 / q.2) (by
    intro ψ hψ
    rcases Finset.mem_union.1 hψ with h | h
    · exact hΨ ψ h
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h
      exact (hΨ _ (Finset.mem_product.1 hq).1).div (hΨ _ (Finset.mem_product.1 hq).2)) δ hδ
  refine ⟨D.rescaledChart, D.isRefinedBy_rescaledChart, fun ψ hψ => hS ψ (Finset.mem_union_left _ hψ),
    fun ψ hψ φ hφ => hS _ (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨(ψ, φ), Finset.mem_product.2 ⟨hψ, hφ⟩, rfl⟩)),
    ⟨Equiv.refl _, D.γ, D.γ₀, fun i => ⟨D.hγ i, D.hle i, D.heq i⟩, D.h0, D.hle0, D.heq0⟩, hx, h0,
    ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩, ⟨rfl, fun _ => rfl⟩, ?_⟩
  show localizationAtCenterSubalgebra w D.rescaledAffineRing = localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin (groundValuationRing k w) (insert D.x0' (Set.range D.x')))
  have hc : ∀ B : Subalgebra (groundValuationRing k w) Ω, GroundToricRefinement.localizationAtCenterSubalgebra w B = localizationAtCenterSubalgebra w B :=
    fun B => SetLike.coe_injective rfl
  rw [GroundToricRefinement.ring_eq_localizationAtCenter_affineModel C, hc, ValuationChartsAndHenselization.centerSubalgebra_sup_centerSubalgebra]
  rfl

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts

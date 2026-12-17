import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.AdmissibleApproximation
import Desingularization.SemistableReduction.ValuedFields.Charts.StandardChartDefs
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.DerivationSimpleExtension

theorem exists_algebraic_extension_charP {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} {p : ℕ} [Fact p.Prime] [CharP k p]
    (hw : trivialValuation k Ω w) (hA4 : LocalUniformization.LocalUniformizationOfSeparable k Ω w p) (hDualFacts : ValuationCharts.IsDualBasis k Ω w) :
    LocalUniformization.LocalUniformizationOfRankOne k Ω w p := by
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  intro l C d hd a δ hδ0 hδ
  obtain ⟨B, ⟨⟨s, hs⟩, hB1, hBl⟩, hRB⟩ := C.aff
  have hBsub : ∀ g ∈ B, g ∈ l := fun g hg => (hBl g).2 ⟨g, hg, 1, B.one_mem, by simp⟩
  have hRc : ∀ f ∈ C.R, f ∈ valuationCenter w B := fun f hf => by
    rw [← SetLike.mem_coe, hRB] at hf; exact hf
  have hRl : ∀ f ∈ C.R, f ∈ l := fun f hf => by
    obtain ⟨g, hg, h, hh, _, rfl⟩ := hRc f hf
    exact div_mem (hBsub g hg) (hBsub h hh)
  have hR1 : ∀ f ∈ C.R, w f ≤ 1 := fun f hf => by
    obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hRc f hf
    rw [map_div₀, hh1, div_one]; exact hB1 g hg
  have ht : ∀ i, C.parameter i ∈ C.R := by
    rintro (i | i | i)
    · exact (C.x_mem i).1
    · exact (C.y_mem i).1
    · exact C.W_mem i
  have hsl : (↑s : Set Ω) ⊆ l := fun g hg => hBsub g (hs ▸ Algebra.subset_adjoin hg)
  obtain ⟨K, _, hKl, _, hTK, hG⟩ := of_tower w l (a : Ω) δ hA4 a.2 hδ0 hδ
    (s ∪ Finset.univ.image C.parameter) (by
      intro y hy
      rcases Finset.mem_union.1 hy with hy | hy
      · exact hsl hy
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hy; exact hRl _ (ht i))
  have hlK : l ≤ K := by
    intro f hf
    obtain ⟨g, hg, h, hh, rfl⟩ := (hBl f).1 hf
    have hBK : ∀ g ∈ B, g ∈ K := by
      intro g hg
      rw [← hs] at hg
      induction hg using Algebra.adjoin_induction with
      | mem y hy => exact hTK (Finset.mem_union_left _ hy)
      | algebraMap c => exact K.algebraMap_mem (c : k)
      | add _ _ _ _ h1 h2 => exact K.add_mem h1 h2
      | mul _ _ _ _ h1 h2 => exact K.mul_mem h1 h2
    exact div_mem (hBK g hg) (hBK h hh)
  have hKeq : K = l := le_antisymm hKl hlK
  subst hKeq
  by_contra hcon
  push Not at hcon
  set m : ℝ≥0 := Finset.univ.sup fun i => w (d i a) with hm_def
  have hm : m < δ := (Finset.sup_lt_iff hδ0).2 fun i _ => hcon i
  obtain ⟨η, hη1, hηm⟩ : ∃ η : ℝ≥0, 1 < η ∧ η * m < δ := by
    by_cases h0 : m = 0
    · exact ⟨2, by norm_num, by rw [h0, mul_zero]; exact hδ0⟩
    · obtain ⟨ε, hmε, hεδ⟩ := exists_between hm
      have hm0 : 0 < m := pos_iff_ne_zero.2 h0
      exact ⟨ε / m, (one_lt_div hm0).2 hmε, by rw [div_mul_cancel₀ _ h0]; exact hεδ⟩
  obtain ⟨D, _, hDa, hDb⟩ := hG (Finset.univ.image C.parameter)
    (fun y hy => hTK (Finset.mem_union_right _ hy)) η hη1
  have hexp := ((hDualFacts _ C).2 d hd).2.2.2.2 D (fun i => ⟨C.parameter i, hRl _ (ht i)⟩) (fun i => rfl) a
  rw [hDa a rfl] at hexp
  have hlt : w (∑ i, D ⟨C.parameter i, hRl _ (ht i)⟩ / C.valuation i * d i a) < 1 := by
    apply Valuation.map_sum_lt w one_ne_zero
    intro i _
    have hν : 0 < w (C.valuation i) := by
      rcases i with i | i
      · rw [pos_iff_ne_zero, Valuation.ne_zero_iff]
        intro hi
        have h := C.prod_eq
        rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero] at h
        exact C.pi_ne (by simpa using h.symm)
      · simp [LocalUniformization.MonomialChart.valuation]
    have htν : w (C.parameter i) ≤ w (C.valuation i) := by
      rcases i with i | i
      · exact le_rfl
      · simpa [LocalUniformization.MonomialChart.valuation] using hR1 _ (ht (Sum.inr i))
    have hdi : w (d i a) ≤ m := Finset.le_sup (f := fun i => w (d i a)) (Finset.mem_univ i)
    have hD := hDb ⟨C.parameter i, hRl _ (ht i)⟩ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have key : w (D ⟨C.parameter i, hRl _ (ht i)⟩) * w (d i a) * δ < w (C.valuation i) * δ := by
      calc w (D ⟨C.parameter i, hRl _ (ht i)⟩) * w (d i a) * δ
          = (w (D ⟨C.parameter i, hRl _ (ht i)⟩) * δ) * w (d i a) := by ring
        _ ≤ (η * w (C.valuation i)) * m := by
            exact mul_le_mul' (hD.trans (mul_le_mul_of_nonneg_left htν (by positivity))) hdi
        _ = w (C.valuation i) * (η * m) := by ring
        _ < w (C.valuation i) * δ := mul_lt_mul_of_pos_left hηm hν
    have key2 := lt_of_mul_lt_mul_right key (by positivity)
    rw [map_mul, map_div₀, div_mul_eq_mul_div, div_lt_one hν]
    exact key2
  rw [← hexp, map_one] at hlt
  exact lt_irrefl _ hlt

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions

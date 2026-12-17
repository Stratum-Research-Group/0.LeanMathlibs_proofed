import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.HenselRootMonomial
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.HenselianInvariance

theorem ascendsAlongHenselRootAdjoin_of_chartExtendsAlongHenselRoot {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    (hU : ChartExtendsAlongHenselRoot k Ω w) (hO : LocalUniformizationOneRingDirected k Ω w) : AscendsAlongHenselRootAdjoin k Ω w := by
  classical
  intro K A G θ₀ θ hK hAK hA hG hE
  obtain ⟨A1, hA1, hs⟩ := exists_isAffineModel K hK (insert θ₀ (G.support.image G.coeff)) (by
    intro z hz
    rw [Finset.mem_insert, Finset.mem_image] at hz
    rcases hz with rfl | ⟨i, -, rfl⟩
    · exact ⟨hAK _ hG.2.2.1, hA _ hG.2.2.1⟩
    · exact ⟨hAK _ (hG.2.1 i), hA _ (hG.2.1 i)⟩)
  have hGc : ∀ i, G.coeff i ∈ A1 := fun i => by
    by_cases hi : i ∈ G.support
    · exact hs _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))
    · rw [Polynomial.notMem_support_iff.1 hi]; exact zero_mem _
  have hG1 : IsHenselRoot w A1 G θ₀ θ := ⟨hG.1, hGc, hs _ (Finset.mem_insert_self _ _), hG.2.2.2⟩
  have hθ1 : w θ ≤ 1 := hG1.valuation_le_one hA1.2.1
  have hGn : ∀ i, w (G.coeff i) ≤ 1 := fun i => hA1.2.1 _ (hGc i)
  have hA0 : IsAffineModel w (K ⊔ k⟮θ⟯) (A1 ⊔ Algebra.adjoin (groundValuationRing k w) {θ}) := by
    simpa using hA1.sup_adjoin {θ} (by simpa using hθ1)
  refine (hO _).1 _ hA0 fun Ψ hΨ => ?_
  have hrep : ∀ ψ ∈ Ψ, ∃ P Q : Polynomial Ω, (∀ i, P.coeff i ∈ A1) ∧ (∀ i, Q.coeff i ∈ A1) ∧
      P.eval θ ≠ 0 ∧ Q.eval θ ≠ 0 ∧ ψ = P.eval θ / Q.eval θ := by
    intro ψ hψ
    have h0 := (hΨ ψ hψ).2
    obtain ⟨g, hg, h, hh, rfl⟩ := (hA0.2.2 ψ).1 (hΨ ψ hψ).1
    obtain ⟨P, hP, rfl⟩ := mem_sup_adjoin_singleton_iff.1 hg
    obtain ⟨Q, hQ, rfl⟩ := mem_sup_adjoin_singleton_iff.1 hh
    exact ⟨P, Q, hP, hQ, fun hz => h0 (by simp [hz]), fun hz => h0 (by simp [hz]), rfl⟩
  choose! PP QQ hPc hQc hP0 hQ0 hPQ using hrep
  set S : Finset (Polynomial Ω) := Ψ.image PP ∪ Ψ.image QQ with hSdef
  have hS : ∀ P ∈ S, (∀ i, P.coeff i ∈ A1) ∧ P.eval θ ≠ 0 := by
    intro P hP
    rcases Finset.mem_union.1 hP with hP | hP <;> obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.1 hP
    · exact ⟨hPc ψ hψ, hP0 ψ hψ⟩
    · exact ⟨hQc ψ hψ, hQ0 ψ hψ⟩
  have hj : ∀ P ∈ S, ∃ j, w (newtonIterate G θ₀ j - θ) < w (P.eval θ) := by
    intro P hP
    obtain ⟨j₀, hj₀⟩ := hG1.eventually_valuation_newtonIterate_sub_lt hA1.2.1 (w (P.eval θ)) (by
      rw [pos_iff_ne_zero]; exact (Valuation.ne_zero_iff w).2 (hS P hP).2)
    exact ⟨j₀, hj₀ j₀ le_rfl⟩
  choose! jj hjj using hj
  have hnorm : ∀ P ∈ S, w (newtonIterate G θ₀ (jj P)) ≤ 1 ∧
      w (P.eval (newtonIterate G θ₀ (jj P))) = w (P.eval θ) ∧
      w (G.eval (newtonIterate G θ₀ (jj P)) / P.eval (newtonIterate G θ₀ (jj P))) < 1 := fun P hP =>
    valuation_eval_eq_of_valuation_sub_lt (fun i => hA1.2.1 _ ((hS P hP).1 i)) hGn hθ1 hG.2.2.2.1 (hjj P hP)
  have htK : ∀ j, newtonIterate G θ₀ j ∈ K := fun j => hG1.newtonIterate_mem_intermediateField (fun f hf => hA1.le_restrictScalars hf) j
  set L : Finset Ω := (S.image (fun P => P.eval (newtonIterate G θ₀ (jj P))) ∪
    S.image (fun P => G.eval (newtonIterate G θ₀ (jj P)) / P.eval (newtonIterate G θ₀ (jj P)))).filter (· ≠ 0)
    with hLdef
  have hL : ∀ ψ ∈ L, ψ ∈ K ∧ ψ ≠ 0 := by
    intro ψ hψ
    rw [hLdef, Finset.mem_filter] at hψ
    refine ⟨?_, hψ.2⟩
    rcases Finset.mem_union.1 hψ.1 with h | h <;> obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 h
    · exact Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.HenselianInvariance.eval_mem_of_coeff_mem (fun i => hA1.le_restrictScalars ((hS P hP).1 i)) (htK _)
    · exact div_mem (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.HenselianInvariance.eval_mem_of_coeff_mem (fun i => hA1.le_restrictScalars (hGc i)) (htK _))
        (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.HenselianInvariance.eval_mem_of_coeff_mem (fun i => hA1.le_restrictScalars ((hS P hP).1 i)) (htK _))
  obtain ⟨C, hCA, hCs⟩ := hE A1 hA1 L hL
  have hA1C : A1 ≤ C.R := hCA.1
  obtain ⟨C', hC'R, -, -, -, -, hmono, -, hden⟩ := hU K _ C G θ₀ θ rfl (hG1.mono hA1C)
  refine ⟨C', hden A1 hCA, fun ψ hψ => ?_⟩
  have key : ∀ P ∈ S, C'.IsMonomial (P.eval θ) := by
    intro P hP
    obtain ⟨-, hPt, hGt⟩ := hnorm P hP
    have hPt0 : P.eval (newtonIterate G θ₀ (jj P)) ≠ 0 := by
      intro h0; rw [h0, map_zero] at hPt
      exact (hS P hP).2 ((Valuation.zero_iff w).1 hPt.symm)
    refine isMonomial_eval_of_isHenselRoot C C' hC'R hmono (hG1.mono hA1C) (fun i => hA1C ((hS P hP).1 i))
      (hG1.newtonIterate_mem hA1C (fun f hf => C.valuation_le_one hf) C.centerSubalgebra_ring _) (hjj P hP) ?_ ?_
    · refine (hCs _ ?_).1
      rw [hLdef, Finset.mem_filter]
      exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hP), hPt0⟩
    · by_cases h0 : G.eval (newtonIterate G θ₀ (jj P)) / P.eval (newtonIterate G θ₀ (jj P)) = 0
      · rw [h0]; exact zero_mem _
      · refine (hCs _ ?_).2.1 hGt.le
        rw [hLdef, Finset.mem_filter]
        exact ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem
          (fun P => G.eval (newtonIterate G θ₀ (jj P)) / P.eval (newtonIterate G θ₀ (jj P))) hP), h0⟩
  rw [hPQ ψ hψ]
  exact (key _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hψ))).div
    (key _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hψ)))

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts

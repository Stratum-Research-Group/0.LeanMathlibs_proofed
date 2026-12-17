import Desingularization.LogResolution.FFiniteResolution.PBasis.ResiduePBasis.GroundFieldChangePropositions
open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis

universe u

theorem exists_lt_one_forall_val_lt_one_le_of_fg {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (κ : Subfield Ω) (D : Subalgebra κ Ω)
    (hD : D.FG) (hD1 : ∀ x ∈ D, w x ≤ 1) :
    ∃ ρ₀ : ℝ≥0, ρ₀ < 1 ∧ ∀ x ∈ Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.centerLocalizationSubring w D, w x < 1 → w x ≤ ρ₀ := by
  classical
  have : Algebra.FiniteType κ D := (Subalgebra.fg_iff_finiteType D).1 hD
  have : IsNoetherianRing D := Algebra.FiniteType.isNoetherianRing κ D
  let P : Ideal D :=
    { carrier := {d | w (d : Ω) < 1}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, Subalgebra.coe_add] at ha hb ⊢
        exact lt_of_le_of_lt (w.map_add _ _) (max_lt ha hb)
      zero_mem' := by simp
      smul_mem' := fun c d hd => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul, map_mul] at hd ⊢
        exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hD1 _ c.2)) hd }
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian P : P.FG)
  let ρ₀ : ℝ≥0 := s.sup (fun f => w (f : Ω))
  have hs1 : ∀ f ∈ s, w (f : Ω) < 1 := by
    intro f hf
    have hf' : f ∈ P := by rw [← hs]; exact Submodule.subset_span hf
    exact hf'
  have hspan : ∀ d ∈ Ideal.span (s : Set D), w (d : Ω) ≤ ρ₀ := by
    intro d hd
    induction hd using Submodule.span_induction with
    | mem f hf => exact Finset.le_sup (f := fun f : D => w (f : Ω)) hf
    | zero => simp
    | add a b _ _ ha hb =>
      simp only [Subalgebra.coe_add]
      exact le_trans (w.map_add _ _) (max_le ha hb)
    | smul c a _ ha =>
      simp only [smul_eq_mul, Subalgebra.coe_mul, map_mul]
      exact le_trans (mul_le_of_le_one_left zero_le (hD1 _ c.2)) ha
  refine ⟨ρ₀, ?_, ?_⟩
  · exact (Finset.sup_lt_iff (by simp)).2 hs1
  · rintro x ⟨g, hg, h, hh, hw, rfl⟩ hx
    have hwx : w (g / h) = w g := by rw [map_div₀, hw, div_one]
    rw [hwx] at hx ⊢
    have hP : (⟨g, hg⟩ : D) ∈ P := hx
    rw [← hs] at hP
    exact hspan _ hP

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis

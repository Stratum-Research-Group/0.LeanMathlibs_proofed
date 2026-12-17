import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.EtaleGeneratorTails
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace Jets
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

def adjoinGenerators (A : FormalFlow L) : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω :=
  Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (insert ((A.θ : L) : Ω) (insert ((A.x0 : L) : Ω) (Set.range fun i => ((A.tt i : L) : Ω))))

theorem adjoinGenerators_le (A : FormalFlow L) : adjoinGenerators A ≤ L.toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) := by
  refine Algebra.adjoin_le ?_
  rintro _ (rfl | rfl | ⟨i, rfl⟩)
  · exact A.θ.2
  · exact A.x0.2
  · exact (A.tt i).2

theorem mem_axisRing_of_mem_adjoinGenerators (A : FormalFlow L) {x : Ω} (hx : x ∈ adjoinGenerators A) : x ∈ A.Sg := by
  have h : x ∈ (A.Sg : Set Ω) := by
    rw [A.Sg_std]
    exact ⟨x, hx, 1, one_mem _, map_one _, (div_one x).symm⟩
  exact h

theorem tailsMem_of_mem_adjoinGenerators (A : FormalFlow L) (g : Ω ≃ₐ[k] Ω) (z aj : Ω) (S R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hRS : ∀ x ∈ R, x ∈ S)
    (hz : z ∈ R) (hz0 : z ≠ 0) (haj : aj ∈ S) (hSgR : ∀ x ∈ A.Sg, x ∈ R)
    (h_tt : ∀ i, TailsMem A g z aj S (A.tt i)) (h_x0 : TailsMem A g z aj S A.x0) (h_θ : TailsMem A g z aj S A.θ) {x : Ω} (hx : x ∈ adjoinGenerators A) :
    ∀ hxL : x ∈ L, TailsMem A g z aj S ⟨x, hxL⟩ := by
  have co_R : ∀ y (hy : y ∈ adjoinGenerators A) (hyL : y ∈ L) e, A.coeff e ⟨y, hyL⟩ ∈ R := fun y hy hyL e =>
    hSgR _ (A.Sg_co ⟨y, hyL⟩ e (mem_axisRing_of_mem_adjoinGenerators A hy))
  refine Algebra.adjoin_induction (p := fun x _ => ∀ hxL : x ∈ L, TailsMem A g z aj S ⟨x, hxL⟩) ?_ ?_ ?_ ?_ hx
  · rintro x (rfl | rfl | ⟨i, rfl⟩) hxL
    · exact h_θ
    · exact h_x0
    · exact h_tt i
  · intro r hxL
    have e : (⟨algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω r, hxL⟩ : L) = algebraMap k L (r : k) := Subtype.ext rfl
    rw [e]
    exact tailsMem_algebraMap R hRS hz hz0 haj r
  · intro x y hx hy px py _
    exact tailsMem_add R hRS hz hz0 haj ⟨x, adjoinGenerators_le A hx⟩ ⟨y, adjoinGenerators_le A hy⟩ (px _) (py _)
  · intro x y hx hy px py _
    exact tailsMem_mul R hRS hz hz0 haj ⟨x, adjoinGenerators_le A hx⟩ ⟨y, adjoinGenerators_le A hy⟩ (co_R x hx _) (co_R y hy _) (px _) (py _)

theorem tailsMem_of_mem_axisRing (A : FormalFlow L) (g : Ω ≃ₐ[k] Ω) (hg : ∀ x, ‖g x‖ = ‖x‖) (z aj : Ω) (S R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω)
    (hRS : ∀ x ∈ R, x ∈ S) (hz : z ∈ R) (hz0 : z ≠ 0) (haj : aj ∈ S) (hSgR : ∀ x ∈ A.Sg, x ∈ R)
    (hinv : ∀ x ∈ S, normValuation Ω x = 1 → x⁻¹ ∈ S)
    (h_tt : ∀ i, TailsMem A g z aj S (A.tt i)) (h_x0 : TailsMem A g z aj S A.x0) (h_θ : TailsMem A g z aj S A.θ) (f : L) (hf : (f : Ω) ∈ A.Sg) :
    TailsMem A g z aj S f := by
  have hf' : (f : Ω) ∈ (A.Sg : Set Ω) := hf
  rw [A.Sg_std] at hf'
  obtain ⟨g', hg', h, hh, hh1, hfe⟩ := hf'
  set gL : L := ⟨g', adjoinGenerators_le A hg'⟩
  set hL : L := ⟨h, adjoinGenerators_le A hh⟩
  have hfe' : f = gL * hL⁻¹ := Subtype.ext (by
    rw [hfe, IntermediateField.coe_mul, IntermediateField.coe_inv]
    exact div_eq_mul_inv g' h)
  have hiSg : ((hL⁻¹ : L) : Ω) ∈ A.Sg := by
    have hm : ((hL⁻¹ : L) : Ω) ∈ (A.Sg : Set Ω) := by
      rw [A.Sg_std, IntermediateField.coe_inv]
      exact ⟨1, one_mem _, h, hh, hh1, (one_div h).symm⟩
    exact hm
  have coR : ∀ y : L, (y : Ω) ∈ A.Sg → ∀ e, A.coeff e y ∈ R := fun y hy e => hSgR _ (A.Sg_co y e hy)
  have Tg := tailsMem_of_mem_adjoinGenerators A g z aj S R hRS hz hz0 haj hSgR h_tt h_x0 h_θ hg' (adjoinGenerators_le A hg')
  have Th := tailsMem_of_mem_adjoinGenerators A g z aj S R hRS hz hz0 haj hSgR h_tt h_x0 h_θ hh (adjoinGenerators_le A hh)
  have hg1 : normValuation Ω (g h) = 1 := by
    have hn : ‖g h‖₊ = ‖h‖₊ := Subtype.ext (hg h)
    show ‖g h‖₊ = 1
    rw [hn]
    exact hh1
  have Ti := tailsMem_inv R hRS hz hz0 haj hL (coR hL (mem_axisRing_of_mem_adjoinGenerators A hh)) (coR _ hiSg) Th hinv hg1
  rw [hfe']
  exact tailsMem_mul R hRS hz hz0 haj gL hL⁻¹ (coR gL (mem_axisRing_of_mem_adjoinGenerators A hg')) (coR _ hiSg) Tg Ti

end Jets
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

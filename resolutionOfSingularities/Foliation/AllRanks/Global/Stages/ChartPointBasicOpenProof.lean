import Mathlib
import Foliation.AllRanks.Global.Stages.ChartLocalFiniteness
import Foliation.AllRanks.Global.Stages.ValuativeCentreLastStage

noncomputable section

namespace Foliation.AllRanks.Global.Stages

universe u

open Statement.RationalCharts Desingularization.LogRegularModels Compat.Torification Resolution Stages

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem ChartLocalization.le_awayE (B : Subalgebra k E) (g : E) : B ≤ awayE B g := fun x hx => Algebra.subset_adjoin (Or.inl hx)
theorem ChartLocalization.inv_mem_awayE (B : Subalgebra k E) (g : E) : g⁻¹ ∈ awayE B g := Algebra.subset_adjoin (Or.inr rfl)

theorem ChartLocalization.basicOpenContainsChartOverPoint : BasicOpenContainsChartOverPoint.{u} := by
  intro k E _ _ _ K A hAfg R hR B Q hQ hlies
  classical
  obtain ⟨s, hs⟩ := hAfg
  obtain ⟨p, hp, rfl⟩ := hR
  have hAR : ∀ x ∈ A, x ∈ Desingularization.LogRegularModels.localizationAt A p := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hfr : ∀ x ∈ A, ∃ b t : B, t ∉ Q ∧ ((x : K) : E) = (b : E) / (t : E) := fun x hx =>
    exists_eq_div_of_mem_locE B Q hQ (hlies.1 ⟨x, hAR x hx, rfl⟩)
  choose! bf tf htf hbt using hfr
  have hsA : ∀ a ∈ s, a ∈ A := fun a ha => hs ▸ Algebra.subset_adjoin ha
  let t : E := ∏ a ∈ s, ((tf a : B) : E)
  have htB : t ∈ B := B.prod_mem fun a _ => (tf a).2
  have htQ : (⟨t, htB⟩ : B) ∉ Q := by
    have e : (⟨t, htB⟩ : B) = ∏ a ∈ s, tf a := Subtype.ext (by simp [t])
    rw [e]
    exact fun h => (Ideal.IsPrime.prod_mem_iff (hp := hQ)).1 h |>.elim fun a ⟨ha, h'⟩ => htf a (hsA a ha) h'
  have ht0 : ∀ a ∈ s, ((tf a : B) : E) ≠ 0 := fun a ha h0 => htf a (hsA a ha)
    (by rw [show tf a = 0 from Subtype.ext h0]; exact Q.zero_mem)
  have hgen : ∀ a ∈ s, ((a : K) : E) ∈ awayE B t := by
    intro a ha
    have e : ((a : K) : E) = ((bf a : B) : E) * (∏ a' ∈ s.erase a, ((tf a' : B) : E)) * t⁻¹ := by
      rw [hbt a (hsA a ha)]
      have hprod : t = ((tf a : B) : E) * ∏ a' ∈ s.erase a, ((tf a' : B) : E) := (Finset.mul_prod_erase s _ ha).symm
      rw [hprod]
      have h1 : ∏ a' ∈ s.erase a, ((tf a' : B) : E) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun a' ha' => ht0 a' (Finset.mem_of_mem_erase ha')
      field_simp [ht0 a ha, h1]
    rw [e]
    exact (awayE B t).mul_mem ((awayE B t).mul_mem (le_awayE B t (bf a).2)
      (le_awayE B t (B.prod_mem fun a' _ => (tf a').2))) (inv_mem_awayE B t)
  refine ⟨t, htB, fun h => htQ (by obtain ⟨y, hy, hyt⟩ := h; rwa [show (⟨t, htB⟩ : B) = y from Subtype.ext hyt.symm]), ?_⟩
  intro x hx
  rw [← hs] at hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy => exact hgen y hy
  | algebraMap c => simpa using (awayE B t).algebraMap_mem c
  | add x y _ _ hx hy => simpa using (awayE B t).add_mem hx hy
  | mul x y _ _ hx hy => simpa using (awayE B t).mul_mem hx hy

end Foliation.AllRanks.Global.Stages

import Desingularization.SemistableReduction.SncBlowups.SeriesMatrix
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

namespace MulInvIdealMinorsHasCoeffs
variable {k K' : Type u} [Field k] [Field K'] [Algebra k K']

theorem spanIn_mulInvIdeal {S T : Subalgebra k K'} (hST : S ≤ T) (Δ : Set K') :
    Desingularization.LogRegularModels.spanIn T (mulInvIdeal S Δ) = Desingularization.LogRegularModels.spanIn T {x | ∃ δ ∈ Δ, ∃ z : K', (∀ δ' ∈ Δ, z * δ' ∈ S) ∧ x = z * δ} := by
  unfold Desingularization.LogRegularModels.spanIn mulInvIdeal Desingularization.LogRegularModels.spanIn
  congr 1
  refine le_antisymm (Submodule.span_le.2 fun x hx => ?_) (Submodule.span_mono Submodule.subset_span)
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x x' _ _ hx hx' => exact Submodule.add_mem _ hx hx'
  | smul a x _ hx =>
    exact Submodule.smul_mem _ (⟨a, hST a.2⟩ : T) hx

end MulInvIdealMinorsHasCoeffs

theorem conormalGenOfDeltaPrincipal {k : Type u} [Field k] (hB : SubalgebraSpectrumProperties k) : ConormalGenOfDeltaPrincipal k := by
  classical
  intro K K' _ _ _ _ ξ ρ c y I S T g _ hres hmin hI hT hST hg0 hspan
  rw [MulInvIdealMinorsHasCoeffs.spanIn_mulInvIdeal hST] at hspan
  obtain ⟨t, ⟨δ₀, hδ₀, z₀, hz₀, rfl⟩, ht0, htspan⟩ := hB.gen_of_princ hT hg0 hspan
  have hz0 : z₀ ≠ 0 := left_ne_zero_of_mul ht0
  have hd0 : δ₀ ≠ 0 := right_ne_zero_of_mul ht0
  have hquot : ∀ δ' ∈ conormalMinors ρ y I, δ' / δ₀ ∈ T := by
    intro δ' hδ'
    have hm : z₀ * δ' ∈ Desingularization.LogRegularModels.spanIn T {z₀ * δ₀} := by
      rw [← htspan]; exact Submodule.subset_span ⟨δ', hδ', z₀, hz₀, rfl⟩
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hm
    have : δ' = (r : K') * δ₀ := by
      apply mul_left_cancel₀ hz0
      rw [← hr, Subalgebra.smul_def]; ring
    rw [this, mul_div_cancel_right₀ _ hd0]; exact r.2
  obtain ⟨f, a, hf, rfl⟩ := hδ₀
  choose g hgf hga using fun i => (hf i).2
  refine ⟨f, fun i => (hf i).1, fun h hh => ?_⟩
  obtain ⟨G, hG⟩ := MulInvIdealMinorsHasCoeffs.exists_eq_sum_mul_of_mem_nonUnits hmin.1 (hI hh)
  set b : Fin c → K' := fun l => ρ (G l) with hbdef
  set A := Matrix.of a with hA
  have hminor : ∀ i, (A.updateRow i b).det / A.det ∈ T := fun i =>
    hquot _ ⟨Function.update f i h, Function.update a i b, fun j => by
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, Function.update_self]
        exact ⟨hh, G, hG, fun l => rfl⟩
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
        exact hf j, rfl⟩
  set r : Fin c → K' := fun i => (A.updateRow i b).det / A.det with hr
  have hb : ∀ l, b l = ∑ i, r i * a i l := by
    intro l
    have hcr := congrFun (Matrix.mulVec_cramer A.transpose b) l
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.cramer_transpose_apply,
      Matrix.det_transpose, Pi.smul_apply, smul_eq_mul] at hcr
    simp only [hr, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [eq_div_iff hd0]
    rw [mul_comm, ← hcr]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hA, Matrix.of_apply, mul_comm]
  choose α hα using fun i => hres.1 (r i)
  refine ⟨α, fun i => (hα i).symm ▸ hminor i, ?_⟩
  set cl : Fin c → ξ := fun l => G l - ∑ i, α i * g i l with hcl
  have hcN : ∀ l, (cl l : K) ∈ Desingularization.LogRegularModels.nonUnits ξ := fun l => ⟨(cl l).2, (hres.2 (cl l)).1 (by
    simp only [hcl, map_sub, map_sum, map_mul, hα, ← hga]
    rw [sub_eq_zero]; exact hb l)⟩
  have heq : h - ∑ i, (α i : K) * f i = ∑ l, (cl l : K) * y l := by
    rw [hG]
    simp_rw [hgf]
    simp only [hcl, Subalgebra.coe_sub, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, sub_mul,
      Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  rw [heq]
  exact Submodule.sum_mem _ fun l _ => Submodule.mul_mem_mul (Submodule.subset_span (hcN l))
    (Submodule.subset_span (MulInvIdealMinorsHasCoeffs.mem_nonUnits hmin.1 l))

end Desingularization.SemistableReduction.SingularLocusIdeals

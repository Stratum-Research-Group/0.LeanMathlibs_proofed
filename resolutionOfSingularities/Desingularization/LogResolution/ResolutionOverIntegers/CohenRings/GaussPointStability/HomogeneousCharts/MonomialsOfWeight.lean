import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightIdealProduct
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.HomogeneousChartData
open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.WeightIdeal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart (HasWeight IsWeightInvariant weightIdeal weightIdealRangeProduct weightZeroPart principalIdeal positiveOrthant InvariantChartSetting)
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.Torification
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K''] [FaithfulSMul k K'']
variable {p : ℕ} [Fact p.Prime] {T : K''} {E : Subalgebra k K''} {r : ℕ} {f : K'} (H : HomogeneousChartData (K' := K') p T E r f)

theorem character_sub (a b : ExponentLattice H.s H.cc) : H.χ (a - b) = H.χ a / H.χ b := by
  rw [eq_div_iff (H.χ_ne b), ← H.χ_add, sub_add_cancel]

theorem character_nsmul (a : ExponentLattice H.s H.cc) (n : ℕ) : H.χ (n • a) = H.χ a ^ n := by
  induction n with
  | zero => rw [zero_nsmul, pow_zero, H.χ_zero]
  | succ n ih => rw [succ_nsmul, H.χ_add, ih, pow_succ]

theorem character_sum {ι : Type} (s : Finset ι) (g : ι → ExponentLattice H.s H.cc) : H.χ (∑ i ∈ s, g i) = ∏ i ∈ s, H.χ (g i) := by
  classical
  refine Finset.induction_on s (by rw [Finset.sum_empty, Finset.prod_empty, H.χ_zero]) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.prod_insert ha, H.χ_add, ih]

def monomialsOfWeight (l : ℤ) : Set K'' := {h | ∃ a ∈ extendedMonoid (positiveOrthant H.s) H.cc, H.wt a = l ∧ h = H.χ a}

theorem mem_torificChartMonoid_of_mem_extendedMonoid {g : Fin r → ExponentLattice H.s H.cc} {x : ExponentLattice H.s H.cc} (hx : x ∈ extendedMonoid (positiveOrthant H.s) H.cc) :
    x ∈ torificChartMonoid (positiveOrthant H.s) H.wt g :=
  ⟨1, one_pos, by rw [one_nsmul]; exact AddSubmonoid.subset_closure (Or.inl hx)⟩

theorem sub_mem_torificChartMonoid (g : Fin r → ExponentLattice H.s H.cc) (l : Fin r) {m : ExponentLattice H.s H.cc} (hm : m ∈ extendedMonoid (positiveOrthant H.s) H.cc)
    (hw : H.wt m = ((l : ℕ) : ℤ)) : m - g l ∈ torificChartMonoid (positiveOrthant H.s) H.wt g :=
  ⟨1, one_pos, by rw [one_nsmul]; exact AddSubmonoid.subset_closure (Or.inr ⟨l, m, hm, hw, rfl⟩)⟩

omit [FaithfulSMul k K''] in
theorem weightZeroPart_le (A : Subalgebra k K'') : weightZeroPart (K' := K') A ≤ A := by
  rintro _ ⟨y, hy, rfl⟩
  exact hy

theorem le_monomialChart (hinv : IsWeightInvariant (K' := K') T E) (g : Fin r → ExponentLattice H.s H.cc) : E ≤ monomialChart H g := by
  intro x hx
  have hsub : {g' | g' ∈ E ∧ ∃ l, HasWeight (K' := K') T l g'} ⊆
      (Subalgebra.toSubmodule (monomialChart H g) : Set K'') := by
    rintro y ⟨hyE, l, hl⟩
    have hy := H.gen l y hyE hl
    refine spanIn_subset_of_le (fun z hz => Algebra.subset_adjoin (Or.inl hz)) ?_ hy
    rintro _ ⟨a, ha, -, rfl⟩
    exact Algebra.subset_adjoin (Or.inr ⟨a, mem_torificChartMonoid_of_mem_extendedMonoid H ha, rfl⟩)
  exact Submodule.span_le.2 hsub (hinv x hx)

theorem weightIdeal_eq_spanIn_monomialsOfWeight {R : Subalgebra k K''} (hER : E ≤ R) {l : ℤ}
    (hw : weightIdeal (K' := K') T l R = spanIn R {g | g ∈ E ∧ HasWeight (K' := K') T l g}) :
    weightIdeal (K' := K') T l R = spanIn R (monomialsOfWeight H l) := by
  rw [hw]
  apply subset_antisymm
  · intro x hx
    refine (Submodule.span_le.2 ?_) hx
    rintro y ⟨hyE, hyw⟩
    exact spanIn_subset_spanIn_of_le ((weightZeroPart_le E).trans hER) (H.gen l y hyE hyw)
  · refine Submodule.span_mono ?_
    rintro _ ⟨a, ha, hw, rfl⟩
    exact ⟨H.χ_mem a ha, by rw [← hw]; exact H.χ_wt a⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.WeightIdeal

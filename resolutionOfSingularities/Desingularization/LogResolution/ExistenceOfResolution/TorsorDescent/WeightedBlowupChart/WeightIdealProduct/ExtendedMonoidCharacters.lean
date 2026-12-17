import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartData
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.SpanInNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightIdealProduct
import Desingularization.SemistableReduction.SeriesFamilies.TorificChartMonoid
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.ExtendedMonoidCharacters
open scoped BigOperators Pointwise
section
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K''] [FaithfulSMul k K'']
variable {p : ℕ} {T : K''} {E : Subalgebra k K''} {r : ℕ} {f : K'} (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousChartData p T E r f)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.character_sub (a b : _root_.Desingularization.SemistableReduction.BallFamilies.ExponentLattice H.s H.cc) : H.χ (a - b) = H.χ a / H.χ b := by
  rw [eq_div_iff (H.χ_ne b), ← H.χ_add, sub_add_cancel]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.character_nsmul (a : _root_.Desingularization.SemistableReduction.BallFamilies.ExponentLattice H.s H.cc) (n : ℕ) : H.χ (n • a) = H.χ a ^ n := by
  induction n with
  | zero => rw [zero_nsmul, pow_zero, H.χ_zero]
  | succ n ih => rw [succ_nsmul, H.χ_add, ih, pow_succ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.character_sum {ι : Type} (s : Finset ι) (g : ι → _root_.Desingularization.SemistableReduction.BallFamilies.ExponentLattice H.s H.cc) : H.χ (∑ i ∈ s, g i) = ∏ i ∈ s, H.χ (g i) := by
  classical
  refine Finset.induction_on s (by rw [Finset.sum_empty, Finset.prod_empty, H.χ_zero]) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.prod_insert ha, H.χ_add, ih]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.monomialsOfWeight (l : ℤ) : Set K'' := {h | ∃ a ∈ _root_.Desingularization.SemistableReduction.BallFamilies.augmentedMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.positiveOrthant H.s) H.cc, H.wt a = l ∧ h = H.χ a}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.mem_toricChartMonoid_of_mem_extendedMonoid {g : Fin r → _root_.Desingularization.SemistableReduction.BallFamilies.ExponentLattice H.s H.cc} {x : _root_.Desingularization.SemistableReduction.BallFamilies.ExponentLattice H.s H.cc} (hx : x ∈ _root_.Desingularization.SemistableReduction.BallFamilies.augmentedMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.positiveOrthant H.s) H.cc) :
    x ∈ _root_.Desingularization.SemistableReduction.BallFamilies.torificChartMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.positiveOrthant H.s) H.wt g :=
  ⟨1, one_pos, by rw [one_nsmul]; exact AddSubmonoid.subset_closure (Or.inl hx)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.sub_mem_toricChartMonoid (g : Fin r → _root_.Desingularization.SemistableReduction.BallFamilies.ExponentLattice H.s H.cc) (l : Fin r) {m : _root_.Desingularization.SemistableReduction.BallFamilies.ExponentLattice H.s H.cc} (hm : m ∈ _root_.Desingularization.SemistableReduction.BallFamilies.augmentedMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.positiveOrthant H.s) H.cc)
    (hw : H.wt m = ((l : ℕ) : ℤ)) : m - g l ∈ _root_.Desingularization.SemistableReduction.BallFamilies.torificChartMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.positiveOrthant H.s) H.wt g :=
  ⟨1, one_pos, by rw [one_nsmul]; exact AddSubmonoid.subset_closure (Or.inr ⟨l, m, hm, hw, rfl⟩)⟩

omit [FaithfulSMul k K''] in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.weightZeroPart_le (A : Subalgebra k K'') : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightZeroPart (K' := K') A ≤ A := by
  rintro _ ⟨y, hy, rfl⟩
  exact hy

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.le_blowupChart (hinv : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.IsWeightInvariant (K' := K') T E) (g : Fin r → _root_.Desingularization.SemistableReduction.BallFamilies.ExponentLattice H.s H.cc) : E ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.blowupChart H g := by
  intro x hx
  have hsub : {g' | g' ∈ E ∧ ∃ l, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HasWeight (K' := K') T l g'} ⊆
      (Subalgebra.toSubmodule (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.blowupChart H g) : Set K'') := by
    rintro y ⟨hyE, l, hl⟩
    have hy := H.gen l y hyE hl
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.spanIn_subset_of_le (fun z hz => Algebra.subset_adjoin (Or.inl hz)) ?_ hy
    rintro _ ⟨a, ha, -, rfl⟩
    exact Algebra.subset_adjoin (Or.inr ⟨a, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.mem_toricChartMonoid_of_mem_extendedMonoid H ha, rfl⟩)
  exact Submodule.span_le.2 hsub (hinv x hx)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.weightIdeal_eq_spanIn_monomialsOfWeight {R : Subalgebra k K''} (hER : E ≤ R) {l : ℤ}
    (hw : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightIdeal (K' := K') T l R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {g | g ∈ E ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HasWeight (K' := K') T l g}) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightIdeal (K' := K') T l R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.monomialsOfWeight H l) := by
  rw [hw]
  apply subset_antisymm
  · intro x hx
    refine (Submodule.span_le.2 ?_) hx
    rintro y ⟨hyE, hyw⟩
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.spanIn_subset_spanIn_of_le ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.weightZeroPart_le E).trans hER) (H.gen l y hyE hyw)
  · refine Submodule.span_mono ?_
    rintro _ ⟨a, ha, hw, rfl⟩
    exact ⟨H.χ_mem a ha, by rw [← hw]; exact H.χ_wt a⟩

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.ExtendedMonoidCharacters

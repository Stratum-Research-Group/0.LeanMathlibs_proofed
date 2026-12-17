import Desingularization.SemistableReduction.LevelModels.StableIdeals.VerticalResolutionIdeal
import Desingularization.SemistableReduction.SeriesFamilies.PresentationChains
import Desingularization.SemistableReduction.SeriesFamilies.BallPresentations
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.SemistableReduction.SncBlowups.StableSncModelDefs
import Desingularization.SemistableReduction.SncBlowups.JacobianCriterionDefs
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrumAxioms
import Desingularization.SemistableReduction.LevelModels.StableIdeals.UnitMinor
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals
universe u

section
variable {kk K : Type u} [Field kk] [Field K] [Algebra kk K]

theorem spanIn_subset_spanIn_of_forall_mul {R : Subalgebra kk K} {S T : Set K} (h : ∀ x ∈ S, ∃ c ∈ R, ∃ y ∈ T, x = c * y) :
    Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.spanIn R T := by
  unfold Desingularization.LogRegularModels.spanIn
  intro z hz
  have hle : Submodule.span R S ≤ Submodule.span R T := by
    rw [Submodule.span_le]
    intro x hx
    obtain ⟨c, hc, y, hy, rfl⟩ := h x hx
    have := Submodule.smul_mem (Submodule.span R T) (⟨c, hc⟩ : R) (Submodule.subset_span hy)
    simpa [Subalgebra.smul_def, smul_eq_mul] using this
  exact hle hz

theorem radical_congr_of_spanIn_eq {R : Subalgebra kk K} {S T : Set K} (h : Desingularization.LogRegularModels.spanIn R S = Desingularization.LogRegularModels.spanIn R T) : Desingularization.LogRegularModels.radical R S = Desingularization.LogRegularModels.radical R T := by
  unfold Desingularization.LogRegularModels.radical; rw [h]

theorem zpow_mem_of_isUnitIn {R : Subalgebra kk K} {x : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) (z : ℤ) : x ^ z ∈ R := by
  cases z with
  | ofNat n => simpa using R.pow_mem hx.1 n
  | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact R.pow_mem hx.2.2 _

theorem exists_isSncLogCoord_of_isSncCut {π : Desingularization.LogRegularModels.IdealSheaf kk K} {ϖ : K} {ξ R : Subalgebra kk K} {r : ℕ} (hr : 0 < r) (h : IsSncCut π ϖ ξ R r) :
    ∃ Cc : Desingularization.LogRegularModels.LogCoordinates R (π R), IsSncLogCoord Cc ∧ Cc.r = r ∧ closureIdeal ξ R = Desingularization.LogRegularModels.spanIn R (Set.range fun i => (Cc.e i : K)) ∧
      ϖ = ∏ i, (Cc.e i : K) := by
  obtain ⟨C, hsnc, hCr, hcl, hu⟩ := h
  set u : K := ϖ * (∏ i, (C.e i : K))⁻¹ with hudef
  let uU : Kˣ := Units.mk0 u hu.2.1
  let i₁ : Fin C.r := ⟨0, by omega⟩
  let m : Fin C.r → Kˣ := Pi.mulSingle i₁ uU
  let e' : Fin C.r → Kˣ := fun i => m i * C.e i
  have hzU : ∀ z : ℤ, ((uU ^ z : Kˣ) : K) ∈ R := fun z => by
    rw [Units.val_zpow_eq_zpow_val]; exact zpow_mem_of_isUnitIn hu z
  have hmono : ∀ a : Fin C.r → ℤ, ((∏ i, e' i ^ a i : Kˣ) : K) = ((uU ^ a i₁ : Kˣ) : K) * ((∏ i, C.e i ^ a i : Kˣ) : K) := by
    intro a
    rw [← Units.val_mul]
    congr 1
    have h1 : (∏ i, e' i ^ a i) = (∏ i, m i ^ a i) * ∏ i, C.e i ^ a i := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => mul_zpow _ _ _
    rw [h1]
    congr 1
    rw [Finset.prod_eq_single i₁]
    · simp [m]
    · intro j _ hj; simp [m, Pi.mulSingle_eq_of_ne hj]
    · intro hh; exact absurd (Finset.mem_univ _) hh
  have hmono' : ∀ a : Fin C.r → ℤ, ((∏ i, C.e i ^ a i : Kˣ) : K) = ((uU ^ (-a i₁) : Kˣ) : K) * ((∏ i, e' i ^ a i : Kˣ) : K) := by
    intro a
    rw [hmono, ← mul_assoc, ← Units.val_mul, ← zpow_add]
    simp
  have hmaxl : Desingularization.LogRegularModels.nonUnits R = Desingularization.LogRegularModels.spanIn R ({f | ∃ a ∈ C.Q, a ≠ 0 ∧ f = ((∏ i, e' i ^ a i : Kˣ) : K)} ∪ Set.range C.y) := by
    rw [C.maxl]
    apply Set.Subset.antisymm
    · apply spanIn_subset_spanIn_of_forall_mul
      rintro x (⟨a, ha, ha0, rfl⟩ | ⟨l, rfl⟩)
      · exact ⟨_, hzU (-a i₁), _, Or.inl ⟨a, ha, ha0, rfl⟩, hmono' a⟩
      · exact ⟨1, R.one_mem, _, Or.inr ⟨l, rfl⟩, (one_mul _).symm⟩
    · apply spanIn_subset_spanIn_of_forall_mul
      rintro x (⟨a, ha, ha0, rfl⟩ | ⟨l, rfl⟩)
      · exact ⟨_, hzU (a i₁), _, Or.inl ⟨a, ha, ha0, rfl⟩, hmono a⟩
      · exact ⟨1, R.one_mem, _, Or.inr ⟨l, rfl⟩, (one_mul _).symm⟩
  have hbdry : ∃ a₀ ∈ C.Q, (∀ a ∈ C.Q, ∃ n : ℕ, n • a₀ - a ∈ C.Q) ∧
      Desingularization.LogRegularModels.radical R (π R) = Desingularization.LogRegularModels.radical R {((∏ i, e' i ^ a₀ i : Kˣ) : K)} := by
    obtain ⟨a₀, ha₀, hn, hrad⟩ := C.bdry
    refine ⟨a₀, ha₀, hn, ?_⟩
    rw [hrad]
    apply radical_congr_of_spanIn_eq
    apply Set.Subset.antisymm
    · apply spanIn_subset_spanIn_of_forall_mul
      rintro x rfl
      exact ⟨_, hzU (-a₀ i₁), _, rfl, hmono' a₀⟩
    · apply spanIn_subset_spanIn_of_forall_mul
      rintro x rfl
      exact ⟨_, hzU (a₀ i₁), _, rfl, hmono a₀⟩
  have hm : ∀ i, ((m i : Kˣ) : K) ∈ R ∧ (((m i)⁻¹ : Kˣ) : K) ∈ R := by
    intro i
    by_cases hi : i = i₁
    · subst hi
      refine ⟨?_, ?_⟩
      · simpa [m] using hzU 1
      · simpa [m] using hzU (-1)
    · simp [m, Pi.mulSingle_eq_of_ne hi, R.one_mem]
  let Cc : Desingularization.LogRegularModels.LogCoordinates R (π R) := { C with e := e', maxl := hmaxl, bdry := hbdry }
  refine ⟨Cc, hsnc, hCr, ?_, ?_⟩
  · rw [hcl]
    apply Set.Subset.antisymm
    · apply spanIn_subset_spanIn_of_forall_mul
      rintro x ⟨i, rfl⟩
      refine ⟨_, (hm i).2, _, ⟨i, rfl⟩, ?_⟩
      show (C.e i : K) = (((m i)⁻¹ : Kˣ) : K) * ((m i * C.e i : Kˣ) : K)
      rw [← Units.val_mul, inv_mul_cancel_left]
    · apply spanIn_subset_spanIn_of_forall_mul
      rintro x ⟨i, rfl⟩
      exact ⟨_, (hm i).1, _, ⟨i, rfl⟩, Units.val_mul _ _⟩
  · show ϖ = ∏ i, ((m i * C.e i : Kˣ) : K)
    have hp : (∏ i, ((m i * C.e i : Kˣ) : K)) = (uU : K) * ∏ i, (C.e i : K) := by
      simp only [Units.val_mul]
      rw [Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_eq_single i₁]
      · simp [m]
      · intro j _ hj; simp [m, Pi.mulSingle_eq_of_ne hj]
      · intro hh; exact absurd (Finset.mem_univ _) hh
    rw [hp]
    have hne : (∏ i, (C.e i : K)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (C.e i).ne_zero
    show ϖ = u * ∏ i, (C.e i : K)
    rw [hudef, mul_assoc, inv_mul_cancel₀ hne, mul_one]

end
end Desingularization.SemistableReduction.LevelSubrings

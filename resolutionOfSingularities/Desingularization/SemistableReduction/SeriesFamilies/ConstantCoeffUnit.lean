import Desingularization.SemistableReduction.SeriesFamilies.LogSubmersiveComposition
import Desingularization.SemistableReduction.SeriesFamilies.UnitDeterminantCoeff
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalStructure
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.LogSubmersive
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma exists_add_mem_of_mem_closure {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (v : Fin r → ℤ)
    (hv : v ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ))) : ∃ b ∈ Q, b + v ∈ Q := by
  induction hv using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨0, Q.zero_mem, by simpa using hx⟩
  | zero => exact ⟨0, Q.zero_mem, by simpa using Q.zero_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨b, hb, hbx⟩ := hx
    obtain ⟨b', hb', hby⟩ := hy
    refine ⟨b + b', Q.add_mem hb hb', ?_⟩
    have : b + b' + (x + y) = (b + x) + (b' + y) := by abel
    rw [this]; exact Q.add_mem hbx hby
  | neg x _ hx =>
    obtain ⟨b, hb, hbx⟩ := hx
    exact ⟨b + x, hbx, by simpa using hb⟩

lemma laurentMonomial_add_single {r : ℕ} (e : Fin r → Kˣ) (b : Fin r → ℤ) (i : Fin r) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (b + Pi.single i 1) = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e b * (e i : K) := by
  unfold Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial
  rw [← Units.val_mul]; congr 1
  simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_apply, hj]
  · simp

lemma one_mem_mono (π : Desingularization.LogRegularModels.IdealSheaf k K) (z : Subalgebra k K) (hπ : π z ⊆ z) : (1 : K) ∈ Desingularization.LogRegularModels.monomials π z := by
  refine ⟨z.one_mem, one_ne_zero, fun f hf => ⟨hπ hf, 1, ?_⟩⟩
  rw [pow_one]
  have hfz : f ∈ z := hπ hf
  exact Submodule.mem_span_singleton.2 ⟨⟨f, hfz⟩, mul_one f⟩

lemma hasCoeffsIn_one (z : Subalgebra k K) {σ : Type} : HasCoeffsIn (z : Set K) (1 : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_one]
  split_ifs
  · exact z.one_mem
  · exact z.zero_mem

lemma hasUnitCoeff_of_constantCoeff_eq_one (z : Subalgebra k K) {σ : Type} {F : MvPowerSeries σ K} (h : constantCoeff F = 1) :
    HasUnitCoeff z F := by
  refine ⟨0, ?_⟩
  rw [coeff_zero_eq_constantCoeff_apply, h]
  exact ⟨z.one_mem, one_ne_zero, by simpa using z.one_mem⟩

end Desingularization.SemistableReduction.BallFamilies.LogSubmersive

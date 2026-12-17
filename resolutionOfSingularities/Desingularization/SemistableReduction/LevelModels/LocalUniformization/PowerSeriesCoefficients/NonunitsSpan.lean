import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PresentationWordMembership
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussPointDescent
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem subset_span (R : Subalgebra vk.integer K) (S : Set K) : S ⊆ span R S := Submodule.subset_span

theorem mul_mem_span {R : Subalgebra vk.integer K} {S : Set K} {a x : K} (ha : a ∈ R) (hx : x ∈ span R S) :
    a * x ∈ span R S := Submodule.smul_mem _ (⟨a, ha⟩ : R) hx

theorem span_subset_of_subset {R : Subalgebra vk.integer K} {S : Set K} (h : S ⊆ R) : span R S ⊆ R := by
  intro x hx
  have hle : Submodule.span R S ≤ 1 :=
    Submodule.span_le.mpr fun s hs => Submodule.mem_one.mpr ⟨⟨s, h hs⟩, rfl⟩
  obtain ⟨y, hy⟩ := Submodule.mem_one.mp (hle hx)
  rw [← hy]
  exact y.2

theorem span_self (R : Subalgebra vk.integer K) : span R (R : Set K) = R := by
  apply Set.Subset.antisymm (span_subset_of_subset subset_rfl)
  exact subset_span R _

theorem span_subset_span_of_le {R R' : Subalgebra vk.integer K} (h : R ≤ R') {S : Set K} : span R S ⊆ span R' S := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact subset_span R' S hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx => exact mul_mem_span (h a.2) hx

theorem span_mono {R : Subalgebra vk.integer K} {S T : Set K} (h : S ⊆ T) : span R S ⊆ span R T :=
  Submodule.span_mono h

theorem span_span (R : Subalgebra vk.integer K) (S : Set K) : span R (span R S) = span R S := by
  unfold span; rw [Submodule.span_eq]

theorem span_subset_span_of_subset_span {R : Subalgebra vk.integer K} {S T : Set K} (h : S ⊆ span R T) : span R S ⊆ span R T := by
  have := span_mono (R := R) h
  rwa [span_span] at this

theorem exists_eq_mul_of_mem_span_singleton {R : Subalgebra vk.integer K} {g x : K} (hx : x ∈ span R {g}) : ∃ a ∈ R, x = a * g := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx
  exact ⟨a, a.2, ha.symm⟩

theorem isUnitIn_mono {R R' : Subalgebra vk.integer K} (h : R ≤ R') {f : K} (hf : IsUnitIn R f) : IsUnitIn R' f :=
  ⟨h hf.1, hf.2.1, h hf.2.2⟩

theorem isUnitIn_pow {R : Subalgebra vk.integer K} {f : K} (hf : IsUnitIn R f) (n : ℕ) : IsUnitIn R (f ^ n) :=
  ⟨R.pow_mem hf.1 n, pow_ne_zero n hf.2.1, by rw [← inv_pow]; exact R.pow_mem hf.2.2 n⟩

theorem mul_mem_nonunitsIn {R : Subalgebra vk.integer K} {a g : K} (ha : a ∈ R) (hg : g ∈ nonunitsIn R) : a * g ∈ nonunitsIn R := by
  refine ⟨R.mul_mem ha hg.1, fun hu => hg.2 ⟨hg.1, ?_, ?_⟩⟩
  · intro h0; exact hu.2.1 (by rw [h0, mul_zero])
  · have ha0 : a ≠ 0 := fun h0 => hu.2.1 (by rw [h0, zero_mul])
    have e : g⁻¹ = a * (a * g)⁻¹ := by
      have hg0 : g ≠ 0 := fun h0 => hu.2.1 (by rw [h0, mul_zero])
      field_simp
    rw [e]; exact R.mul_mem ha hu.2.2

theorem mem_nonunitsIn_of_not_isUnitIn_pow {R : Subalgebra vk.integer K} {f : K} (hf : f ∈ R) {n : ℕ} (h : ¬ IsUnitIn R (f ^ n)) : f ∈ nonunitsIn R :=
  ⟨hf, fun hu => h (isUnitIn_pow hu n)⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussPointDescent

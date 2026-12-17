import Desingularization.SemistableReduction.SeriesFamilies.GaussNormPresentationWords
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.GaussCenters
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem subset_span (R : Subalgebra k K) (S : Set K) : S ⊆ Desingularization.LogRegularModels.spanIn R S := Submodule.subset_span

theorem mul_mem_span {R : Subalgebra k K} {S : Set K} {a x : K} (ha : a ∈ R) (hx : x ∈ Desingularization.LogRegularModels.spanIn R S) :
    a * x ∈ Desingularization.LogRegularModels.spanIn R S := Submodule.smul_mem _ (⟨a, ha⟩ : R) hx

theorem span_subset_of_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : Desingularization.LogRegularModels.spanIn R S ⊆ R := by
  intro x hx
  have hle : Submodule.span R S ≤ 1 :=
    Submodule.span_le.mpr fun s hs => Submodule.mem_one.mpr ⟨⟨s, h hs⟩, rfl⟩
  obtain ⟨y, hy⟩ := Submodule.mem_one.mp (hle hx)
  rw [← hy]
  exact y.2

theorem span_coe_self (R : Subalgebra k K) : Desingularization.LogRegularModels.spanIn R (R : Set K) = R := by
  apply Set.Subset.antisymm (span_subset_of_subset subset_rfl)
  exact subset_span R _

theorem span_mono_subalgebra {R R' : Subalgebra k K} (h : R ≤ R') {S : Set K} : Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.spanIn R' S := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact subset_span R' S hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx => exact mul_mem_span (h a.2) hx

theorem span_mono {R : Subalgebra k K} {S T : Set K} (h : S ⊆ T) : Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.spanIn R T :=
  Submodule.span_mono h

theorem span_span (R : Subalgebra k K) (S : Set K) : Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.spanIn R S) = Desingularization.LogRegularModels.spanIn R S := by
  unfold Desingularization.LogRegularModels.spanIn; rw [Submodule.span_eq]

theorem span_subset_span_of_subset_span {R : Subalgebra k K} {S T : Set K} (h : S ⊆ Desingularization.LogRegularModels.spanIn R T) : Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.spanIn R T := by
  have := span_mono (R := R) h
  rwa [span_span] at this

theorem exists_eq_mul_of_mem_span_singleton {R : Subalgebra k K} {g x : K} (hx : x ∈ Desingularization.LogRegularModels.spanIn R {g}) : ∃ a ∈ R, x = a * g := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx
  exact ⟨a, a.2, ha.symm⟩

theorem isUnitIn_mono {R R' : Subalgebra k K} (h : R ≤ R') {f : K} (hf : Desingularization.LogRegularModels.IsUnitIn R f) : Desingularization.LogRegularModels.IsUnitIn R' f :=
  ⟨h hf.1, hf.2.1, h hf.2.2⟩

theorem isUnitIn_pow {R : Subalgebra k K} {f : K} (hf : Desingularization.LogRegularModels.IsUnitIn R f) (n : ℕ) : Desingularization.LogRegularModels.IsUnitIn R (f ^ n) :=
  ⟨R.pow_mem hf.1 n, pow_ne_zero n hf.2.1, by rw [← inv_pow]; exact R.pow_mem hf.2.2 n⟩

theorem mul_mem_nonUnits {R : Subalgebra k K} {a g : K} (ha : a ∈ R) (hg : g ∈ Desingularization.LogRegularModels.nonUnits R) : a * g ∈ Desingularization.LogRegularModels.nonUnits R := by
  refine ⟨R.mul_mem ha hg.1, fun hu => hg.2 ⟨hg.1, ?_, ?_⟩⟩
  · intro h0; exact hu.2.1 (by rw [h0, mul_zero])
  · have ha0 : a ≠ 0 := fun h0 => hu.2.1 (by rw [h0, zero_mul])
    have e : g⁻¹ = a * (a * g)⁻¹ := by
      have hg0 : g ≠ 0 := fun h0 => hu.2.1 (by rw [h0, mul_zero])
      field_simp
    rw [e]; exact R.mul_mem ha hu.2.2

theorem mem_nonUnits_of_not_isUnitIn_pow {R : Subalgebra k K} {f : K} (hf : f ∈ R) {n : ℕ} (h : ¬ Desingularization.LogRegularModels.IsUnitIn R (f ^ n)) : f ∈ Desingularization.LogRegularModels.nonUnits R :=
  ⟨hf, fun hu => h (isUnitIn_pow hu n)⟩

theorem exists_pow_eq_mul_of_mem_nonUnits (hB : SubalgebraSpectrumProperties k) {δ : Subalgebra k K} [IsDiscreteValuationRing δ] {h x : K} (hh : h ∈ δ)
    (h0 : h ≠ 0) (hx : x ∈ Desingularization.LogRegularModels.nonUnits δ) : ∃ n : ℕ, ∃ a ∈ δ, x ^ n = a * h := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible δ
  have hI : Ideal.span {(⟨h, hh⟩ : δ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    intro e
    exact h0 (congrArg Subtype.val e)
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI hϖ
  have hxm : (⟨x, hx.1⟩ : δ) ∈ IsLocalRing.maximalIdeal δ := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact hx.2 ((hB.isU_iff _).mpr hu)
  rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton'] at hxm
  obtain ⟨y, hy⟩ := hxm
  have hmem : (⟨x, hx.1⟩ : δ) ^ n ∈ Ideal.span {(⟨h, hh⟩ : δ)} := by
    rw [hn, ← hy, mul_pow]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hmem
  refine ⟨n, a, a.2, ?_⟩
  have := congrArg Subtype.val ha
  simp only [Subalgebra.coe_mul, Subalgebra.coe_pow] at this
  exact this.symm

end Desingularization.SemistableReduction.BallFamilies.GaussCenters

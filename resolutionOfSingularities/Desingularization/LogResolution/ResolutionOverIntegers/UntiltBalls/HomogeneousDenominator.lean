import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.HomogeneousSubidealLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator

universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {j : ℕ}

theorem isUnitIn_left_of_mul {R : Subalgebra k K} {a b : K} (h : IsUnitIn R (a * b)) (ha : a ∈ R) (hb : b ∈ R) : IsUnitIn R a := by
  obtain ⟨-, h0, hi⟩ := h
  have ha0 : a ≠ 0 := fun e => h0 (by rw [e, zero_mul])
  refine ⟨ha, ha0, ?_⟩
  have hb0 : b ≠ 0 := fun e => h0 (by rw [e, mul_zero])
  have : a⁻¹ = b * (a * b)⁻¹ := by field_simp
  rw [this]
  exact R.mul_mem hb hi

theorem spanIn_subset_of_subset {R : Subalgebra k K} {S T : Set K} (h : S ⊆ spanIn R T) : spanIn R S ⊆ spanIn R T := by
  intro x hx
  exact (Submodule.span_le.2 h) hx

theorem mem_spanIn_of_isUnitIn_mul {R : Subalgebra k K} {S : Set K} {h x : K} (hu : IsUnitIn R h) (hx : h * x ∈ spanIn R S) :
    x ∈ spanIn R S := by
  have : x = (⟨h⁻¹, hu.2.2⟩ : R) • (h * x) := by
    show x = h⁻¹ * (h * x)
    rw [← mul_assoc, inv_mul_cancel₀ hu.2.1, one_mul]
  rw [this]
  exact Submodule.smul_mem _ _ hx

variable [FaithfulSMul k K]

theorem one_not_mem_spanIn_of_isLocalSubalgebra (hb : ChartAxioms k) {R Rs : Subalgebra k K} (hRs : IsLocalSubalgebra Rs) (S0 : Set K)
    (hS : ∀ s ∈ S0, s ∈ Rs ∧ (IsUnitIn Rs s → IsUnitIn R s)) (h1 : (1 : K) ∉ spanIn R S0) : (1 : K) ∉ spanIn Rs S0 := by
  intro h
  have hsub : S0 ⊆ nonUnitsIn Rs := by
    intro s hs
    refine ⟨(hS s hs).1, fun hu => h1 ?_⟩
    have hu' := (hS s hs).2 hu
    apply mem_spanIn_of_isUnitIn_mul hu'
    rw [mul_one]
    exact Submodule.subset_span hs
  have h2 : spanIn Rs S0 ⊆ nonUnitsIn Rs := by
    rw [← hb.nonU_add hRs]
    exact spanIn_subset_of_subset (fun s hs => Submodule.subset_span (hsub hs))
  exact (h2 h).2 ⟨Rs.one_mem, one_ne_zero, by simpa using Rs.one_mem⟩

theorem exists_homogeneous_denominator (hg : GradingProperties k) {G : TorusGrading k K j} {A Rs : Subalgebra k K} (hi : G.IsHomogeneous A) (hRs : Rs ∈ spec A)
    {g : K} (hgR : g ∈ Rs) (hgh : IsHomogeneous G g) : ∃ h ∈ A, IsHomogeneous G h ∧ IsUnitIn Rs h ∧ h * g ∈ A := by
  have hg1 : g ∈ spanIn Rs {1} := by
    have : g = (⟨g, hgR⟩ : Rs) • (1 : K) := by
      show g = g * 1
      rw [mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  obtain ⟨h, hA, hh, hu, hm⟩ := hg.denom hi hRs (by rintro f rfl; exact ⟨0, G.one⟩) hgh hg1
  refine ⟨h, hA, hh, hu, ?_⟩
  obtain ⟨c, hc, e⟩ := mem_spanIn_singleton.1 hm
  rw [e, mul_one]
  exact hc

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation

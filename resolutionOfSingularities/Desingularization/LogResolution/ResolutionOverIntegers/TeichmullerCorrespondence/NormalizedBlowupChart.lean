import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BlowupChartAlgebra
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesSpecializationCriterion
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem exists_mem_spec_normalizedBlowupChart_of_mem (hV : VarietyProperties k) (hN : NormalizedBlowupProperties k) {Ach : Subalgebra k K} {T : Set K} {J : IdealSheaf k K}
    (hch : IsNormalAffineChart Ach) (hT : T ⊆ Ach) (hJ : ∀ R₀ ∈ spec Ach, J R₀ = spanIn R₀ T) {R : Subalgebra k K}
    (hR : R ∈ normalizedBlowup (spec Ach) J) : ∃ s ∈ T, s ≠ 0 ∧ R ∈ spec (normalizedBlowupChart Ach T s) := by
  have hAR : Ach ≤ R := by
    obtain ⟨R₀, hR₀, j, hj, hj0, A, hA, hRA, hdom⟩ := hR
    exact (le_of_mem_spec hR₀).trans hdom.1
  exact (hN.charts (hV.spec_var hch) subset_rfl ⟨hT, hJ⟩).1 ⟨hR, hAR⟩

theorem normalizedBlowupChart_le_and_div_mem_of_mem_spec (hB : ChartAxioms k) {Ach : Subalgebra k K} {T : Set K} {s : K} {R : Subalgebra k K}
    (hRs : R ∈ spec (normalizedBlowupChart Ach T s)) :
    normalizedBlowupChart Ach T s ≤ R ∧ IsNormal R ∧ Ach ≤ R ∧ ∀ t ∈ T, t / s ∈ R := by
  have h1 : normalizedBlowupChart Ach T s ≤ R := le_of_mem_spec hRs
  exact ⟨h1, isNormal_of_mem_spec (isNormal_normalization hB _) hRs, (le_normalizedBlowupChart Ach T s).trans h1,
    fun t ht => h1 (div_mem_normalizedBlowupChart Ach s ht)⟩

theorem idealNorm_eq_toFun_of_div_mem (hV : VarietyProperties k) (hP : ValuativePointProperties k) {Ach : Subalgebra k K} {T : Finset K} {J : IdealSheaf k K}
    (hch : IsNormalAffineChart Ach) (hT : ((T : Set K)) ⊆ Ach) (hJ : ∀ R₀ ∈ spec Ach, J R₀ = spanIn R₀ T)
    {w : LocalSeminorm k K} {R : Subalgebra k K} (hw : ∃ R₀ ∈ spec Ach, w.IsCentredAt R₀) (c : w.IsCentredAt R)
    (hAR : Ach ≤ R) {s : K} (hs : s ∈ T) (hs0 : s ≠ 0) (hTs : ∀ t ∈ T, t / s ∈ R) :
    idealNorm (spec Ach) J w = w.v s := by
  obtain ⟨R₀, hR₀, c₀⟩ := hw
  have hTR₀ : (T : Set K) ⊆ R₀ := hT.trans (le_of_mem_spec hR₀)
  obtain ⟨⟨g, hg, hgv⟩, hle⟩ := hP.norm (W := spec Ach) (J := J) (hV.spec_var hch) hR₀ c₀ T.finite_toSet
    ⟨s, hs⟩ hTR₀ (hJ R₀ hR₀)
  refine le_antisymm ?_ (hle s (by rw [hJ R₀ hR₀]; exact Submodule.subset_span hs))
  rw [hgv]
  have hgs : g = g / s * s := (div_mul_cancel₀ g hs0).symm
  have hsR : s ∈ R := hAR (hT hs)
  have hgsR : g / s ∈ R := hTs g hg
  rw [hgs, w.mul _ (c.1 hgsR) _ (c.1 hsR)]
  exact mul_le_of_le_one_left (w.nonneg s) (c.2 _ hgsR).1

theorem div_mem_of_mem_span {Ach R : Subalgebra k K} {T : Set K} {s : K} (hAR : Ach ≤ R)
    (hTR : ∀ t ∈ T, t / s ∈ R) : ∀ x ∈ Submodule.span Ach T, x / s ∈ R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hTR y hy
  | zero => simp
  | add a b _ _ ha hb => rw [add_div]; exact add_mem ha hb
  | smul r a _ ha =>
    show (r : K) * a / s ∈ R
    rw [mul_div_assoc]; exact mul_mem (hAR r.2) ha

theorem div_pow_mem_of_mem_span_pow {Ach R : Subalgebra k K} {T : Set K} {s : K} (hAR : Ach ≤ R)
    (hTR : ∀ t ∈ T, t / s ∈ R) : ∀ d : ℕ, ∀ x ∈ Submodule.span Ach T ^ d, x / s ^ d ∈ R := by
  intro d
  induction d with
  | zero =>
    intro x hx
    have hx' : x ∈ Ach := by simpa using hx
    rw [pow_zero, div_one]; exact hAR hx'
  | succ d ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun m hm n hn => ?_) (fun a b ha hb => ?_)
    · rw [pow_succ, mul_div_mul_comm]
      exact mul_mem (ih m hm) (div_mem_of_mem_span hAR hTR n hn)
    · rw [add_div]; exact add_mem ha hb

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesSpecializationCriterion

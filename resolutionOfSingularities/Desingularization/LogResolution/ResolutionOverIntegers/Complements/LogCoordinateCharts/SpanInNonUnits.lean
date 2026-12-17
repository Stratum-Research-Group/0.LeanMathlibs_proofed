import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.RadiusTorsorLaurent
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.DominatingLocalSubalgebra
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem le_of_mem_spec_of_chartAxioms (hB : ChartAxioms k) {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R :=
  (hB.spec_iff.1 h).2.1

theorem mem_spanIn_of_le_of_mem {R R' : Subalgebra k K} (hle : R ≤ R') {S : Set K} {x : K} (hx : x ∈ spanIn R S) :
    x ∈ spanIn R' S := by
  have hx' : x ∈ Submodule.span R S := hx
  show x ∈ Submodule.span R' S
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul a y _ hy =>
    have e : (a • y : K) = (⟨(a : K), hle a.2⟩ : R') • y := rfl
    rw [e]
    exact Submodule.smul_mem _ _ hy

theorem spanIn_subset {R : Subalgebra k K} {S : Set K} (hS : S ⊆ (R : Set K)) : spanIn R S ⊆ (R : Set K) := by
  intro x hx
  have hx' : x ∈ Submodule.span R S := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact R.zero_mem
  | add a b _ _ ha hb => exact R.add_mem ha hb
  | smul a y _ hy =>
    rw [Subalgebra.smul_def]
    exact R.mul_mem a.2 hy

theorem mem_spanIn_of_mem {R : Subalgebra k K} {S : Set K} {x : K} (hx : x ∈ S) : x ∈ spanIn R S :=
  Submodule.subset_span hx

theorem mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {r x : K} (hr : r ∈ R) (hx : x ∈ spanIn R S) :
    r * x ∈ spanIn R S := by
  have e : r * x = (⟨r, hr⟩ : R) • x := rfl
  rw [e]
  exact Submodule.smul_mem _ _ hx

theorem isUnitIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') {x : K} (hx : IsUnitIn R x) : IsUnitIn R' x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

theorem isUnitIn_of_not_mem_nonUnitsIn {R : Subalgebra k K} {x : K} (hx : x ∈ R) (h : x ∉ nonUnitsIn R) : IsUnitIn R x := by
  by_contra h'
  exact h ⟨hx, h'⟩

theorem mem_nonUnitsIn_of_mem_spanIn (hB : ChartAxioms k) {R : Subalgebra k K} (hR : IsLocalSubalgebra R) {S : Set K} (hS : S ⊆ nonUnitsIn R) {x : K}
    (hx : x ∈ spanIn R S) : x ∈ nonUnitsIn R := by
  have h1 : spanIn R S ⊆ spanIn R (nonUnitsIn R) := by
    intro y hy
    exact (Submodule.span_mono hS) hy
  rw [← hB.nonU_add hR]
  exact h1 hx

theorem one_not_mem_nonUnitsIn (R : Subalgebra k K) : (1 : K) ∉ nonUnitsIn R := fun h =>
  h.2 ⟨R.one_mem, one_ne_zero, by simp⟩

theorem le_of_dominates (hB : ChartAxioms k) (hV : VarietyProperties k) {W : PointSpace k K} (hW : IsNormalVariety W) {R₀ R₁ S : Subalgebra k K}
    (h₀ : R₀ ∈ W) (h₁ : R₁ ∈ W) (hS : IsLocalSubalgebra S) (hd : Dominates S R₀) (h₁S : R₁ ≤ S) : R₁ ≤ R₀ := by
  obtain ⟨O, hO, hOS⟩ := hB.val_ex hS
  have hO0 : Dominates O R₀ := ⟨hd.1.trans hOS.1, hd.2.trans hOS.2⟩
  obtain ⟨A, _, hR₁A, hAW⟩ := hV.pt hW h₁
  have hAO : A ≤ O := (le_of_mem_spec_of_chartAxioms hB hR₁A).trans (h₁S.trans hOS.1)
  obtain ⟨R₂, ⟨hR₂A, hd₂⟩, _⟩ := hB.centre (hB.val hO).1 hAO
  have hR : R₂ = R₀ := hV.dom_eq hW (hAW hR₂A) h₀ (hB.val hO).1 hd₂ hO0
  subst hR
  intro x hx
  obtain ⟨_, hloc⟩ := hB.spec_iff.1 hR₁A
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hloc.2 x hx
  have hbO : IsUnitIn O b := isUnitIn_of_le (h₁S.trans hOS.1) hbu
  have hbR : IsUnitIn R₂ b := isUnitIn_of_not_mem_nonUnitsIn (le_of_mem_spec_of_chartAxioms hB hR₂A hb) (fun h => (hd₂.2 h).2 hbO)
  rw [div_eq_mul_inv]
  exact R₂.mul_mem (le_of_mem_spec_of_chartAxioms hB hR₂A ha) hbR.2.2

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.DominatingLocalSubalgebra

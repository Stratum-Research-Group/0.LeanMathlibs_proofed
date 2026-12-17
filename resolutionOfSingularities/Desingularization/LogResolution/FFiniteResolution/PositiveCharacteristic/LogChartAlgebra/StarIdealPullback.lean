import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.WeightedOrder
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {X : BirationalSpace k K} {π₀ : IdealSheaf k K}
  {V : BirationalSpace k K}

theorem pullback_subset_of_isGoodOver (hGS : IsGoodOver X π₀ V) (R : Subalgebra k K) : pullback X π₀ R ⊆ R :=
  pullback_subset hGS.1 hGS.2.1 R

theorem isCoherentIdeal_pullback (hI : IdealSheafProperties k) (hGS : IsGoodOver X π₀ V) : IsCoherentIdeal V (pullback X π₀) :=
  (hI.pull_idl hGS.1 (isOpenIn_self hGS.2.2.1) hGS.2.2.2.1 hGS.2.1).1

theorem pullback_eq_spanIn_of_le (hI : IdealSheafProperties k) (hGS : IsGoodOver X π₀ V) {R R' : Subalgebra k K} (hR : R ∈ V) (hR' : R' ∈ V)
    (hle : R ≤ R') : pullback X π₀ R' = spanIn R' (pullback X π₀ R) :=
  hI.gen hGS.2.2.1 (isCoherentIdeal_pullback hI hGS) hR hR' hle

theorem monomials_pullback_subset_of_le (hI : IdealSheafProperties k) (hGS : IsGoodOver X π₀ V) {R R' : Subalgebra k K} (hR : R ∈ V) (hR' : R' ∈ V)
    (hle : R ≤ R') : monomials (pullback X π₀) R ⊆ monomials (pullback X π₀) R' :=
  monomials_subset_of_le hle (pullback_eq_spanIn_of_le hI hGS hR hR' hle)

theorem spanIn_subset_spanIn_of_le {A R : Subalgebra k K} (hle : A ≤ R) (S : Set K) : spanIn A S ⊆ spanIn R S := by
  intro x hx
  change x ∈ Submodule.span A S at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have e : r • x = (⟨r, hle r.2⟩ : R) • x := rfl
    rw [e]
    exact Submodule.smul_mem _ _ hx

theorem subset_spanIn_of_isUnitIn {R : Subalgebra k K} {S : Set K} {t : K} (ht : t ∈ spanIn R S) (hu : IsUnitIn R t) :
    (R : Set K) ⊆ spanIn R S := by
  intro x hx
  have e : x = (⟨x * t⁻¹, R.mul_mem hx hu.2.2⟩ : R) • t := by
    rw [Subalgebra.smul_def]
    change x = x * t⁻¹ * t
    field_simp [hu.2.1]
  rw [e]
  exact Submodule.smul_mem _ _ ht

theorem spanIn_monomials_eq_self {π : IdealSheaf k K} {R : Subalgebra k K} (hπ : π R ⊆ R) : spanIn R (monomials π R) = R := by
  apply Set.Subset.antisymm (spanIn_subset_self fun m (hm : m ∈ monomials π R) => hm.1)
  exact subset_spanIn_of_isUnitIn (Submodule.subset_span (one_mem_monomials hπ)) (LocalSubalgebras.isUnitIn_one R)

theorem starIdeal_eq_self_of_not_le {π : IdealSheaf k K} {η R : Subalgebra k K} {w : components V π η → ℚ} {N : ℕ} (hπ : π R ⊆ R)
    (h : ¬ R ≤ η) : starIdeal V π η w N R = R := by
  unfold starIdeal
  have e : {m | m ∈ monomials π R ∧ (R ≤ η → (N : ℚ) ≤ weightedOrder V π η w m)} = monomials π R := by
    ext m
    simp [h]
  rw [e, spanIn_monomials_eq_self hπ]

theorem isUnitIn_pow {R : Subalgebra k K} {x : K} (h : IsUnitIn R x) (n : ℕ) : IsUnitIn R (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact LocalSubalgebras.isUnitIn_one R
  | succ n ih => rw [pow_succ]; exact LocalSubalgebras.IsUnitIn.mul ih h

theorem mem_spec_of_le_of_mem (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hV : IsNormalSeparatedVariety V) {A R R' : Subalgebra k K}
    (hRA : R ∈ spec A) (hR : R ∈ V) (hR' : R' ∈ V) (hle : R ≤ R') : R' ∈ spec A :=
  hB.trans hRA ((hVar.gen hV hR).2 ⟨hR', hle⟩)
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals

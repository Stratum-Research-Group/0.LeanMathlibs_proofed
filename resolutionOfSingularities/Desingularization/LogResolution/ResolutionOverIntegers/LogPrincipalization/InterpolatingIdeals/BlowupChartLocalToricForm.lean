import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.NormalizationSpecMembership
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem spanIn_subset_of_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul a x _ hx => rw [Submonoid.smul_def, smul_eq_mul]; exact R.mul_mem a.2 hx

theorem spanIn_subset_spanIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') {S : Set K} : spanIn R S ⊆ spanIn R' S := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have e : a • x = (⟨(a : K), h a.2⟩ : R') • x := rfl
    rw [e]; exact Submodule.smul_mem _ _ hx

theorem spanIn_spanIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') (S : Set K) : spanIn R' (spanIn R S) = spanIn R' S := by
  apply le_antisymm
  · show Submodule.span R' (spanIn R S) ≤ Submodule.span R' S
    rw [Submodule.span_le]; exact spanIn_subset_spanIn_of_le h
  · show Submodule.span R' S ≤ Submodule.span R' (spanIn R S)
    exact Submodule.span_mono (fun x hx => Submodule.subset_span hx)

theorem spanIn_singleton_eq_of_eq_unit_mul {R : Subalgebra k K} {a g u : K} (hu : IsUnitIn R u) (ha : a = u * g) : spanIn R {a} = spanIn R {g} := by
  apply le_antisymm
  · show Submodule.span R {a} ≤ Submodule.span R {g}
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.mem_span_singleton.2 ⟨⟨u, hu.1⟩, by rw [ha]; rfl⟩
  · show Submodule.span R {g} ≤ Submodule.span R {a}
    rw [Submodule.span_le, Set.singleton_subset_iff]
    refine Submodule.mem_span_singleton.2 ⟨⟨u⁻¹, hu.2.2⟩, ?_⟩
    show u⁻¹ * a = g
    rw [ha, ← mul_assoc, inv_mul_cancel₀ hu.2.1, one_mul]

theorem exists_unit_mul_mem_of_mem_adjoin {D R' : Subalgebra k K} {Y : Set K} (hY : ∀ y ∈ Y, ∃ d ∈ D, IsUnitIn R' d ∧ d * y ∈ D) :
    ∀ y ∈ Algebra.adjoin k Y, ∃ d ∈ D, IsUnitIn R' d ∧ d * y ∈ D := by
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact hY x hx
  | algebraMap r => exact ⟨1, D.one_mem, isUnitIn_one R', by rw [one_mul]; exact D.algebraMap_mem r⟩
  | add x y _ _ hx hy =>
    obtain ⟨d₁, h₁D, h₁U, h₁⟩ := hx
    obtain ⟨d₂, h₂D, h₂U, h₂⟩ := hy
    refine ⟨d₁ * d₂, D.mul_mem h₁D h₂D, isUnitIn_mul h₁U h₂U, ?_⟩
    have e : d₁ * d₂ * (x + y) = d₂ * (d₁ * x) + d₁ * (d₂ * y) := by ring
    rw [e]; exact D.add_mem (D.mul_mem h₂D h₁) (D.mul_mem h₁D h₂)
  | mul x y _ _ hx hy =>
    obtain ⟨d₁, h₁D, h₁U, h₁⟩ := hx
    obtain ⟨d₂, h₂D, h₂U, h₂⟩ := hy
    refine ⟨d₁ * d₂, D.mul_mem h₁D h₂D, isUnitIn_mul h₁U h₂U, ?_⟩
    have e : d₁ * d₂ * (x * y) = (d₁ * x) * (d₂ * y) := by ring
    rw [e]; exact D.mul_mem h₁ h₂

theorem isLocalToricForm_blowupChart_of_one_mem [FaithfulSMul k K] (hB : ChartAxioms k) {π₁ π' : IdealSheaf k K} {B₀ R₁ R' : Subalgebra k K} {G m₁ : Set K} {j : K}
    (hpt : IsChartPoint R₁) (hM1 : IsLocalToricForm B₀ G π₁ R₁) (hm₁ : m₁ = spanIn R₁ (m₁ ∩ boundaryMonoid π₁ R₁)) (hj : j ∈ m₁)
    (hR' : R' ∈ spec (normalization (Algebra.adjoin k ((R₁ : Set K) ∪ (fun f => f / j) '' m₁))))
    (hj0 : j ≠ 0) (hdom : Dominates R' R₁) (hπ' : π' R' = spanIn R' (π₁ R₁)) (h1 : (1 : K) ∈ π₁ R₁) {m₀ : K}
    (hm₀ : m₀ ∈ m₁ ∩ boundaryMonoid π₁ R₁) : IsLocalToricForm B₀ G π' R' := by
  have hm1R : m₁ ⊆ R₁ := by
    rw [hm₁]; exact spanIn_subset_of_subset (fun x hx => hx.2.1)
  have hm₀U : IsUnitIn R₁ m₀ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.isUnitIn_of_one_mem_radicalIn hm₀.2.1 (hm₀.2.2.2 h1)
  have h1m : (1 : K) ∈ m₁ := by
    have hsp : m₀ ∈ spanIn R₁ (m₁ ∩ boundaryMonoid π₁ R₁) := Submodule.subset_span hm₀
    have e : (1 : K) = (⟨m₀⁻¹, hm₀U.2.2⟩ : R₁) • m₀ := by
      show (1 : K) = m₀⁻¹ * m₀; rw [inv_mul_cancel₀ hm₀U.2.1]
    rw [hm₁, e]; exact Submodule.smul_mem _ _ hsp
  have hNR : normalization (Algebra.adjoin k ((R₁ : Set K) ∪ (fun f => f / j) '' m₁)) ≤ R' :=
    RadiusTorsor.le_of_mem_spec hR'
  have hjinv : j⁻¹ ∈ R' := by
    have hmem : (1 : K) / j ∈ Algebra.adjoin k ((R₁ : Set K) ∪ (fun f => f / j) '' m₁) :=
      Algebra.subset_adjoin (Or.inr ⟨1, h1m, rfl⟩)
    rw [one_div] at hmem
    exact hNR (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.le_normalization _ hmem)
  have hjR : j ∈ R₁ := hm1R hj
  have hjU : IsUnitIn R₁ j := by
    by_contra hn
    exact (hdom.2 ⟨hjR, hn⟩).2 ⟨hdom.1 hjR, hj0, hjinv⟩
  have hadj : Algebra.adjoin k ((R₁ : Set K) ∪ (fun f => f / j) '' m₁) = R₁ := by
    refine le_antisymm (Algebra.adjoin_le (Set.union_subset subset_rfl ?_)) (fun x hx => Algebra.subset_adjoin (Or.inl hx))
    rintro _ ⟨f, hf, rfl⟩
    show f / j ∈ R₁
    rw [div_eq_mul_inv]; exact R₁.mul_mem (hm1R hf) hjU.2.2
  rw [hadj, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.OrderLattice.normalization_eq_self_of_isChartPoint hB hpt] at hR'
  have hR'loc : IsLocalSubalgebra R' := (hB.spec_iff.1 hR').1
  have hR₁loc : IsLocalSubalgebra R₁ := by
    obtain ⟨A, -, hRA⟩ := hpt; exact (hB.spec_iff.1 hRA).1
  obtain ⟨R, -, huniq⟩ := hB.centre hR'loc hdom.1
  have e1 := huniq R₁ ⟨hB.self hR₁loc, hdom⟩
  have e2 := huniq R' ⟨hR', ⟨le_rfl, fun _ h => h⟩⟩
  obtain rfl : R' = R₁ := e2.trans e1.symm
  refine ⟨hM1.1, fun m hm => ⟨m, 1, ?_, one_mem_laurentMonomials G, (mul_one m).symm⟩⟩
  have h1' : (1 : K) ∈ π' R' := by rw [hπ']; exact Submodule.subset_span h1
  exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.isUnitIn_of_one_mem_radicalIn hm.1 (hm.2.2 h1')

end
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions

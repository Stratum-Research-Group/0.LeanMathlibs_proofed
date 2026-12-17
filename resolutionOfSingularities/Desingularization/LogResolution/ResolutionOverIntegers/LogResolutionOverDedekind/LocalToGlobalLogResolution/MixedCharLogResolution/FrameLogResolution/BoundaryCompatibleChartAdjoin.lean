import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.UnitMonomialZpow
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonoidAdjoinDifferences
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem mul_mem_nonUnitsIn {R : Subalgebra k K} {a b : K} (ha : a ∈ nonUnitsIn R) (hb : b ∈ R) : a * b ∈ nonUnitsIn R := by
  refine ⟨R.mul_mem ha.1 hb, fun hu => ha.2 ⟨ha.1, fun h0 => hu.2.1 (by rw [h0, zero_mul]), ?_⟩⟩
  have hb0 : b ≠ 0 := fun h0 => hu.2.1 (by rw [h0, mul_zero])
  have e : a⁻¹ = b * (a * b)⁻¹ := by
    have ha0 : a ≠ 0 := fun h0 => hu.2.1 (by rw [h0, zero_mul])
    field_simp
  rw [e]
  exact R.mul_mem hb hu.2.2

theorem isBoundaryCompatibleChart_adjoin_unitMonomial (hB : ChartAxioms k) {π : IdealSheaf k K} {m : ℕ} {D : Fin m → Set (Subalgebra k K)}
    {A₂ A' : Subalgebra k K} {r : ℕ} {Q Q' : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
    {α β q₀ : Fin r → ℤ} (hle : A₂ ≤ A')
    (hA' : A' = Algebra.adjoin k ((A₂ : Set K) ∪ {f | ∃ q ∈ Q', f = unitMonomial e q}))
    (hQA : ∀ q ∈ Q, unitMonomial e q ∈ A₂) (hα : α ∈ Q) (hβ : β ∈ Q) (hq₀ : q₀ ∈ Q)
    (hcov : ∀ a ∈ Q', ∃ b ∈ Q, ∃ s t : ℤ, a = b + s • α + t • q₀) (hneg : ∃ a ∈ Q', ∃ s : ℤ, -q₀ = a + s • α)
    (hπ : ∀ R' ∈ spec A', ∀ R'' ∈ spec A₂, Dominates R' R'' → π R' = spanIn R' (π R''))
    (hbd : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsBoundaryCompatibleChart π D A₂ e α β) : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsBoundaryCompatibleChart π D A' e α β := by
  have hcon : ∀ R' ∈ spec A', ∃ R'' ∈ spec A₂, Dominates R' R'' := by
    intro R' hR'
    obtain ⟨R'', ⟨h1, h2⟩, -⟩ := hB.centre (hB.spec_iff.1 hR').1 (hle.trans (hB.spec_iff.1 hR').2.1)
    exact ⟨R'', h1, h2⟩
  have hπA : ∀ R' ∈ spec A', π R' = spanIn R' {unitMonomial e α} := by
    intro R' hR'
    obtain ⟨R'', hR'', hd⟩ := hcon R' hR'
    rw [hπ R' hR' R'' hR'' hd, (hbd R'' hR'').1, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogBlowupSequence.spanIn_spanIn_of_le hd.1]
  have hαA' : unitMonomial e α ∈ A' := hle (hQA α hα)
  have hβA' : unitMonomial e β ∈ A' := hle (hQA β hβ)
  intro R' hR'
  refine ⟨hπA R' hR', ?_⟩
  have hA'R' : A' ≤ R' := (hB.spec_iff.1 hR').2.1
  by_cases hu : IsUnitIn R' (unitMonomial e α)
  · exact (hbd R' (mem_spec_of_isUnitIn_unitMonomial hB hle hA' hQA hα hq₀ hcov hneg hR' hu)).2
  obtain ⟨R'', hR'', hd⟩ := hcon R' hR'
  have hR''A₂ : A₂ ≤ R'' := (hB.spec_iff.1 hR'').2.1
  apply Set.Subset.antisymm
  · have hgen : {f | ∃ a ∈ π R', ∃ b ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal D R', f = a * b} ⊆ radicalIn R' {unitMonomial e β} := by
      rintro f ⟨a, ha, b, hb, rfl⟩
      rw [hπA R' hR'] at ha
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
      rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc]
      refine Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension.mul_mem_radicalIn c.2 ?_
      refine mem_radicalIn_singleton_of_forall_mem_spec (R'.mul_mem (hA'R' hαA') hb.1) (hA'R' hβA') (fun R₂ hR₂ hβN => ?_)
      have hR₂A' : R₂ ∈ spec A' := hB.trans hR' hR₂
      have hR'R₂ : R' ≤ R₂ := (hB.spec_iff.1 hR₂).2.1
      by_cases hu₂ : IsUnitIn R₂ (unitMonomial e α)
      · have hR₂A : R₂ ∈ spec A₂ := mem_spec_of_isUnitIn_unitMonomial hB hle hA' hQA hα hq₀ hcov hneg hR₂A' hu₂
        have hmem : unitMonomial e α * b ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R₂ := by
          refine Submodule.subset_span ⟨unitMonomial e α, ?_, b, allDivisorsIdeal_mono hR'R₂ hb, rfl⟩
          rw [hπA R₂ hR₂A']
          exact Submodule.subset_span rfl
        have h2 : unitMonomial e α * b ∈ radicalIn R₂ (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R₂) :=
          ⟨R₂.mul_mem (hR'R₂ (hA'R' hαA')) (hR'R₂ hb.1), 1, by
            rw [pow_one]; exact Submodule.subset_span hmem⟩
        rw [(hbd R₂ hR₂A).2] at h2
        exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.radicalIn_singleton_subset_nonUnitsIn hβN h2
      · exact mul_mem_nonUnitsIn ⟨hR'R₂ (hA'R' hαA'), hu₂⟩ (hR'R₂ hb.1)
    intro f hf
    obtain ⟨hfR, n, hn⟩ := hf
    refine mem_radicalIn_of_pow_mem hfR (n := n) ?_
    exact spanIn_subset_radicalIn_singleton (X := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R') (spanIn_subset_radicalIn_singleton hgen) hn
  · intro f hf
    obtain ⟨hfR, n, hn⟩ := hf
    have hsub : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R'' ⊆ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R' := by
      refine spanIn_mono hd.1 ?_
      rintro x ⟨a, ha, b, hb, rfl⟩
      refine ⟨a, ?_, b, allDivisorsIdeal_mono hd.1 hb, rfl⟩
      rw [hπA R' hR']
      rw [(hbd R'' hR'').1] at ha
      exact spanIn_mono hd.1 subset_rfl ha
    have e1 : spanIn R'' (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R'') = Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R'' :=
      spanIn_spanIn R'' _
    have e2 : spanIn R' (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R') = Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R' :=
      spanIn_spanIn R' _
    have hβr : unitMonomial e β ∈ radicalIn R' (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R') := by
      have h1 : unitMonomial e β ∈ radicalIn R'' (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R'') := by
        rw [(hbd R'' hR'').2]
        exact ⟨hR''A₂ (hQA β hβ), 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
      obtain ⟨-, m', hm⟩ := h1
      refine ⟨hA'R' hβA', m', ?_⟩
      rw [e1] at hm
      rw [e2]
      exact hsub hm
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hn
    obtain ⟨-, m', hm⟩ := hβr
    refine ⟨hfR, n * m', ?_⟩
    have e3 : f ^ (n * m') = c ^ m' • (unitMonomial e β) ^ m' := by
      rw [pow_mul, ← hc, smul_pow]
    rw [e3]
    exact Submodule.smul_mem _ _ hm

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonoidAdjoinDifferences

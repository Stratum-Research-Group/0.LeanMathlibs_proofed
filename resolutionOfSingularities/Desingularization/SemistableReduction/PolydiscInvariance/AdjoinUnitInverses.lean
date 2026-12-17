import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.InvariantPrincipalChartCover
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.CubeTranslations.StableIdealHomogeneousComponents
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes Submodule
universe u

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable (i : K →ₐ[k] K') (C : Subalgebra k K') (chart R1 : Subalgebra k K)

def adjoinUnitInverses : Subalgebra k K' :=
  Algebra.adjoin k ((C : Set K') ∪ {y | ∃ s ∈ chart, Desingularization.LogRegularModels.IsUnitIn R1 s ∧ y = (i s)⁻¹})

variable {i C chart R1}

theorem exists_eq_div_of_mem_adjoinUnitInverses (hAC : chart.map i ≤ C) {y : K'} (hy : y ∈ adjoinUnitInverses i C chart R1) :
    ∃ c ∈ C, ∃ s ∈ chart, Desingularization.LogRegularModels.IsUnitIn R1 s ∧ y = c / i s := by
  unfold adjoinUnitInverses at hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨s, hs, hU, rfl⟩
    · exact ⟨x, hx, 1, chart.one_mem, isUnitIn_one R1, by simp⟩
    · exact ⟨1, C.one_mem, s, hs, hU, by rw [one_div]⟩
  | algebraMap r => exact ⟨algebraMap k K' r, C.algebraMap_mem r, 1, chart.one_mem, isUnitIn_one R1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c1, hc1, s1, hs1, hU1, rfl⟩ := hx
    obtain ⟨c2, hc2, s2, hs2, hU2, rfl⟩ := hy
    have h1 : i s1 ≠ 0 := by simpa using hU1.2.1
    have h2 : i s2 ≠ 0 := by simpa using hU2.2.1
    refine ⟨c1 * i s2 + c2 * i s1, C.add_mem (C.mul_mem hc1 (hAC ⟨s2, hs2, rfl⟩)) (C.mul_mem hc2 (hAC ⟨s1, hs1, rfl⟩)),
      s1 * s2, chart.mul_mem hs1 hs2, isUnitIn_mul hU1 hU2, ?_⟩
    rw [map_mul]; field_simp
  | mul x y _ _ hx hy =>
    obtain ⟨c1, hc1, s1, hs1, hU1, rfl⟩ := hx
    obtain ⟨c2, hc2, s2, hs2, hU2, rfl⟩ := hy
    refine ⟨c1 * c2, C.mul_mem hc1 hc2, s1 * s2, chart.mul_mem hs1 hs2, isUnitIn_mul hU1 hU2, ?_⟩
    rw [map_mul]; field_simp

theorem isUnitIn_map_of_adjoinUnitInverses_le (hAC : chart.map i ≤ C) {Q : Subalgebra k K'} (hQ : adjoinUnitInverses i C chart R1 ≤ Q) {s : K} (hs : s ∈ chart)
    (hU : Desingularization.LogRegularModels.IsUnitIn R1 s) : Desingularization.LogRegularModels.IsUnitIn Q (i s) := by
  refine ⟨hQ (Algebra.subset_adjoin (Or.inl (hAC ⟨s, hs, rfl⟩))), by simpa using hU.2.1, ?_⟩
  exact hQ (Algebra.subset_adjoin (Or.inr ⟨s, hs, hU, rfl⟩))

theorem mem_spec_and_map_le_of_mem_spec_adjoinUnitInverses (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hR1 : R1 ∈ Desingularization.LogRegularModels.spec chart) (hAC : chart.map i ≤ C) {Q : Subalgebra k K'}
    (hQ : Q ∈ Desingularization.LogRegularModels.spec (adjoinUnitInverses i C chart R1)) : Q ∈ Desingularization.LogRegularModels.spec C ∧ R1.map i ≤ Q := by
  obtain ⟨hQl, hCQ, hfrac⟩ := hB.spec_iff.1 hQ
  have hCC : C ≤ adjoinUnitInverses i C chart R1 := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  refine ⟨hB.spec_iff.2 ⟨hQl, hCC.trans hCQ, fun x hx => ?_⟩, ?_⟩
  · obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hfrac x hx
    obtain ⟨c1, hc1, s1, hs1, hU1, rfl⟩ := exists_eq_div_of_mem_adjoinUnitInverses hAC ha
    obtain ⟨c2, hc2, s2, hs2, hU2, rfl⟩ := exists_eq_div_of_mem_adjoinUnitInverses hAC hb
    have u1 := isUnitIn_map_of_adjoinUnitInverses_le hAC hCQ hs1 hU1
    have u2 := isUnitIn_map_of_adjoinUnitInverses_le hAC hCQ hs2 hU2
    refine ⟨c1 * i s2, C.mul_mem hc1 (hAC ⟨s2, hs2, rfl⟩), c2 * i s1, C.mul_mem hc2 (hAC ⟨s1, hs1, rfl⟩), ?_, ?_⟩
    · have e : c2 * i s1 = c2 / i s2 * (i s2 * i s1) := by field_simp [u2.2.1]
      rw [e]; exact isUnitIn_mul hbU (isUnitIn_mul u2 u1)
    · have h1 := u1.2.1; have h2 := u2.2.1
      have hc2' : c2 ≠ 0 := by
        intro h0; apply hbU.2.1; rw [h0, zero_div]
      field_simp
  · intro x hx
    obtain ⟨r, hr, rfl⟩ := Subalgebra.mem_map.1 hx
    obtain ⟨-, hfr⟩ := (hB.spec_iff.1 hR1).2
    obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hfr r hr
    rw [map_div₀, div_eq_mul_inv]
    exact hCQ (Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl (hAC ⟨a, ha, rfl⟩)))
      (Algebra.subset_adjoin (Or.inr ⟨b, hb, hbU, rfl⟩)))

theorem exists_mul_mem_spanIn_of_mem_spanIn_adjoinUnitInverses (hAC : chart.map i ≤ C) {S : Set K'} {x : K'} (hx : x ∈ Desingularization.LogRegularModels.spanIn (adjoinUnitInverses i C chart R1) S) :
    ∃ s ∈ chart, Desingularization.LogRegularModels.IsUnitIn R1 s ∧ i s * x ∈ Desingularization.LogRegularModels.spanIn C S := by
  unfold Desingularization.LogRegularModels.spanIn at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact ⟨1, chart.one_mem, isUnitIn_one R1, by rw [map_one, one_mul]; exact mem_spanIn_of_mem hy⟩
  | zero => exact ⟨1, chart.one_mem, isUnitIn_one R1, by rw [mul_zero]; exact zero_mem (span C S)⟩
  | add a b _ _ ha hb =>
    obtain ⟨s1, hs1, hU1, h1⟩ := ha
    obtain ⟨s2, hs2, hU2, h2⟩ := hb
    refine ⟨s1 * s2, chart.mul_mem hs1 hs2, isUnitIn_mul hU1 hU2, ?_⟩
    have e : i (s1 * s2) * (a + b) = (⟨i s2, hAC ⟨s2, hs2, rfl⟩⟩ : C) • (i s1 * a) +
        (⟨i s1, hAC ⟨s1, hs1, rfl⟩⟩ : C) • (i s2 * b) := by
      show _ = i s2 * (i s1 * a) + i s1 * (i s2 * b)
      rw [map_mul]; ring
    rw [e]
    unfold Desingularization.LogRegularModels.spanIn at *
    exact add_mem (smul_mem _ _ h1) (smul_mem _ _ h2)
  | smul r a _ ha =>
    obtain ⟨s, hs, hU, h⟩ := ha
    obtain ⟨c, hc, s', hs', hU', hr⟩ := exists_eq_div_of_mem_adjoinUnitInverses hAC r.2
    have h' : i s' ≠ 0 := by simpa using hU'.2.1
    refine ⟨s * s', chart.mul_mem hs hs', isUnitIn_mul hU hU', ?_⟩
    have e : i (s * s') * (r • a) = (⟨c, hc⟩ : C) • (i s * a) := by
      show i (s * s') * ((r : K') * a) = c * (i s * a)
      rw [hr, map_mul]; field_simp
    rw [e]
    unfold Desingularization.LogRegularModels.spanIn at *
    exact smul_mem _ _ h

theorem exists_unit_mul_mem_spanIn_of_forall_mem_spanIn (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hR1 : R1 ∈ Desingularization.LogRegularModels.spec chart) (hAC : chart.map i ≤ C) {S : Set K'} {x : K'}
    (hx : ∀ Q ∈ Desingularization.LogRegularModels.spec C, R1.map i ≤ Q → x ∈ Desingularization.LogRegularModels.spanIn Q S) : ∃ s ∈ chart, Desingularization.LogRegularModels.IsUnitIn R1 s ∧ i s * x ∈ Desingularization.LogRegularModels.spanIn C S := by
  apply exists_mul_mem_spanIn_of_mem_spanIn_adjoinUnitInverses hAC
  rw [hB.span_local]
  intro Q hQ
  obtain ⟨h1, h2⟩ := mem_spec_and_map_le_of_mem_spec_adjoinUnitInverses hB hR1 hAC hQ
  exact hx Q h1 h2
end
end Desingularization.SemistableReduction.CubeTranslations.StableIdealHomogeneousComponents

import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.HomogeneousPrincipalChartCover
open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousComponentsOfStableIdeal
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Submodule
universe u

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable (i : K →ₐ[k] K') (C : Subalgebra k K') (baseAlgebra R1 : Subalgebra k K)

def adjoinInvUnits : Subalgebra k K' :=
  Algebra.adjoin k ((C : Set K') ∪ {y | ∃ s ∈ baseAlgebra, IsUnitIn R1 s ∧ y = (i s)⁻¹})

variable {i C baseAlgebra R1}

theorem exists_eq_div_of_mem_adjoinInvUnits (hAC : baseAlgebra.map i ≤ C) {y : K'} (hy : y ∈ adjoinInvUnits i C baseAlgebra R1) :
    ∃ c ∈ C, ∃ s ∈ baseAlgebra, IsUnitIn R1 s ∧ y = c / i s := by
  unfold adjoinInvUnits at hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨s, hs, hU, rfl⟩
    · exact ⟨x, hx, 1, baseAlgebra.one_mem, isUnitIn_one R1, by simp⟩
    · exact ⟨1, C.one_mem, s, hs, hU, by rw [one_div]⟩
  | algebraMap r =>
    exact ⟨algebraMap k K' r, C.algebraMap_mem r, 1, baseAlgebra.one_mem, isUnitIn_one R1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c1, hc1, s1, hs1, hU1, rfl⟩ := hx
    obtain ⟨c2, hc2, s2, hs2, hU2, rfl⟩ := hy
    have h1 : i s1 ≠ 0 := by simpa using hU1.2.1
    have h2 : i s2 ≠ 0 := by simpa using hU2.2.1
    refine ⟨c1 * i s2 + c2 * i s1,
      C.add_mem (C.mul_mem hc1 (hAC ⟨s2, hs2, rfl⟩)) (C.mul_mem hc2 (hAC ⟨s1, hs1, rfl⟩)),
      s1 * s2, baseAlgebra.mul_mem hs1 hs2, isUnitIn_mul hU1 hU2, ?_⟩
    rw [map_mul]; field_simp
  | mul x y _ _ hx hy =>
    obtain ⟨c1, hc1, s1, hs1, hU1, rfl⟩ := hx
    obtain ⟨c2, hc2, s2, hs2, hU2, rfl⟩ := hy
    refine ⟨c1 * c2, C.mul_mem hc1 hc2, s1 * s2, baseAlgebra.mul_mem hs1 hs2, isUnitIn_mul hU1 hU2, ?_⟩
    rw [map_mul]; field_simp

theorem isUnitIn_map_of_isUnitIn (hAC : baseAlgebra.map i ≤ C) {Q : Subalgebra k K'} (hQ : adjoinInvUnits i C baseAlgebra R1 ≤ Q) {s : K} (hs : s ∈ baseAlgebra)
    (hU : IsUnitIn R1 s) : IsUnitIn Q (i s) := by
  refine ⟨hQ (Algebra.subset_adjoin (Or.inl (hAC ⟨s, hs, rfl⟩))), by simpa using hU.2.1, ?_⟩
  exact hQ (Algebra.subset_adjoin (Or.inr ⟨s, hs, hU, rfl⟩))

theorem mem_spec_of_mem_spec_adjoinInvUnits (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hR1 : R1 ∈ spec baseAlgebra) (hAC : baseAlgebra.map i ≤ C) {Q : Subalgebra k K'}
    (hQ : Q ∈ spec (adjoinInvUnits i C baseAlgebra R1)) : Q ∈ spec C ∧ R1.map i ≤ Q := by
  obtain ⟨hQl, hCQ, hfrac⟩ := hB.spec_iff.1 hQ
  have hCC : C ≤ adjoinInvUnits i C baseAlgebra R1 := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  refine ⟨hB.spec_iff.2 ⟨hQl, hCC.trans hCQ, fun x hx => ?_⟩, ?_⟩
  · obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hfrac x hx
    obtain ⟨c1, hc1, s1, hs1, hU1, rfl⟩ := exists_eq_div_of_mem_adjoinInvUnits hAC ha
    obtain ⟨c2, hc2, s2, hs2, hU2, rfl⟩ := exists_eq_div_of_mem_adjoinInvUnits hAC hb
    have u1 := isUnitIn_map_of_isUnitIn hAC hCQ hs1 hU1
    have u2 := isUnitIn_map_of_isUnitIn hAC hCQ hs2 hU2
    refine ⟨c1 * i s2, C.mul_mem hc1 (hAC ⟨s2, hs2, rfl⟩), c2 * i s1,
      C.mul_mem hc2 (hAC ⟨s1, hs1, rfl⟩), ?_, ?_⟩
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

theorem exists_unit_mul_mem_spanIn_of_mem_adjoinInvUnits (hAC : baseAlgebra.map i ≤ C) {S : Set K'} {x : K'} (hx : x ∈ spanIn (adjoinInvUnits i C baseAlgebra R1) S) :
    ∃ s ∈ baseAlgebra, IsUnitIn R1 s ∧ i s * x ∈ spanIn C S := by
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    exact ⟨1, baseAlgebra.one_mem, isUnitIn_one R1, by rw [map_one, one_mul]; exact mem_spanIn_of_mem hy⟩
  | zero =>
    exact ⟨1, baseAlgebra.one_mem, isUnitIn_one R1, by rw [mul_zero]; exact zero_mem (span C S)⟩
  | add a b _ _ ha hb =>
    obtain ⟨s1, hs1, hU1, h1⟩ := ha
    obtain ⟨s2, hs2, hU2, h2⟩ := hb
    refine ⟨s1 * s2, baseAlgebra.mul_mem hs1 hs2, isUnitIn_mul hU1 hU2, ?_⟩
    have e : i (s1 * s2) * (a + b) = (⟨i s2, hAC ⟨s2, hs2, rfl⟩⟩ : C) • (i s1 * a) +
        (⟨i s1, hAC ⟨s1, hs1, rfl⟩⟩ : C) • (i s2 * b) := by
      show _ = i s2 * (i s1 * a) + i s1 * (i s2 * b)
      rw [map_mul]; ring
    rw [e]
    unfold spanIn at *
    exact add_mem (smul_mem _ _ h1) (smul_mem _ _ h2)
  | smul r a _ ha =>
    obtain ⟨s, hs, hU, h⟩ := ha
    obtain ⟨c, hc, s', hs', hU', hr⟩ := exists_eq_div_of_mem_adjoinInvUnits hAC r.2
    have h' : i s' ≠ 0 := by simpa using hU'.2.1
    refine ⟨s * s', baseAlgebra.mul_mem hs hs', isUnitIn_mul hU hU', ?_⟩
    have e : i (s * s') * (r • a) = (⟨c, hc⟩ : C) • (i s * a) := by
      show i (s * s') * ((r : K') * a) = c * (i s * a)
      rw [hr, map_mul]; field_simp
    rw [e]
    unfold spanIn at *
    exact smul_mem _ _ h

theorem exists_unit_mul_mem_spanIn_of_forall_mem_spanIn (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hR1 : R1 ∈ spec baseAlgebra) (hAC : baseAlgebra.map i ≤ C) {S : Set K'} {x : K'}
    (hx : ∀ Q ∈ spec C, R1.map i ≤ Q → x ∈ spanIn Q S) : ∃ s ∈ baseAlgebra, IsUnitIn R1 s ∧ i s * x ∈ spanIn C S := by
  apply exists_unit_mul_mem_spanIn_of_mem_adjoinInvUnits hAC
  rw [hB.span_local]
  intro Q hQ
  obtain ⟨h1, h2⟩ := mem_spec_of_mem_spec_adjoinInvUnits hB hR1 hAC hQ
  exact hx Q h1 h2
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousComponentsOfStableIdeal

import Foliation.AllRanks.Global.Stages.QuotientChartClosedPoints
import Foliation.AllRanks.Global.FieldCriterion.LocalFieldFromDecompositionRing
namespace Foliation.AllRanks.Global.Stages end Foliation.AllRanks.Global.Stages

noncomputable section

set_option linter.style.haveILetI false

universe u

namespace Foliation.AllRanks.Global.Stages.QuotientChart

open Desingularization.LogRegularModels Compat.Torification Stages Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem locAt_isLocalization (A : Subalgebra k E) (q : Ideal A) (hq : q.IsPrime) :
    letI := (Subalgebra.inclusion (InvariantIdeals.self_le_localizationAt A q)).toRingHom.toAlgebra
    IsLocalization.AtPrime (localizationAt A q) q := by
  letI := (Subalgebra.inclusion (InvariantIdeals.self_le_localizationAt A q)).toRingHom.toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨b, hb⟩
    have hb' : b ∉ q := hb
    have hb0 : (b : E) ≠ 0 := InvariantIdeals.coe_ne_zero_of_not_mem hb'
    have hinv : (b : E)⁻¹ ∈ localizationAt A q := InvariantIdeals.inv_mem_localizationAt_of_not_mem b hb'
    have h1 : (algebraMap A (localizationAt A q) b) * ⟨(b : E)⁻¹, hinv⟩ = 1 := by
      apply Subtype.ext
      show (b : E) * (b : E)⁻¹ = 1
      exact mul_inv_cancel₀ hb0
    exact ⟨⟨_, _, h1, (mul_comm _ _).trans h1⟩, rfl⟩
  · rintro ⟨z, hz⟩
    obtain ⟨a, b, hb, rfl⟩ := (InvariantIdeals.mem_localizationAt_iff_div hq).1 hz
    refine ⟨(a, ⟨b, hb⟩), ?_⟩
    apply Subtype.ext
    show (a : E) / (b : E) * (b : E) = (a : E)
    exact div_mul_cancel₀ _ (InvariantIdeals.coe_ne_zero_of_not_mem hb)
  · intro x y h
    refine ⟨1, ?_⟩
    have : x = y := Subalgebra.inclusion_injective _ h
    rw [this]

theorem mem_locAt_of_isIntegral (R : Subalgebra k E) (P : Ideal R) (hP : P.IsPrime) (Ω : Subalgebra k E)
    (hRΩ : R ≤ Ω) (hcl : ∀ y ∈ Ω, IsIntegral R y → y ∈ R) {y : E} (hyΩ : y ∈ Ω)
    (hy : IsIntegral (localizationAt R P) y) : y ∈ localizationAt R P := by
  letI : Algebra R (localizationAt R P) :=
    (Subalgebra.inclusion (InvariantIdeals.self_le_localizationAt R P)).toRingHom.toAlgebra
  haveI := locAt_isLocalization R P hP
  haveI : IsScalarTower R (localizationAt R P) E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨⟨s, hs⟩, hsx⟩ := IsIntegral.exists_multiple_integral_of_isLocalization P.primeCompl y hy
  rw [Submonoid.smul_def, Algebra.smul_def] at hsx
  have hsx' : IsIntegral R ((s : E) * y) := hsx
  have hsyR : (s : E) * y ∈ R := hcl _ (Ω.mul_mem (hRΩ s.2) hyΩ) hsx'
  have hs' : s ∉ P := hs
  have hs0 : (s : E) ≠ 0 := InvariantIdeals.coe_ne_zero_of_not_mem hs'
  have e : y = ((⟨(s : E) * y, hsyR⟩ : R) : E) / (s : E) := by
    show y = (s : E) * y / (s : E)
    field_simp
  rw [e]
  exact (InvariantIdeals.mem_localizationAt_iff_div hP).2 ⟨_, s, hs', rfl⟩

theorem mem_nonUnits_locAt_iff_mem_idealSet {R : Subalgebra k E} {P : Ideal R} (hP : P.IsPrime) {y : E} (hy : y ∈ R) :
    y ∈ nonUnits (localizationAt R P) ↔ y ∈ idealSet P := by
  have hone : (1 : R) ∉ P := fun h1 => hP.ne_top ((Ideal.eq_top_iff_one P).2 h1)
  constructor
  · intro hN
    by_contra hyP
    have hyP' : (⟨y, hy⟩ : R) ∉ P := fun h1 => hyP (FieldCriterion.mem_idealSet_iff_exists_mem_ideal.2 ⟨hy, h1⟩)
    exact hN.2 ⟨hN.1, FieldCriterion.ne_zero_of_not_mem_idealSet hyP, InvariantIdeals.inv_mem_localizationAt_of_not_mem _ hyP'⟩
  · intro hyP
    have := FieldCriterion.div_mem_nonUnits_localizationAt' hP (a := ⟨y, hy⟩) (b := 1) (FieldCriterion.mem_idealSet_iff_exists_mem_ideal.1 hyP).2 hone
    simpa using this

def toLocAtRingHom {R : Subalgebra k E} (P : Ideal R) (T : Subalgebra k E) (hT : T ≤ localizationAt R P) :
    T →+* (localizationAt R P).toSubring where
  toFun t := ⟨t, hT t.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' _ _ := Subtype.ext (by simp)

def _root_.Foliation.AllRanks.Global.Stages.maximalIdealComapOfLocAt {R : Subalgebra k E} (P : Ideal R) (hP : P.IsPrime) (T : Subalgebra k E)
    (hT : T ≤ localizationAt R P) : Ideal T :=
  Ideal.comap (toLocAtRingHom P T hT) (@IsLocalRing.maximalIdeal _ _ (FieldCriterion.isLocalRing_localizationAt' hP))

theorem traceIdeal_isPrime {R : Subalgebra k E} (P : Ideal R) (hP : P.IsPrime) (T : Subalgebra k E)
    (hT : T ≤ localizationAt R P) : (maximalIdealComapOfLocAt P hP T hT).IsPrime := by
  haveI := FieldCriterion.isLocalRing_localizationAt' hP
  exact Ideal.comap_isPrime _ _

theorem mem_traceIdeal_iff {R : Subalgebra k E} (P : Ideal R) (hP : P.IsPrime) (T : Subalgebra k E)
    (hT : T ≤ localizationAt R P) (y : E) (hy : y ∈ T) :
    (⟨y, hy⟩ : T) ∈ maximalIdealComapOfLocAt P hP T hT ↔ y ∈ nonUnits (localizationAt R P) := by
  haveI := FieldCriterion.isLocalRing_localizationAt' hP
  have hj : toLocAtRingHom P T hT ⟨y, hy⟩ = ⟨y, hT hy⟩ := rfl
  unfold maximalIdealComapOfLocAt
  rw [Ideal.mem_comap, hj, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro hnu
    exact ⟨hT hy, fun hU => hnu ((FieldCriterion.isUnit_subring_mk_iff_inv_mem (hT hy)).2 ⟨hU.2.1, hU.2.2⟩)⟩
  · intro hN hU
    exact hN.2 ⟨hN.1, ((FieldCriterion.isUnit_subring_mk_iff_inv_mem (hT hy)).1 hU).1,
      ((FieldCriterion.isUnit_subring_mk_iff_inv_mem (hT hy)).1 hU).2⟩

theorem mem_idealSet_traceIdeal_iff {R : Subalgebra k E} (P : Ideal R) (hP : P.IsPrime) (T : Subalgebra k E)
    (hT : T ≤ localizationAt R P) (y : E) :
    y ∈ idealSet (maximalIdealComapOfLocAt P hP T hT) ↔ y ∈ T ∧ y ∈ nonUnits (localizationAt R P) := by
  constructor
  · rintro ⟨⟨z, hz⟩, hzI, rfl⟩
    exact ⟨hz, (mem_traceIdeal_iff P hP T hT z hz).1 hzI⟩
  · rintro ⟨hy, hN⟩
    exact ⟨⟨y, hy⟩, (mem_traceIdeal_iff P hP T hT y hy).2 hN, rfl⟩

theorem add_mem_nonUnits {R : Subalgebra k E} {P : Ideal R} (hP : P.IsPrime) {y z : E}
    (hy : y ∈ nonUnits (localizationAt R P)) (hz : z ∈ nonUnits (localizationAt R P)) :
    y + z ∈ nonUnits (localizationAt R P) := by
  let T : Subalgebra k E := localizationAt R P
  have h1 := (mem_traceIdeal_iff P hP T le_rfl y hy.1).2 hy
  have h2 := (mem_traceIdeal_iff P hP T le_rfl z hz.1).2 hz
  have := (maximalIdealComapOfLocAt P hP T le_rfl).add_mem h1 h2
  exact (mem_traceIdeal_iff P hP T le_rfl (y + z) (T.add_mem hy.1 hz.1)).1 this

theorem mul_mem_nonUnits {R : Subalgebra k E} {P : Ideal R} (hP : P.IsPrime) {y z : E}
    (hy : y ∈ localizationAt R P) (hz : z ∈ nonUnits (localizationAt R P)) :
    y * z ∈ nonUnits (localizationAt R P) := by
  let T : Subalgebra k E := localizationAt R P
  have h2 := (mem_traceIdeal_iff P hP T le_rfl z hz.1).2 hz
  have := (maximalIdealComapOfLocAt P hP T le_rfl).mul_mem_left (⟨y, hy⟩ : T) h2
  exact (mem_traceIdeal_iff P hP T le_rfl (y * z) (T.mul_mem hy hz.1)).1 this

theorem inv_mem_of_not_mem_nonUnits {R : Subalgebra k E} {P : Ideal R} {y : E}
    (hy : y ∈ localizationAt R P) (hyN : y ∉ nonUnits (localizationAt R P)) :
    y ≠ 0 ∧ y⁻¹ ∈ localizationAt R P := by
  by_contra h
  apply hyN
  refine ⟨hy, fun hU => h ⟨hU.2.1, hU.2.2⟩⟩

theorem not_mem_nonUnits_of_inv_mem {R : Subalgebra k E} {P : Ideal R} {y : E} (hy0 : y ≠ 0)
    (hyi : y⁻¹ ∈ localizationAt R P) : y ∉ nonUnits (localizationAt R P) :=
  fun hN => hN.2 ⟨hN.1, hy0, hyi⟩

theorem exists_const_sub_mem_nonUnits_locAt {R : Subalgebra k E} {P : Ideal R} (hP : P.IsPrime)
    (hres : ∀ y ∈ R, ∃ c : k, y - algebraMap k E c ∈ idealSet P) :
    ∀ z ∈ localizationAt R P, ∃ c : k, z - algebraMap k E c ∈ nonUnits (localizationAt R P) := by
  intro z hz
  have hone : (1 : R) ∉ P := fun h1 => hP.ne_top ((Ideal.eq_top_iff_one P).2 h1)
  obtain ⟨a, u, hu, hbau⟩ := (InvariantIdeals.mem_localizationAt_iff_div hP).1 hz
  have hu' : (u : E) ∉ idealSet P := fun h1 => hu (FieldCriterion.mem_idealSet_iff_exists_mem_ideal.1 h1).2
  obtain ⟨ca, hca⟩ := hres a a.2
  obtain ⟨cu, hcu⟩ := hres u u.2
  have hcu0 : cu ≠ 0 := by
    rintro rfl
    apply hu'; simpa using hcu
  refine ⟨ca / cu, ?_⟩
  have hu0 : (u : E) ≠ 0 := FieldCriterion.ne_zero_of_not_mem_idealSet hu'
  have hcuE : algebraMap k E cu ≠ 0 := by simpa using hcu0
  have hnum : (a : E) * algebraMap k E cu - algebraMap k E ca * u ∈ idealSet P := by
    have e : (a : E) * algebraMap k E cu - algebraMap k E ca * u =
        algebraMap k E cu * (a - algebraMap k E ca) - algebraMap k E ca * (u - algebraMap k E cu) := by ring
    rw [e]
    exact FieldCriterion.idealSet_sub_mem (FieldCriterion.mul_mem_idealSet_of_mem (R.algebraMap_mem cu) hca)
      (FieldCriterion.mul_mem_idealSet_of_mem (R.algebraMap_mem ca) hcu)
  have hden : (u : E) * algebraMap k E cu ∉ idealSet P := by
    intro h1
    obtain ⟨_, h2⟩ := FieldCriterion.mem_idealSet_iff_exists_mem_ideal.1 h1
    rcases hP.mem_or_mem (show (u : R) * algebraMap k R cu ∈ P from h2) with h3 | h3
    · exact hu h3
    · have : algebraMap k R cu * algebraMap k R cu⁻¹ ∈ P := P.mul_mem_right _ h3
      rw [← map_mul, mul_inv_cancel₀ hcu0, map_one] at this
      exact hone this
  have := FieldCriterion.div_mem_nonUnits_localizationAt' hP (a := ⟨_, FieldCriterion.coe_mem_of_mem_idealSet hnum⟩)
    (b := ⟨_, R.mul_mem u.2 (R.algebraMap_mem cu)⟩) (FieldCriterion.mem_idealSet_iff_exists_mem_ideal.1 hnum).2
    (fun h1 => hden (FieldCriterion.mem_idealSet_iff_exists_mem_ideal.2 ⟨_, h1⟩))
  have e2 : z - algebraMap k E (ca / cu) =
      ((a : E) * algebraMap k E cu - algebraMap k E ca * u) / ((u : E) * algebraMap k E cu) := by
    rw [hbau, map_div₀]; field_simp
  rw [e2]; exact this

end Foliation.AllRanks.Global.Stages.QuotientChart

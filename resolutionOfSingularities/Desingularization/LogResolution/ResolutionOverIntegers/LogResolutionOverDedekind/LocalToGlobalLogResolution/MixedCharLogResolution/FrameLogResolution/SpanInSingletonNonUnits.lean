import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.DivisorTailProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RegularityOfSncCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SncLocusOfRegularParameters
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.FinsetProdRadical
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {x z : K} : z ∈ spanIn R {x} ↔ ∃ r ∈ R, z = r * x := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩

theorem mul_mem_spanIn_singleton {R : Subalgebra k K} {x z w : K} (hw : w ∈ R) (hz : z ∈ spanIn R {x}) : w * z ∈ spanIn R {x} := by
  obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hz
  exact mem_spanIn_singleton_iff.2 ⟨w * r, R.mul_mem hw hr, by ring⟩

theorem mem_spanIn_singleton_self {R : Subalgebra k K} (x : K) : x ∈ spanIn R {x} :=
  mem_spanIn_singleton_iff.2 ⟨1, R.one_mem, by ring⟩

theorem spanIn_singleton_subset {R : Subalgebra k K} {x : K} (hx : x ∈ R) : spanIn R {x} ⊆ R := by
  intro z hz
  obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hz
  exact R.mul_mem hr hx

theorem isUnitIn_of_isUnitIn_mul {O : Subalgebra k K} {a b : K} (ha : a ∈ O) (hb : b ∈ O) (h : IsUnitIn O (a * b)) : IsUnitIn O b := by
  obtain ⟨-, h0, hi⟩ := h
  have ha0 : a ≠ 0 := fun e => h0 (by rw [e, zero_mul])
  have hb0 : b ≠ 0 := fun e => h0 (by rw [e, mul_zero])
  refine ⟨hb, hb0, ?_⟩
  have e : b⁻¹ = a * (a * b)⁻¹ := by field_simp
  rw [e]
  exact O.mul_mem ha hi

theorem mul_mem_nonUnitsIn {O : Subalgebra k K} {a b : K} (ha : a ∈ O) (hb : b ∈ nonUnitsIn O) : a * b ∈ nonUnitsIn O :=
  ⟨O.mul_mem ha hb.1, fun h => hb.2 (isUnitIn_of_isUnitIn_mul ha hb.1 h)⟩

theorem mem_nonUnitsIn_of_pow_mem {O : Subalgebra k K} {a : K} (ha : a ∈ O) {n : ℕ} (h : a ^ n ∈ nonUnitsIn O) : a ∈ nonUnitsIn O := by
  refine ⟨ha, fun hu => h.2 ?_⟩
  obtain ⟨-, h0, hi⟩ := hu
  refine ⟨O.pow_mem ha n, pow_ne_zero n h0, ?_⟩
  rw [← inv_pow]
  exact O.pow_mem hi n

theorem mem_nonUnitsIn_or_of_mul_mem {O : Subalgebra k K} {a b : K} (ha : a ∈ O) (hb : b ∈ O) (h : a * b ∈ nonUnitsIn O) :
    a ∈ nonUnitsIn O ∨ b ∈ nonUnitsIn O := by
  by_contra hc
  push Not at hc
  have hua : IsUnitIn O a := by
    by_contra hn
    exact hc.1 ⟨ha, hn⟩
  have hub : IsUnitIn O b := by
    by_contra hn
    exact hc.2 ⟨hb, hn⟩
  refine h.2 ⟨O.mul_mem ha hb, mul_ne_zero hua.2.1 hub.2.1, ?_⟩
  rw [mul_inv]
  exact O.mul_mem hua.2.2 hub.2.2

theorem exists_mem_nonUnitsIn_of_prod_mem {O : Subalgebra k K} {ι : Type*} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ∈ O)
    (h : ∏ i ∈ s, f i ∈ nonUnitsIn O) : ∃ i ∈ s, f i ∈ nonUnitsIn O := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at h
    exact absurd h (fun h1 => h1.2 ⟨O.one_mem, one_ne_zero, by simp⟩)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    have hs : ∀ i ∈ s, f i ∈ O := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rcases mem_nonUnitsIn_or_of_mul_mem (hf a (Finset.mem_insert_self a s)) (Subalgebra.prod_mem _ hs) h with h1 | h1
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, h2⟩ := ih hs h1
      exact ⟨i, Finset.mem_insert_of_mem hi, h2⟩

theorem spanIn_subset_nonUnitsIn [IsNoetherianRing k] [FaithfulSMul k K] {R O : Subalgebra k K} (hRO : R ≤ O) (hO : IsLocalSubalgebra O)
    {T : Set K} (hT : T ⊆ nonUnitsIn O) : spanIn R T ⊆ nonUnitsIn O := by
  have hB := chartAxioms_of_isNoetherianRing k
  intro z hz
  unfold spanIn at hz
  rw [SetLike.mem_coe] at hz
  induction hz using Submodule.span_induction with
  | mem y hy => exact hT hy
  | zero => exact ⟨O.zero_mem, fun h => h.2.1 rfl⟩
  | add a b _ _ ha hb =>
    rw [← hB.nonU_add hO]
    unfold spanIn
    exact Submodule.add_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb)
  | smul a y _ hy => exact mul_mem_nonUnitsIn (hRO a.2) hy

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop

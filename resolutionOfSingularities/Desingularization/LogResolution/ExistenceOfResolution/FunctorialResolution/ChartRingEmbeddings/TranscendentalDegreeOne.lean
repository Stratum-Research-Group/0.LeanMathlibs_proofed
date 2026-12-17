import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.DegreeZeroSubfield
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.UnitWeights
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.TranscendentalDegreeOne
open DirectSum

universe u

section

section
variable {A : Type u} [CommRing A] [IsDomain A] (𝒜 : ℤ → AddSubgroup A) [SetLike.GradedMonoid 𝒜]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.exists_homogeneous_common_denominator {ι : Type*} [DecidableEq ι] (s : Finset ι) (q : ι → FractionRing A)
    (hq : ∀ i ∈ s, q i ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.degreeZeroSubfield 𝒜) :
    ∃ (m : ℤ) (B : A) (c : ι → A), B ∈ 𝒜 m ∧ B ≠ 0 ∧
      ∀ i ∈ s, c i ∈ 𝒜 m ∧ algebraMap A (FractionRing A) B * q i = algebraMap A (FractionRing A) (c i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 1, fun _ => 0, SetLike.GradedOne.one_mem, one_ne_zero, by simp⟩
  | insert j s hj ih =>
    obtain ⟨m, B, c, hB, hB0, hc⟩ := ih (fun i hi => hq i (Finset.mem_insert_of_mem hi))
    obtain ⟨l, a, b, ha, hb, hqj⟩ := hq j (Finset.mem_insert_self j s)
    by_cases hb0 : b = 0
    · refine ⟨m, B, Function.update c j 0, hB, hB0, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [Function.update_self]
        exact ⟨zero_mem _, by rw [hqj, hb0]; simp⟩
      · have hij : i ≠ j := fun h => hj (h ▸ hi)
        rw [Function.update_of_ne hij]
        exact hc i hi
    · refine ⟨m + l, B * b, Function.update (fun i => c i * b) j (B * a), SetLike.mul_mem_graded hB hb,
        mul_ne_zero hB0 hb0, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [Function.update_self]
        refine ⟨SetLike.mul_mem_graded hB ha, ?_⟩
        rw [hqj, map_mul, map_mul]
        field_simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.algebraMap_fractionRing_ne_zero hb0]
      · have hij : i ≠ j := fun h => hj (h ▸ hi)
        rw [Function.update_of_ne hij]
        obtain ⟨hci, hq'⟩ := hc i hi
        refine ⟨SetLike.mul_mem_graded hci hb, ?_⟩
        rw [map_mul, map_mul, ← hq']
        ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.homogeneous_terms_eq_zero_of_sum_eq_zero [GradedRing 𝒜] (n : ℕ) (c : ℕ → A) (m : ℤ) (hc : ∀ i < n, c i ∈ 𝒜 (m + i))
    (h : ∑ i ∈ Finset.range n, c i = 0) (i : ℕ) (hi : i < n) : c i = 0 := by
  classical
  have key : ∀ j ∈ Finset.range n, (decompose 𝒜 (c j) (m + i) : A) = if j = i then c j else 0 := by
    intro j hj
    split_ifs with hji
    · subst hji; exact decompose_of_mem_same 𝒜 (hc j (Finset.mem_range.1 hj))
    · refine decompose_of_mem_ne 𝒜 (hc j (Finset.mem_range.1 hj)) ?_
      intro h; apply hji; exact_mod_cast add_left_cancel h
  have h2 : (decompose 𝒜 (∑ j ∈ Finset.range n, c j) (m + i) : A) = c i := by
    rw [decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_congr rfl key]
    simp [Finset.mem_range.2 hi]
  rw [h, decompose_zero] at h2
  simpa using h2.symm

end

section
variable {A : Type u} [CommRing A] [IsDomain A] (𝒜 : ℤ → AddSubgroup A) [SetLike.GradedMonoid 𝒜]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.transcendental_degree_one (hI : DirectSum.IsInternal 𝒜) {T' : A} (hT : T' ∈ 𝒜 1) (hT0 : T' ≠ 0) :
    Transcendental (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.degreeZeroSubfield 𝒜) (algebraMap A (FractionRing A) T') := by
  classical
  let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.gradedRingOfInternal 𝒜 hI inferInstance
  rintro ⟨q, hq0, hqT⟩
  rw [Polynomial.aeval_eq_sum_range] at hqT
  obtain ⟨m, B, c, hB, hB0, hc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.exists_homogeneous_common_denominator 𝒜 (Finset.range (q.natDegree + 1))
    (fun i => ((q.coeff i : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.degreeZeroSubfield 𝒜) : FractionRing A)) (fun i _ => (q.coeff i).2)
  have hsm : ∀ (z : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.degreeZeroSubfield 𝒜) (y : FractionRing A), z • y = (z : FractionRing A) * y := fun _ _ => rfl
  have hsum : ∑ i ∈ Finset.range (q.natDegree + 1), c i * T' ^ i = 0 := by
    apply IsFractionRing.injective A (FractionRing A)
    rw [map_zero, map_sum]
    have h0 : algebraMap A (FractionRing A) B * ∑ i ∈ Finset.range (q.natDegree + 1),
        q.coeff i • (algebraMap A (FractionRing A) T') ^ i = 0 := by rw [hqT, mul_zero]
    rw [Finset.mul_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [map_mul, map_pow, ← (hc i hi).2, hsm]
    ring
  have hci : ∀ i ∈ Finset.range (q.natDegree + 1), c i = 0 := by
    intro i hi
    have h0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.homogeneous_terms_eq_zero_of_sum_eq_zero 𝒜 (q.natDegree + 1) (fun i => c i * T' ^ i) m
      (fun j hj => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.mem_of_degree_eq 𝒜 (SetLike.mul_mem_graded (hc j (Finset.mem_range.2 hj)).1
        (SetLike.pow_mem_graded j hT)) (by simp)) hsum i (Finset.mem_range.1 hi)
    exact (mul_eq_zero.1 h0).resolve_right (pow_ne_zero _ hT0)
  have hd := Finset.self_mem_range_succ q.natDegree
  have h := (hc _ hd).2
  rw [hci _ hd, map_zero] at h
  have h1 := (mul_eq_zero.1 h).resolve_left (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.algebraMap_fractionRing_ne_zero hB0)
  exact hq0 (Polynomial.leadingCoeff_eq_zero.1 (Subtype.ext h1))

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.TranscendentalDegreeOne

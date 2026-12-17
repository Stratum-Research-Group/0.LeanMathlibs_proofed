import Mathlib
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.MarkingSubdivision
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.RefinedPointSet

open Classical

namespace Desingularization.SemistableReduction.RationalConeComplexes.ConeRefinement

variable {n : ℕ} {r : Fin n → ℕ}

theorem sum_smul_mem_finiteCone {k : ℕ} {ι : Type*} (T : Finset ι) (c : ι → ℚ) (f : ι → RatVec k) (S : Finset (RatVec k))
    (hc : ∀ t, 0 ≤ c t) (hf : ∀ t ∈ T, f t ∈ finiteCone S) : ∑ t ∈ T, c t • f t ∈ finiteCone S := by
  have h' : ∀ t, ∃ a : RatVec k → ℚ, t ∈ T → (∀ v, 0 ≤ a v) ∧ f t = ∑ v ∈ S, a v • v := fun t => by
    by_cases ht : t ∈ T
    · obtain ⟨a, ha, he⟩ := hf t ht
      exact ⟨a, fun _ => ⟨ha, he⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose a ha using h'
  refine ⟨fun v => ∑ t ∈ T, c t * a t v,
    fun v => Finset.sum_nonneg fun t ht => mul_nonneg (hc t) ((ha t ht).1 v), ?_⟩
  calc ∑ t ∈ T, c t • f t = ∑ t ∈ T, c t • ∑ v ∈ S, a t v • v :=
        Finset.sum_congr rfl fun t ht => by rw [← (ha t ht).2]
    _ = ∑ v ∈ S, (∑ t ∈ T, c t * a t v) • v := by
      simp_rw [Finset.smul_sum, Finset.sum_smul, mul_smul]
      exact Finset.sum_comm

theorem finiteCone_subset_of_forall_mem {k : ℕ} {S T : Finset (RatVec k)} (h : ∀ p ∈ S, p ∈ finiteCone T) : finiteCone S ⊆ finiteCone T := by
  rintro x ⟨b, hb, rfl⟩
  exact sum_smul_mem_finiteCone S b (fun p => p) T hb h

theorem smul_mem_finiteCone {k : ℕ} {S : Finset (RatVec k)} {p : RatVec k} (hp : p ∈ S) {t : ℚ} (ht : 0 ≤ t) :
    t • p ∈ finiteCone S := by
  refine ⟨fun q => if q = p then t else 0, fun q => ?_, ?_⟩
  · simp only []
    split_ifs
    · exact ht
    · exact le_rfl
  · simp [ite_smul, hp]

theorem ratSpan_mem_of_finiteCone_mem {k : ℕ} (S : Finset (RatVec k)) (p : RatVec k) (hp : p ∈ finiteCone S) : p ∈ ratSpan S := by
  obtain ⟨a, -, rfl⟩ := hp
  exact Submodule.sum_mem _ fun v hv => Submodule.smul_mem _ _ (Submodule.subset_span hv)

theorem coords_zero (hExistsUniqueCoordinates : ExistsUniqueCoordinates) {D : SubdivisionStepData n r} (hst : D.s.IsAdapted D.X) (hsimp : D.s.IsSimplicial) (i : Fin n) :
    D.coords i 0 = 0 := by
  have h0 : (0 : RatVec (r i)) ∈ finiteCone (D.s.A i) := ⟨0, fun _ => le_rfl, by simp⟩
  have hc := isCoordinates_coords hExistsUniqueCoordinates hst hsimp h0
  have hl := congrArg (D.X.l i) hc.2.2.2
  rw [map_zero, map_sum] at hl
  have hterm : ∀ v ∈ D.s.A i, D.X.l i (D.coords i 0 v • v) = D.coords i 0 v * D.s.c := fun v hv => by
    rw [map_smul, smul_eq_mul, (hst.mem i v hv).2.2]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul] at hl
  have hsum : ∑ v ∈ D.s.A i, D.coords i 0 v = 0 := by
    rcases mul_eq_zero.mp hl.symm with h | h
    · exact h
    · exact absurd h (level_pos hst).ne'
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => coords_nonneg D i 0 v)).mp hsum
  funext v
  by_cases hv : v ∈ D.s.A i
  · exact hall v hv
  · exact coords_eq_zero_of_not_mem D i 0 v hv

theorem markedPoint_singleton_eq_zero {D : SubdivisionStepData n r} (hst : D.s.IsAdapted D.X) (hmark : IsCompatibleBoxSelection D.X D.s D.M) (i : Fin n)
    (v : RatVec (r i)) (hv : v ∈ D.s.A i) : D.markedPoint i {v} = 0 := by
  by_contra h0
  obtain ⟨hM, hb⟩ := markedPoint_mem_marking_and_halfOpenBox D i {v} h0
  obtain ⟨k, hk1, hk⟩ := exists_heightForm_eq_level_mul_of_mem_marking hst hmark hM
  obtain ⟨a, ha, he⟩ := hb
  rw [Finset.sum_singleton] at he
  have hl : D.X.l i (D.markedPoint i {v}) = a v * D.s.c := by
    rw [he, map_smul, smul_eq_mul, (hst.mem i v hv).2.2]
  rw [hl] at hk
  have hc := level_pos hst
  have h1 : a v * D.s.c < 1 * D.s.c := mul_lt_mul_of_pos_right (ha v).2 hc
  have hk1' : (1 : ℚ) ≤ k := by exact_mod_cast hk1
  have h2 : (D.s.c : ℚ) * 1 ≤ D.s.c * k := mul_le_mul_of_nonneg_left hk1' hc.le
  linarith

theorem multiplier_smul_mem_refinedPoints (hExistsUniqueCoordinates : ExistsUniqueCoordinates) {D : SubdivisionStepData n r} (hD : D.IsAdmissible) {i : Fin n} {ρ : Finset (RatVec (r i))}
    (hρ : IsTight (D.s.A i) (D.s.w i) ρ) {v : RatVec (r i)} (hv : v ∈ ρ) : (D.e : ℚ) • v ∈ D.A' i := by
  have hvA : v ∈ D.s.A i := hρ.1 hv
  have hst := hD.st
  have hsimp := hD.simp
  let θ : RatVec (r i) → ℚ := fun a => if a = v then (D.e : ℚ) else 0
  have he0 : (0 : ℚ) < D.e := by exact_mod_cast hD.epos
  have hsumθ : ∑ a ∈ D.s.A i, θ a • a = (D.e : ℚ) • v := by
    simp [θ, ite_smul, hvA]
  have hfilt : (D.s.A i).filter (fun a => 0 < θ a) = {v} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_singleton, θ]
    constructor
    · rintro ⟨-, h⟩
      by_contra hne
      rw [if_neg hne] at h
      exact lt_irrefl _ h
    · rintro rfl
      exact ⟨hvA, by rw [if_pos rfl]; exact he0⟩
  have hco : IsCoordinates (D.s.A i) (D.s.w i) ((D.e : ℚ) • v) θ := by
    refine ⟨fun a => ?_, fun a ha => ?_, ?_, hsumθ.symm⟩
    · simp only [θ]
      split_ifs
      · exact he0.le
      · exact le_rfl
    · simp only [θ]
      rw [if_neg (fun h : a = v => ha (h ▸ hvA))]
    · rw [hfilt]
      obtain ⟨hSB, m, hm, hmS⟩ := hρ
      exact ⟨Finset.singleton_subset_iff.2 hvA, m, hm, fun a ha => hmS a
        (by rw [Finset.mem_singleton.1 ha]; exact hv)⟩
  have hcone : (D.e : ℚ) • v ∈ finiteCone (D.s.A i) := ⟨θ, hco.1, hsumθ.symm⟩
  have hpc : D.coords i ((D.e : ℚ) • v) = θ :=
    (hExistsUniqueCoordinates _ _ _ _ (isPointed_points hst i) (hsimp i) hcone).unique (isCoordinates_coords hExistsUniqueCoordinates hst hsimp hcone) hco
  have hsupp : D.support i ((D.e : ℚ) • v) = {v} := by
    unfold SubdivisionStepData.support
    rw [hpc]
    exact hfilt
  have hmu : D.markedPoint i (D.support i ((D.e : ℚ) • v)) = 0 := by
    rw [hsupp]
    exact markedPoint_singleton_eq_zero hst hD.mark i v hvA
  have hs0 : ¬ (D.support i (D.markedPoint i (D.support i ((D.e : ℚ) • v)))).Nonempty := by
    rw [hmu]
    unfold SubdivisionStepData.support
    rw [coords_zero hExistsUniqueCoordinates hst hsimp i]
    simp
  have hx : D.markedCoeff i ((D.e : ℚ) • v) = 0 := by
    unfold SubdivisionStepData.markedCoeff SubdivisionStepData.markedCoeffOn
    exact dif_neg hs0
  have hy : ∀ a, D.residualCoeff i ((D.e : ℚ) • v) a = θ a := by
    intro a
    unfold SubdivisionStepData.residualCoeff
    rw [hx, zero_mul, sub_zero, hpc]
  refine (hD.pts i _).2 ⟨by rw [← hst.gen i]; exact hcone, ?_, ⟨0, by rw [hx]; simp⟩, fun a => ?_⟩
  · rw [map_smul, smul_eq_mul, (hst.mem i v hvA).2.2]
  · rw [hy a]
    simp only [θ]
    split_ifs
    · exact ⟨D.e, by simp⟩
    · exact ⟨0, by simp⟩

end Desingularization.SemistableReduction.RationalConeComplexes.ConeRefinement

namespace Desingularization.SemistableReduction.RationalConeComplexes.ConeRefinement

variable {n : ℕ} {r : Fin n → ℕ}

theorem faceMap_mem_cellCone {D : SubdivisionStepData n r} (hD : D.IsAdmissible) {j i : Fin n} (hji : D.X.le j i) {q : RatVec (r j)}
    (hq : q ∈ D.X.cellCone j) : D.X.g j i q ∈ D.X.cellCone i := by
  rw [← hD.st.gen j] at hq
  rw [← hD.st.gen i]
  obtain ⟨a, ha, rfl⟩ := hq
  rw [map_sum]
  simp only [map_smul]
  refine sum_smul_mem_finiteCone _ a (fun v => D.X.g j i v) _ ha fun v hv => ?_
  have h := ((hD.st.compA j i hji (D.X.g j i v)).1 (Finset.mem_image_of_mem _ hv)).1
  simpa using smul_mem_finiteCone h (zero_le_one' ℚ)

end Desingularization.SemistableReduction.RationalConeComplexes.ConeRefinement

namespace Desingularization.SemistableReduction.RationalConeComplexes

theorem refinedStateOfCompatibleWeights_of_decompositionCompatible (h22 : ExistsFullContactSetMemCone) (hExistsUniqueCoordinates : ExistsUniqueCoordinates) (hMarkedPointDecompCompatible : MarkedPointDecompositionCompatible) : RefinedStateOfCompatibleWeights := by
  intro n r D hD w'' hw
  have hst := hD.st
  have hsimp := hD.simp
  have hA' : ∀ i, ∀ p ∈ D.A' i, p ∈ ConeRefinement.refinedPointSet D i := fun i p hp => (hD.pts i p).1 hp
  refine ⟨Nat.mul_pos hD.epos hD.st.cpos, fun i a ha => ?_, fun i => ?_, fun j i hji p => ?_, hw⟩
  · refine ⟨ConeRefinement.isIntegral_of_mem_refinedPointSet hExistsUniqueCoordinates hst hsimp hD.mark (hA' i a ha), (hA' i a ha).1, ?_⟩
    show D.X.l i a = ((D.e * D.s.c : ℕ) : ℚ)
    rw [(hA' i a ha).2.1]
    push_cast
    ring
  · show finiteCone (D.A' i) = D.X.cellCone i
    apply Set.Subset.antisymm
    · rw [← hst.gen i]
      exact ConeRefinement.finiteCone_subset_of_forall_mem fun p hp => by rw [hst.gen i]; exact (hA' i p hp).1
    · intro p hp
      have hp' : p ∈ finiteCone (D.s.A i) := by rw [hst.gen i]; exact hp
      obtain ⟨C, ⟨⟨m, hmc⟩, -⟩, hpC⟩ := h22 _ _ _ _ (ConeRefinement.isPointed_points hst i) hp'
      have hCt : IsTight (D.s.A i) (D.s.w i) C :=
        ⟨fun a ha => ((hmc.2 a).1 ha).1, m, hmc.1, fun a ha => ((hmc.2 a).1 ha).2⟩
      refine ConeRefinement.finiteCone_subset_of_forall_mem (fun v hv => ?_) hpC
      have he0 : (0 : ℚ) < D.e := by exact_mod_cast hD.epos
      have h1 := ConeRefinement.smul_mem_finiteCone (ConeRefinement.multiplier_smul_mem_refinedPoints hExistsUniqueCoordinates hD hCt hv) (inv_nonneg.2 he0.le)
      rwa [smul_smul, inv_mul_cancel₀ he0.ne', one_smul] at h1
  · show p ∈ (D.A' j).image (D.X.g j i) ↔ p ∈ D.A' i ∧ p ∈ D.X.faceCone j i
    constructor
    · intro hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨hqσ, hql, hqx, hqy⟩ := hA' j q hq
      obtain ⟨hx, hya, hyb, -, -⟩ := hMarkedPointDecompCompatible n r D hD j i hji q hqσ
      refine ⟨(hD.pts i _).2 ⟨ConeRefinement.faceMap_mem_cellCone hD hji hqσ, ?_, ?_, ?_⟩, ⟨q, hqσ, rfl⟩⟩
      · rw [hD.good.hl j i hji q (ConeRefinement.ratSpan_mem_of_finiteCone_mem _ _ hqσ), hql]
      · rw [hx]
        exact hqx
      · intro b
        by_cases hb : b ∈ (D.s.A j).image (D.X.g j i)
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
          rw [hya a ha]
          exact hqy a
        · rw [hyb b hb]
          exact ⟨0, by simp⟩
    · rintro ⟨hp, q, hqσ, rfl⟩
      obtain ⟨-, hpl, hpx, hpy⟩ := hA' i _ hp
      obtain ⟨hx, hya, -, -, -⟩ := hMarkedPointDecompCompatible n r D hD j i hji q hqσ
      refine Finset.mem_image.2 ⟨q, (hD.pts j q).2 ⟨hqσ, ?_, ?_, ?_⟩, rfl⟩
      · rw [← hD.good.hl j i hji q (ConeRefinement.ratSpan_mem_of_finiteCone_mem _ _ hqσ)]
        exact hpl
      · rw [← hx]
        exact hpx
      · intro a
        by_cases ha : a ∈ D.s.A j
        · rw [← hya a ha]
          exact hpy _
        · have h0 : D.residualCoeff j q a = 0 := by
            unfold SubdivisionStepData.residualCoeff
            rw [ConeRefinement.coords_eq_zero_of_not_mem D j _ a ha, ConeRefinement.coords_eq_zero_of_not_mem D j _ a ha]
            ring
          rw [h0]
          exact ⟨0, by simp⟩

end Desingularization.SemistableReduction.RationalConeComplexes

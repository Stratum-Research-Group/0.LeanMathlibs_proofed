import Desingularization.SemistableReduction.PolydiscInvariance.RenameOnBoundedSeries
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.CoefficientSubalgebra
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

section
variable {η : Desingularization.LogRegularModels.SeminormPoint k K}

theorem gaussNorm_le {F : MvPowerSeries σ K} {t : ℝ} (h : ∀ d, η.v (coeff d F) ≤ t) : gaussNorm η F ≤ t :=
  ciSup_le h

theorem le_gaussNorm {F : MvPowerSeries σ K} {t : ℝ} (h : ∀ d, η.v (coeff d F) ≤ t) (d : σ →₀ ℕ) :
    η.v (coeff d F) ≤ gaussNorm η F :=
  le_ciSup (f := fun d => η.v (coeff d F)) ⟨t, by rintro _ ⟨d, rfl⟩; exact h d⟩ d

theorem eq_zero_of_gaussNorm_eq_zero (hR : η.R = ⊤) {F : MvPowerSeries σ K} {t : ℝ} (h : ∀ d, η.v (coeff d F) ≤ t)
    (h0 : gaussNorm η F = 0) : F = 0 := by
  ext d
  rw [show coeff d (0 : MvPowerSeries σ K) = 0 from map_zero _]
  exact eq_zero_of_toFun_eq_zero hR (le_antisymm ((le_gaussNorm h d).trans h0.le) (η.nonneg _))

theorem gaussNorm_le_one {R : Subalgebra k K} (hc : η.HasCenter R) {F : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F) :
    gaussNorm η F ≤ 1 :=
  gaussNorm_le fun d => (hc.2 _ (hF d)).1

theorem gaussNorm_eq_one_of_hasUnitCoeff {R : Subalgebra k K} (hc : η.HasCenter R) {F : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hU : HasUnitCoeff R F) : gaussNorm η F = 1 := by
  refine le_antisymm (gaussNorm_le_one hc hF) ?_
  obtain ⟨d, hd⟩ := hU
  have h1 : η.v (coeff d F) = 1 := by
    rcases (hc.2 _ (hF d)).1.lt_or_eq with h | h
    · exact absurd hd ((hc.2 _ (hF d)).2.1 h)
    · exact h
  rw [← h1]
  exact le_gaussNorm (fun d => (hc.2 _ (hF d)).1) d

theorem hasUnitCoeff_of_gaussNorm_eq_one {R : Subalgebra k K} (hM : MaximalIdealNormBounded η R) {F : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (h : gaussNorm η F = 1) : HasUnitCoeff R F := by
  by_contra hn
  obtain ⟨c, hc1, hcb⟩ := hM
  have : gaussNorm η F ≤ c := gaussNorm_le fun d => hcb _ ⟨hF d, fun hu => hn ⟨d, hu⟩⟩
  linarith

theorem maximalIdealNormBounded_ring (hR : η.R = ⊤) (C : LogCoordinateSystem η) : MaximalIdealNormBounded η C.R := by
  classical
  set s : Finset ℝ := insert 0 (Finset.univ.image (fun i => η.v (C.x i)) ∪ Finset.univ.image (fun j => η.v (C.y j)))
  have hs : s.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  have hgen : ∀ z ∈ Set.range C.x ∪ Set.range C.y, z ∈ Desingularization.LogRegularModels.nonUnits C.R := fun z hz => by
    rw [C.maxl]; exact Submodule.subset_span hz
  have hlt : ∀ z ∈ Desingularization.LogRegularModels.nonUnits C.R, η.v z < 1 := fun z hz => (C.cen.2 z hz.1).2.2 hz.2
  refine ⟨s.max' hs, ?_, ?_⟩
  · rw [Finset.max'_lt_iff]
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact zero_lt_one
    rcases Finset.mem_union.1 hy with hy | hy
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy; exact hlt _ (hgen _ (Or.inl ⟨i, rfl⟩))
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy; exact hlt _ (hgen _ (Or.inr ⟨j, rfl⟩))
  · have h0 : 0 ≤ s.max' hs := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
    intro f hf
    rw [C.maxl] at hf
    change f ∈ Submodule.span C.R (Set.range C.x ∪ Set.range C.y) at hf
    induction hf using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact Finset.le_max' s _ (by simp [s])
      · exact Finset.le_max' s _ (by simp [s])
    | zero => rw [toFun_zero hR]; exact h0
    | add x y _ _ hx hy => exact (η.add x (mem_ring_of_ring_eq_top hR x) y (mem_ring_of_ring_eq_top hR y)).trans (max_le hx hy)
    | smul r x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul, η.mul _ (mem_ring_of_ring_eq_top hR _) _ (mem_ring_of_ring_eq_top hR _)]
      calc η.v r * η.v x ≤ 1 * s.max' hs :=
            mul_le_mul (C.cen.2 _ r.2).1 hx (η.nonneg _) zero_le_one
        _ = s.max' hs := one_mul _

end

section
variable {R : Subalgebra k K}

theorem exists_mul_eq_one_of_constantCoeff_eq_one {F : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F) (h1 : constantCoeff F = 1) :
    ∃ F', HasCoeffsIn (R : Set K) F' ∧ F * F' = 1 := by
  let F₀ : MvPowerSeries σ R := fun d => ⟨coeff d F, hF d⟩
  have hmap : MvPowerSeries.map R.val.toRingHom F₀ = F := by
    ext d; rw [coeff_map]; rfl
  have hc : constantCoeff F₀ = ((1 : Rˣ) : R) := by
    apply Subtype.ext
    rw [Units.val_one, OneMemClass.coe_one, ← h1, ← coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply]
    rfl
  refine ⟨MvPowerSeries.map R.val.toRingHom (invOfUnit F₀ 1), fun d => ?_, ?_⟩
  · rw [coeff_map]; exact (coeff d (invOfUnit F₀ 1)).2
  · rw [← hmap, ← map_mul, mul_invOfUnit F₀ 1 hc, map_one]

end
end Desingularization.SemistableReduction.CubeTranslations.CoefficientSubalgebra

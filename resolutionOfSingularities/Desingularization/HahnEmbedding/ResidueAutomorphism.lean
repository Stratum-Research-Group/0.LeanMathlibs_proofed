import Desingularization.HahnEmbedding.GaussFamily
import Desingularization.HahnEmbedding.FixingPairSubgroup
import Desingularization.HahnEmbedding.HahnSeriesSphericallyComplete

open Set

namespace Desingularization.AbsorbingWords.GaussPointIsometries
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.AbsorbingWords.FixingPairSubgroups Desingularization.AbsorbingWords.HahnSeriesApproximation

variable {k K κ : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]

theorem coeff_zero_eq_of_norm_sub_lt_one {x y : RealHahnSeries κ} (h : ‖x - y‖ < 1) : x.coeff 0 = y.coeff 0 := by
  have := RealHahnSeries.norm_lt_one_iff.1 h 0 le_rfl
  rwa [RealHahnSeries.coeff_sub, sub_eq_zero] at this

theorem norm_sub_lt_one_of_coeff_zero_eq {x y : RealHahnSeries κ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : x.coeff 0 = y.coeff 0) :
    ‖x - y‖ < 1 := RealHahnSeries.norm_lt_one_iff.2 fun δ hδ => by
  rw [RealHahnSeries.coeff_sub]
  rcases hδ.lt_or_eq with hδ | rfl
  · rw [RealHahnSeries.norm_le_one_iff.1 hx δ hδ, RealHahnSeries.norm_le_one_iff.1 hy δ hδ, sub_zero]
  · rw [h, sub_self]

theorem coeff_zero_eq_zero_iff_norm_lt_one {x : RealHahnSeries κ} (hx : ‖x‖ ≤ 1) : x.coeff 0 = 0 ↔ ‖x‖ < 1 :=
  ⟨fun h => by simpa using norm_sub_lt_one_of_coeff_zero_eq (y := 0) hx (by simp) h,
    fun h => RealHahnSeries.norm_lt_one_iff.1 h 0 le_rfl⟩

theorem norm_sub_C_coeff_zero_lt_one {x : RealHahnSeries κ} (hx : ‖x‖ ≤ 1) : ‖x - RealHahnSeries.C (x.coeff 0)‖ < 1 :=
  norm_sub_lt_one_of_coeff_zero_eq hx (RealHahnSeries.norm_C_le_one _) (RealHahnSeries.coeff_C_zero _).symm

theorem coeff_zero_mul {x y : RealHahnSeries κ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  rw [← RealHahnSeries.coeff_C_zero (x.coeff 0 * y.coeff 0), map_mul]
  refine coeff_zero_eq_of_norm_sub_lt_one (norm_sub_lt_of_lt_of_lt (b := x * RealHahnSeries.C (y.coeff 0)) ?_ ?_)
  · rw [← mul_sub, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right hx (norm_nonneg _) (norm_sub_C_coeff_zero_lt_one hy)
  · rw [← sub_mul, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (norm_sub_C_coeff_zero_lt_one hx) (RealHahnSeries.norm_C_le_one _)

theorem coeff_zero_one : (1 : RealHahnSeries κ).coeff 0 = 1 := by
  rw [← map_one RealHahnSeries.C, RealHahnSeries.coeff_C_zero]

variable (κ) in
def valuationRing : Subring (RealHahnSeries κ) where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' := fun {a b} ha hb => by
    change ‖a * b‖ ≤ 1
    rw [norm_mul]
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := norm_one.le
  add_mem' := fun {a b} ha hb => (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' := fun {a} ha => by simpa using ha

noncomputable def residue : valuationRing κ →+* κ where
  toFun x := x.1.coeff 0
  map_one' := coeff_zero_one
  map_mul' x y := coeff_zero_mul x.2 y.2
  map_zero' := rfl
  map_add' _ _ := RealHahnSeries.coeff_add _ _ _

theorem coeff_zero_isometricAut_C_coeff_zero (g : isometricAut k (RealHahnSeries κ)) {z : RealHahnSeries κ} (hz : ‖z‖ ≤ 1) :
    ((g : RealHahnSeries κ ≃ₐ[k] RealHahnSeries κ) (RealHahnSeries.C (z.coeff 0))).coeff 0 = ((g : RealHahnSeries κ ≃ₐ[k] RealHahnSeries κ) z).coeff 0 :=
  (coeff_zero_eq_of_norm_sub_lt_one (by rw [isometricAut.norm_apply_sub_apply]; exact norm_sub_C_coeff_zero_lt_one hz)).symm

noncomputable def residueAlgHom (g : isometricAut k (RealHahnSeries κ)) : κ →ₐ[k] κ where
  toFun c := ((g : RealHahnSeries κ ≃ₐ[k] RealHahnSeries κ) (RealHahnSeries.C c)).coeff 0
  map_one' := by rw [map_one, map_one, coeff_zero_one]
  map_mul' a b := by
    rw [map_mul, map_mul, coeff_zero_mul] <;> rw [isometricAut.norm_apply] <;> exact RealHahnSeries.norm_C_le_one _
  map_zero' := by simp
  map_add' a b := by rw [map_add, map_add, RealHahnSeries.coeff_add]
  commutes' a := by rw [← RealHahnSeries.algebraMap_eq_C, AlgEquiv.commutes, RealHahnSeries.algebraMap_eq_C, RealHahnSeries.coeff_C_zero]

theorem residueAlgHom_mul (g h : isometricAut k (RealHahnSeries κ)) (c : κ) : residueAlgHom (g * h) c = residueAlgHom g (residueAlgHom h c) :=
  (coeff_zero_isometricAut_C_coeff_zero g ((isometricAut.norm_apply h _).trans_le (RealHahnSeries.norm_C_le_one c))).symm

theorem residueAlgHom_one (c : κ) : residueAlgHom (1 : isometricAut k (RealHahnSeries κ)) c = c := RealHahnSeries.coeff_C_zero c

noncomputable def residueAut : isometricAut k (RealHahnSeries κ) →* (κ ≃ₐ[k] κ) where
  toFun g := AlgEquiv.ofAlgHom (residueAlgHom g) (residueAlgHom g⁻¹)
    (AlgHom.ext fun c => (residueAlgHom_mul g g⁻¹ c).symm.trans (by rw [mul_inv_cancel]; exact residueAlgHom_one c))
    (AlgHom.ext fun c => (residueAlgHom_mul g⁻¹ g c).symm.trans (by rw [inv_mul_cancel]; exact residueAlgHom_one c))
  map_one' := AlgEquiv.ext (residueAlgHom_one (k := k))
  map_mul' g h := AlgEquiv.ext (residueAlgHom_mul g h)

theorem residueAut_coeff_zero (g : isometricAut k (RealHahnSeries κ)) {z : RealHahnSeries κ} (hz : ‖z‖ ≤ 1) :
    residueAut g (z.coeff 0) = ((g : RealHahnSeries κ ≃ₐ[k] RealHahnSeries κ) z).coeff 0 := coeff_zero_isometricAut_C_coeff_zero g hz

theorem residueAut_apply (g : isometricAut k (RealHahnSeries κ)) (c : κ) :
    residueAut g c = ((g : RealHahnSeries κ ≃ₐ[k] RealHahnSeries κ) (RealHahnSeries.C c)).coeff 0 := rfl

theorem residueAut_eq_one_of_mem_grTrivialAut {g : isometricAut k (RealHahnSeries κ)} (hg : (g : RealHahnSeries κ ≃ₐ[k] RealHahnSeries κ) ∈ grTrivialAut k (RealHahnSeries κ)) : residueAut g = 1 :=
  AlgEquiv.ext fun c => by
    by_cases hc : c = 0
    · simp [hc]
    · have := hg (RealHahnSeries.C c) (by simpa using hc)
      rw [RealHahnSeries.norm_C_of_ne_zero hc] at this
      exact (coeff_zero_eq_of_norm_sub_lt_one this).trans (RealHahnSeries.coeff_C_zero c)

theorem residueAut_coeffAutHom {κ₀ : Type*} [Field κ₀] [Algebra k κ₀] [Algebra κ₀ κ] [IsScalarTower k κ₀ κ]
    (σ : κ ≃ₐ[κ₀] κ) (c : κ) : residueAut (RealHahnSeries.coeffAutHom k σ) c = σ c := by
  rw [residueAut_apply, RealHahnSeries.coeffAutHom_apply_coeff, RealHahnSeries.coeff_C_zero]

theorem completeSpace_of_sphericallyComplete {F : Type*} [PseudoMetricSpace F] (h : SphericallyComplete F) : CompleteSpace F := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose M hM using fun n : ℕ => Metric.cauchySeq_iff'.1 hu (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨z, hz⟩ := h (range fun n : ℕ => (u (M n), 1 / ((n : ℝ) + 1))) (range_nonempty _) (by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨u (max (M n) (M m)), (hM n _ (le_max_left _ _)).le, (hM m _ (le_max_right _ _)).le⟩)
  refine ⟨z, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨M n, fun m hm => ?_⟩
  have h1 := hM n m hm
  have h2 : dist z (u (M n)) ≤ 1 / ((n : ℝ) + 1) := mem_iInter₂.1 hz _ ⟨n, rfl⟩
  have := dist_triangle_right (u m) z (u (M n))
  linarith

instance instCompleteSpaceRealHahnSeries : CompleteSpace (RealHahnSeries κ) := completeSpace_of_sphericallyComplete (hahnSeriesSphericallyComplete κ)

noncomputable def residueIntermediateField (Q : K →ₐ[k] RealHahnSeries κ) : IntermediateField k κ where
  carrier := residueFieldImage Q
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    refine ⟨f * g, ?_, ?_⟩ <;> rw [map_mul]
    exacts [(valuationRing κ).mul_mem hf hg, (coeff_zero_mul hf hg).symm]
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    refine ⟨f + g, ?_, ?_⟩ <;> rw [map_add]
    exacts [(valuationRing κ).add_mem hf hg, (RealHahnSeries.coeff_add _ _ _).symm]
  algebraMap_mem' a := by
    refine ⟨algebraMap k K a, ?_, ?_⟩ <;> rw [Q.commutes, RealHahnSeries.algebraMap_eq_C]
    exacts [RealHahnSeries.norm_C_le_one _, (RealHahnSeries.coeff_C_zero _).symm]
  inv_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    by_cases h : (Q f).coeff 0 = 0
    · exact ⟨0, by simp, by simp [h]⟩
    have h1 : ‖Q f‖ = 1 := le_antisymm hf (not_lt.1 (mt (coeff_zero_eq_zero_iff_norm_lt_one hf).2 h))
    have h2 : ‖Q f⁻¹‖ ≤ 1 := by rw [map_inv₀, norm_inv, h1, inv_one]
    refine ⟨f⁻¹, h2, inv_eq_of_mul_eq_one_right ?_⟩
    have h3 : f ≠ 0 := by
      rintro rfl
      simp at h
    rw [← coeff_zero_mul hf h2, ← map_mul, mul_inv_cancel₀ h3, map_one, coeff_zero_one]

theorem mem_residueIntermediateField_iff {Q : K →ₐ[k] RealHahnSeries κ} {c : κ} :
    c ∈ residueIntermediateField Q ↔ ∃ f, ‖Q f‖ ≤ 1 ∧ c = (Q f).coeff 0 := Iff.rfl

theorem coeff_zero_eq_of_sameGraded {P Q : K →ₐ[k] RealHahnSeries κ} (h : SameGraded P Q) {f : K} (hf : ‖P f‖ ≤ 1) :
    (Q f).coeff 0 = (P f).coeff 0 := by
  by_cases h0 : f = 0
  · simp [h0]
  · exact coeff_zero_eq_of_norm_sub_lt_one ((h f h0).trans_le hf)

theorem residueIntermediateField_le_of_sameGraded {P Q : K →ₐ[k] RealHahnSeries κ} (h : SameGraded P Q) : residueIntermediateField P ≤ residueIntermediateField Q := by
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨f, by rwa [h.norm_eq], (coeff_zero_eq_of_sameGraded h hf).symm⟩

theorem residueIntermediateField_eq_of_sameGraded {P Q : K →ₐ[k] RealHahnSeries κ} (h : SameGraded P Q) : residueIntermediateField P = residueIntermediateField Q :=
  le_antisymm (residueIntermediateField_le_of_sameGraded h) (residueIntermediateField_le_of_sameGraded h.symm)

theorem exists_grTrivialAut_coeff_mem_closure_finite [IsAlgClosed κ] {n : ℕ} (hn : Algebra.trdeg k K ≤ n) (P : K →ₐ[k] RealHahnSeries κ) :
    ∃ ρ ∈ grTrivialAut k (RealHahnSeries κ), ∃ S : Set κ, S.Finite ∧ ∀ f γ, (ρ (P f)).coeff γ ∈ (algebraicMatroid k κ).closure S := by
  classical
  obtain ⟨s, -, halg⟩ := exists_finset_card_le_isAlgebraic_of_trdeg_le k K hn
  have key : ∀ s : Finset K, ∃ ρ ∈ grTrivialAut k (RealHahnSeries κ), ∃ S : Set κ, S.Finite ∧
      ∀ t ∈ s, ∀ γ, (ρ (P t)).coeff γ ∈ (algebraicMatroid k κ).closure S := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_mem _, ∅, finite_empty, by simp⟩
    | insert a s ha ih =>
      obtain ⟨ρ₀, hρ₀, S, hS, ht⟩ := ih
      by_cases h : ∀ γ, (ρ₀ (P a)).coeff γ ∈ (algebraicMatroid k κ).closure S
      · refine ⟨ρ₀, hρ₀, S, hS, fun t h' => ?_⟩
        rcases Finset.mem_insert.1 h' with rfl | h'
        exacts [h, ht t h']
      obtain ⟨γ, h1, h2⟩ := exists_grTrivialAut_map_eq_of_coeff_not_mem_closure k h
      let b' : RealHahnSeries κ := RealHahnSeries.mk (fun δ => if δ ≤ γ then (ρ₀ (P a)).coeff δ else 0)
        ((ρ₀ (P a)).isWF_support_coeff.mono fun δ hδ e => hδ (by simp [e]))
      obtain ⟨ρ, hρ, h3, h4⟩ := h2 b' fun δ hδ => if_pos hδ
      have hsub : (algebraicMatroid k κ).closure S ⊆ (algebraicMatroid k κ).closure (insert ((ρ₀ (P a)).coeff γ) S) :=
        (algebraicMatroid k κ).closure_subset_closure (subset_insert _ _)
      refine ⟨ρ * ρ₀, mul_mem hρ hρ₀, insert ((ρ₀ (P a)).coeff γ) S, hS.insert _,
        fun t h' δ => ?_⟩
      change (ρ (ρ₀ (P t))).coeff δ ∈ _
      rcases Finset.mem_insert.1 h' with rfl | h'
      · rw [h3]
        change (if δ ≤ γ then (ρ₀ (P t)).coeff δ else 0) ∈ _
        split_ifs with hδ
        · rcases hδ.lt_or_eq with hδ | rfl
          · exact hsub (h1 δ hδ)
          · exact (algebraicMatroid k κ).subset_closure _ (subset_univ _) (mem_insert _ _)
        · simpa using algebraMap_mem_algebraicMatroid_closure (insert ((ρ₀ (P t)).coeff γ) S) (0 : k)
      · rw [h4 _ (ht t h')]
        exact hsub (ht t h' δ)
  obtain ⟨ρ, hρ, S, hS, ht⟩ := key s
  exact ⟨ρ, hρ, S, hS, fun f => coeff_mem_closure_of_isAlgebraic (halg f) ((ρ : RealHahnSeries κ →ₐ[k] RealHahnSeries κ).comp P) ht⟩

theorem isRkFinite_residueIntermediateField [IsAlgClosed κ] {n : ℕ} (hn : Algebra.trdeg k K ≤ n) (P : K →ₐ[k] RealHahnSeries κ) :
    (algebraicMatroid k κ).IsRkFinite (residueIntermediateField P) := by
  obtain ⟨ρ, hρ, S, hS, h⟩ := exists_grTrivialAut_coeff_mem_closure_finite hn P
  rw [residueIntermediateField_eq_of_sameGraded (sameGraded_comp_of_mem_grTrivialAut P hρ)]
  refine ((algebraicMatroid k κ).isRkFinite_of_finite hS).closure.subset ?_
  rintro _ ⟨f, -, rfl⟩
  exact h f 0

end Desingularization.AbsorbingWords.GaussPointIsometries

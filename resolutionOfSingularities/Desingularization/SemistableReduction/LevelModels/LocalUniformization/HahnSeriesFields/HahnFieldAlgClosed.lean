import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HahnFieldSphericallyComplete
open Set Polynomial

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
universe u

namespace SphericallyComplete

theorem completeSpace_of_sphericallyComplete {F : Type*} [PseudoMetricSpace F] (h : SphericallyComplete F) :
    CompleteSpace F := by
  refine Metric.complete_of_convergent_controlled_sequences (fun n => (1 / 2 : ℝ) ^ n)
    (fun n => by positivity) fun u hu => ?_
  obtain ⟨x, hx⟩ := h (range fun n => (u n, (1 / 2 : ℝ) ^ n)) (range_nonempty _) (by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨u (max n m), (hu n _ _ (le_max_left _ _) le_rfl).le,
      (hu m _ _ (le_max_right _ _) le_rfl).le⟩)
  refine ⟨x, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num)))⟩
  exact Metric.mem_closedBall'.1 (mem_iInter₂.1 hx _ ⟨n, rfl⟩)

theorem exists_forall_norm_sub_le_of_sphericallyComplete {F L : Type*} [NormedField F] [NormedField L] [IsUltrametricDist L]
    (h : SphericallyComplete F) (φ : F →+* L) (hφ : ∀ c, ‖φ c‖ = ‖c‖) (x : L) :
    ∃ c₀, ∀ c, ‖x - φ c₀‖ ≤ ‖x - φ c‖ := by
  obtain ⟨c₀, hc⟩ := h (range fun c => (c, ‖x - φ c‖)) (range_nonempty _) (by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    have h1 := norm_sub_le_max (φ a) x (φ b)
    rw [← map_sub, hφ, norm_sub_rev (φ a)] at h1
    rcases le_max_iff.1 h1 with h2 | h2
    · exact ⟨b, mem_closedBall_iff_norm'.2 h2, Metric.mem_closedBall_self (norm_nonneg _)⟩
    · exact ⟨a, Metric.mem_closedBall_self (norm_nonneg _), mem_closedBall_iff_norm.2 h2⟩)
  refine ⟨c₀, fun c => (norm_sub_le_max x (φ c) _).trans (max_le le_rfl ?_)⟩
  rw [← map_sub, hφ]
  exact mem_closedBall_iff_norm'.1 (mem_iInter₂.1 hc _ ⟨c, rfl⟩)

theorem norm_eval₂_lt_one {F L : Type*} [NormedField F] [NormedField L] [IsUltrametricDist L]
    (φ : F →+* L) (hφ : ∀ c, ‖φ c‖ = ‖c‖) {y : L} (hy : ‖y‖ ≤ 1) (p : F[X])
    (hp : ∀ n, ‖p.coeff n‖ < 1) : ‖p.eval₂ φ y‖ < 1 := by
  rw [eval₂_eq_sum_range]
  obtain ⟨i, -, hi⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (t := Finset.range (p.natDegree + 1)) (by simp) fun i => φ (p.coeff i) * y ^ i
  refine hi.trans_lt ?_
  rw [norm_mul, hφ, norm_pow]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (hp i)
    (pow_le_one₀ (norm_nonneg _) hy)

theorem one_le_norm_multiset_prod {L : Type*} [NormedField L] (s : Multiset L) (h : ∀ a ∈ s, 1 ≤ ‖a‖) :
    1 ≤ ‖s.prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul]
    exact one_le_mul_of_one_le_of_one_le (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

variable {κ : Type*} [Field κ]

theorem exists_norm_sub_C_lt_one_of_integral [IsAlgClosed κ] {L : Type*} [NormedField L] [IsUltrametricDist L]
    (φ : RealHahnSeriesField κ →+* L) (hφ : ∀ c, ‖φ c‖ = ‖c‖) {y : L} (hy : ‖y‖ ≤ 1) (p : (RealHahnSeriesField κ)[X])
    (hm : p.Monic) (hp : ∀ n, ‖p.coeff n‖ ≤ 1) (h0 : p.eval₂ φ y = 0) :
    ∃ a : κ, ‖y - φ (RealHahnSeriesField.C a)‖ < 1 := by
  by_contra! hc
  let q : κ[X] := p.sum fun i a => monomial i (a.coeff 0)
  have hq : ∀ n, q.coeff n = (p.coeff n).coeff 0 := by
    intro n
    simp only [q, Polynomial.sum, finsetSum_coeff, coeff_monomial_apply, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [notMem_support_iff.1 h, RealHahnSeriesField.coeff_zero]
  have hq0 : q ≠ 0 := by
    intro h
    have := hq p.natDegree
    rw [h, hm.coeff_natDegree, ← map_one (RealHahnSeriesField.C (κ := κ)), RealHahnSeriesField.coeff_C_zero] at this
    simp at this
  have h1 : ‖(p - q.map RealHahnSeriesField.C).eval₂ φ y‖ < 1 := by
    refine norm_eval₂_lt_one φ hφ hy _ fun n => RealHahnSeriesField.norm_lt_one_iff.2 fun δ hδ => ?_
    rw [coeff_sub, coeff_map, RealHahnSeriesField.coeff_sub, hq]
    rcases hδ.lt_or_eq with h | rfl
    · rw [RealHahnSeriesField.norm_le_one_iff.1 (hp n) δ h, RealHahnSeriesField.coeff_C_of_ne h.ne, sub_zero]
    · rw [RealHahnSeriesField.coeff_C_zero, sub_self]
  rw [eval₂_sub, h0, zero_sub, norm_neg, eval₂_map,
    (IsAlgClosed.splits q).eq_prod_roots, eval₂_mul, eval₂_C, eval₂_multiset_prod, norm_mul,
    RingHom.comp_apply, hφ, RealHahnSeriesField.norm_C (leadingCoeff_ne_zero.2 hq0), one_mul] at h1
  refine h1.not_ge (one_le_norm_multiset_prod _ fun z hz => ?_)
  rw [Multiset.map_map] at hz
  obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hz
  simpa using hc a

theorem surjective_of_isometry_of_integral [IsAlgClosed κ] {L : Type*} [NormedField L] [IsUltrametricDist L]
    (φ : RealHahnSeriesField κ →+* L) (hφ : ∀ c, ‖φ c‖ = ‖c‖)
    (hint : ∀ y : L, ‖y‖ ≤ 1 → ∃ p : (RealHahnSeriesField κ)[X], p.Monic ∧ (∀ n, ‖p.coeff n‖ ≤ 1) ∧
      p.eval₂ φ y = 0) : Function.Surjective φ := by
  intro x
  obtain ⟨c₀, hc⟩ := exists_forall_norm_sub_le_of_sphericallyComplete (hahnField_sphericallyComplete κ) φ hφ x
  by_contra hx
  have hpos : 0 < ‖x - φ c₀‖ := norm_pos_iff.2 fun h => hx ⟨c₀, (sub_eq_zero.1 h).symm⟩
  obtain ⟨t, ht⟩ := RealHahnSeriesField.exists_norm_eq (κ := κ) hpos
  have ht' : ‖φ t‖ = ‖x - φ c₀‖ := (hφ t).trans ht
  have ht0 : φ t ≠ 0 := norm_pos_iff.1 (ht' ▸ hpos)
  have hy : ‖(x - φ c₀) / φ t‖ ≤ 1 := by rw [norm_div, ht', div_self hpos.ne']
  obtain ⟨p, hm, hp, h0⟩ := hint _ hy
  obtain ⟨a, ha⟩ := exists_norm_sub_C_lt_one_of_integral φ hφ hy p hm hp h0
  have e : (x - φ c₀) / φ t - φ (RealHahnSeriesField.C a) = (x - φ (c₀ + t * RealHahnSeriesField.C a)) / φ t := by
    rw [map_add, map_mul]
    field_simp
    ring
  rw [e, norm_div, ht', div_lt_one hpos] at ha
  exact ha.not_ge (hc _)

end SphericallyComplete

theorem hahnField_isAlgClosed : HahnFieldIsAlgClosed.{u} := by
  intro κ _ _
  let _ : NontriviallyNormedField (RealHahnSeriesField κ) :=
    { non_trivial := by
        obtain ⟨x, hx⟩ := RealHahnSeriesField.exists_norm_eq (κ := κ) two_pos
        exact ⟨x, by rw [hx]; exact one_lt_two⟩ }
  have : CompleteSpace (RealHahnSeriesField κ) := SphericallyComplete.completeSpace_of_sphericallyComplete (hahnField_sphericallyComplete κ)
  let L := AlgebraicClosure (RealHahnSeriesField κ)
  let _ : NormedField L := spectralNorm.normedField (RealHahnSeriesField κ) L
  have : IsUltrametricDist L :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
      (isNonarchimedean_spectralNorm (K := RealHahnSeriesField κ) (L := L))
  have hs := SphericallyComplete.surjective_of_isometry_of_integral (algebraMap (RealHahnSeriesField κ) L) (fun c => spectralNorm_extends c) fun y hy => by
    have hm := minpoly.monic (Algebra.IsIntegral.isIntegral (R := RealHahnSeriesField κ) y)
    exact ⟨minpoly (RealHahnSeriesField κ) y, hm, (spectralValue_le_one_iff hm).1 hy, minpoly.aeval _ y⟩
  exact IsAlgClosed.of_ringEquiv L (RealHahnSeriesField κ)
    (RingEquiv.ofBijective (algebraMap (RealHahnSeriesField κ) L) ⟨RingHom.injective _, hs⟩).symm

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords

import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.SphericalCompletenessDefs

open Set Polynomial

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries
namespace SphericallyCompleteField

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

theorem norm_sub_le_max_norm_sub {L : Type*} [NormedField L] [IsUltrametricDist L] (a b c : L) :
    ‖a - c‖ ≤ max ‖a - b‖ ‖b - c‖ := by
  simpa only [dist_eq_norm] using dist_triangle_max a b c

theorem exists_forall_norm_sub_le {F L : Type*} [NormedField F] [NormedField L] [IsUltrametricDist L]
    (h : SphericallyComplete F) (φ : F →+* L) (hφ : ∀ c, ‖φ c‖ = ‖c‖) (x : L) :
    ∃ c₀, ∀ c, ‖x - φ c₀‖ ≤ ‖x - φ c‖ := by
  obtain ⟨c₀, hc⟩ := h (range fun c => (c, ‖x - φ c‖)) (range_nonempty _) (by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    have h1 := norm_sub_le_max_norm_sub (φ a) x (φ b)
    rw [← map_sub, hφ, norm_sub_rev (φ a)] at h1
    rcases le_max_iff.1 h1 with h2 | h2
    · exact ⟨b, mem_closedBall_iff_norm'.2 h2, Metric.mem_closedBall_self (norm_nonneg _)⟩
    · exact ⟨a, Metric.mem_closedBall_self (norm_nonneg _), mem_closedBall_iff_norm.2 h2⟩)
  refine ⟨c₀, fun c => (norm_sub_le_max_norm_sub x (φ c) _).trans (max_le le_rfl ?_)⟩
  rw [← map_sub, hφ]
  exact mem_closedBall_iff_norm'.1 (mem_iInter₂.1 hc _ ⟨c, rfl⟩)

def closedUnitBall (F : Type*) [NormedField F] [IsUltrametricDist F] : Subring F where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' := fun {a b} ha hb => by
    change ‖a * b‖ ≤ 1; rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' := fun ha hb => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' := fun {a} ha => by change ‖-a‖ ≤ 1; rw [norm_neg]; exact ha

def ResidueIsAlgClosed (F : Type*) [NormedField F] : Prop :=
  ∀ f : Polynomial F, f.Monic → 0 < f.natDegree → (∀ i, ‖f.coeff i‖ ≤ 1) →
    ∃ x : F, ‖x‖ ≤ 1 ∧ ‖f.eval x‖ < 1

theorem exists_norm_sub_lt_one_of_norm_eval_lt_one {F L : Type*} [NormedField F] [IsUltrametricDist F] [NormedField L]
    [IsUltrametricDist L] (hr : ResidueIsAlgClosed F) (φ : F →+* L) (hφ : ∀ c, ‖φ c‖ = ‖c‖) (y : L) :
    ∀ (n : ℕ) (q : (closedUnitBall F)[X]), q.Monic → q.natDegree = n →
      ‖q.eval₂ (φ.comp (closedUnitBall F).subtype) y‖ < 1 → ∃ a : F, ‖y - φ a‖ < 1 := by
  intro n
  induction n with
  | zero =>
    intro q hm hn h1
    rw [(Monic.natDegree_eq_zero hm).1 hn, eval₂_one, norm_one] at h1
    exact absurd h1 (lt_irrefl _)
  | succ n ih =>
    intro q hm hn h1
    obtain ⟨x, hx1, hx⟩ := hr (q.map (closedUnitBall F).subtype) (hm.map _)
      (by rw [hm.natDegree_map, hn]; exact n.succ_pos) (fun i => by
        rw [Polynomial.coeff_map]; exact (q.coeff i).2)
    by_contra! hc
    let x' : closedUnitBall F := ⟨x, hx1⟩
    have hd := modByMonic_add_div q (X - Polynomial.C x')
    rw [modByMonic_X_sub_C_eq_C_eval] at hd
    have hq1m : (q /ₘ (X - Polynomial.C x')).Monic := by
      rw [Monic, leadingCoeff_divByMonic_X_sub_C q (by
        rw [degree_eq_natDegree hm.ne_zero, hn]; exact_mod_cast n.succ_ne_zero)]
      exact hm
    have hq1n : (q /ₘ (X - Polynomial.C x')).natDegree = n := by
      rw [natDegree_divByMonic q (monic_X_sub_C x'), natDegree_X_sub_C, hn, Nat.add_sub_cancel]
    have h2 : 1 ≤ ‖(q /ₘ (X - Polynomial.C x')).eval₂ (φ.comp (closedUnitBall F).subtype) y‖ := by
      by_contra! h3
      obtain ⟨a, ha⟩ := ih _ hq1m hq1n h3
      exact absurd ha (hc a).not_gt
    have h4 : ‖(φ.comp (closedUnitBall F).subtype) (q.eval x')‖ < 1 := by
      rw [RingHom.comp_apply, hφ]
      have : (closedUnitBall F).subtype (q.eval x') = (q.map (closedUnitBall F).subtype).eval x := by
        rw [eval_map]; exact (eval₂_at_apply (closedUnitBall F).subtype x').symm
      rw [this]; exact hx
    have h5 : (y - φ x) * (q /ₘ (X - Polynomial.C x')).eval₂ (φ.comp (closedUnitBall F).subtype) y =
        q.eval₂ (φ.comp (closedUnitBall F).subtype) y - (φ.comp (closedUnitBall F).subtype) (q.eval x') := by
      conv_rhs => rw [← hd]
      rw [eval₂_add, eval₂_C, eval₂_mul, eval₂_sub, eval₂_X, eval₂_C]
      simp [x']
    have h6 : ‖(y - φ x) * (q /ₘ (X - Polynomial.C x')).eval₂ (φ.comp (closedUnitBall F).subtype) y‖ < 1 := by
      rw [h5]
      exact (norm_sub_le_max_norm_sub _ 0 _).trans_lt (max_lt (by simpa using h1) (by simpa using h4))
    rw [norm_mul] at h6
    exact absurd h6 (one_le_mul_of_one_le_of_one_le (hc x) h2).not_gt

theorem exists_norm_sub_lt_one_of_monic_root {F L : Type*} [NormedField F] [IsUltrametricDist F] [NormedField L]
    [IsUltrametricDist L] (hr : ResidueIsAlgClosed F) (φ : F →+* L) (hφ : ∀ c, ‖φ c‖ = ‖c‖) (y : L)
    (f : F[X]) (hm : f.Monic) (hf : ∀ n, ‖f.coeff n‖ ≤ 1) (h0 : f.eval₂ φ y = 0) :
    ∃ a : F, ‖y - φ a‖ < 1 := by
  have hs : (↑f.coeffs : Set F) ⊆ closedUnitBall F := by
    intro c hc
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 (Finset.mem_coe.1 hc)
    exact hf n
  refine exists_norm_sub_lt_one_of_norm_eval_lt_one hr φ hφ y _ (f.toSubring (closedUnitBall F) hs)
    ((monic_toSubring f (closedUnitBall F) hs).2 hm) rfl ?_
  rw [← eval₂_map, map_toSubring, h0, norm_zero]
  exact one_pos

theorem surjective_of_sphericallyComplete {F L : Type*} [NormedField F] [IsUltrametricDist F] [NormedField L]
    [IsUltrametricDist L] (hs : SphericallyComplete F) (hr : ResidueIsAlgClosed F) (φ : F →+* L)
    (hφ : ∀ c, ‖φ c‖ = ‖c‖) (hv : ∀ y : L, ∃ t : F, ‖t‖ = ‖y‖)
    (hint : ∀ y : L, ‖y‖ ≤ 1 → ∃ f : F[X], f.Monic ∧ (∀ n, ‖f.coeff n‖ ≤ 1) ∧ f.eval₂ φ y = 0) :
    Function.Surjective φ := by
  intro x
  obtain ⟨c₀, hc⟩ := exists_forall_norm_sub_le hs φ hφ x
  by_contra hx
  have hpos : 0 < ‖x - φ c₀‖ := norm_pos_iff.2 fun h => hx ⟨c₀, (sub_eq_zero.1 h).symm⟩
  obtain ⟨t, ht⟩ := hv (x - φ c₀)
  have ht' : ‖φ t‖ = ‖x - φ c₀‖ := (hφ t).trans ht
  have ht0 : φ t ≠ 0 := norm_pos_iff.1 (ht' ▸ hpos)
  have hy : ‖(x - φ c₀) / φ t‖ ≤ 1 := by rw [norm_div, ht', div_self hpos.ne']
  obtain ⟨f, hm, hf, h0⟩ := hint _ hy
  obtain ⟨a, ha⟩ := exists_norm_sub_lt_one_of_monic_root hr φ hφ _ f hm hf h0
  have e : (x - φ c₀) / φ t - φ a = (x - φ (c₀ + t * a)) / φ t := by
    rw [map_add, map_mul]
    field_simp
    ring
  rw [e, norm_div, ht', div_lt_one hpos] at ha
  exact ha.not_ge (hc _)

theorem exists_norm_eq_spectralValue {F : Type*} [NormedField F]
    (hdiv : ∀ x : F, x ≠ 0 → ∀ n : ℕ, 0 < n → ∃ y : F, ‖y‖ ^ n = ‖x‖) (f : F[X]) :
    ∃ t : F, ‖t‖ = spectralValue f := by
  have hmem : spectralValue f ∈ range (spectralValueTerms f) :=
    (range_nonempty _).csSup_mem (spectralValueTerms_finite_range f)
  obtain ⟨n, hn⟩ := hmem
  rw [← hn, spectralValueTerms]
  split_ifs with h
  · by_cases hc : f.coeff n = 0
    · refine ⟨0, ?_⟩
      rw [hc, norm_zero, Real.zero_rpow]
      have : (0 : ℝ) < (f.natDegree : ℝ) - n := sub_pos.2 (by exact_mod_cast h)
      positivity
    · obtain ⟨y, hy⟩ := hdiv _ hc (f.natDegree - n) (Nat.sub_pos_of_lt h)
      refine ⟨y, ?_⟩
      have hk : ((f.natDegree - n : ℕ) : ℝ) = (f.natDegree : ℝ) - n := Nat.cast_sub h.le
      rw [← hy, ← hk, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg y), one_div,
        mul_inv_cancel₀ (by exact_mod_cast (Nat.sub_pos_of_lt h).ne'), Real.rpow_one]
  · exact ⟨0, norm_zero⟩

end SphericallyCompleteField

open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SphericallyCompleteField in
theorem isAlgClosedOfSphericallyCompleteDivisible : IsAlgClosedOfSphericallyCompleteDivisible.{u} := by
  intro F _ _ hs hdiv hr
  by_cases htriv : ∃ x : F, 1 < ‖x‖
  · let _ : NontriviallyNormedField F := { non_trivial := htriv }
    have : CompleteSpace F := completeSpace_of_sphericallyComplete hs
    let L := AlgebraicClosure F
    let _ : NormedField L := spectralNorm.normedField F L
    have : IsUltrametricDist L :=
      IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
        (isNonarchimedean_spectralNorm (K := F) (L := L))
    have hsj := surjective_of_sphericallyComplete hs hr (algebraMap F L) (fun c => spectralNorm_extends c)
      (fun y => exists_norm_eq_spectralValue hdiv (minpoly F y)) fun y hy => by
        have hm := minpoly.monic (Algebra.IsIntegral.isIntegral (R := F) y)
        exact ⟨minpoly F y, hm, (spectralValue_le_one_iff hm).1 hy, minpoly.aeval _ y⟩
    exact IsAlgClosed.of_ringEquiv L F
      (RingEquiv.ofBijective (algebraMap F L) ⟨RingHom.injective _, hsj⟩).symm
  · push Not at htriv
    have h1 : ∀ x : F, ‖x‖ < 1 → x = 0 := by
      intro x hx
      by_contra h0
      have := htriv x⁻¹
      rw [norm_inv] at this
      exact absurd ((one_lt_inv₀ (norm_pos_iff.2 h0)).2 hx) this.not_gt
    refine IsAlgClosed.of_exists_root F fun f hm hirr => ?_
    obtain ⟨x, -, hx⟩ := hr f hm hirr.natDegree_pos (fun i => htriv _)
    exact ⟨x, h1 _ hx⟩

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion

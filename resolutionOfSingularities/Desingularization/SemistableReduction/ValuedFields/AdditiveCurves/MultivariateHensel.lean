import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.NewtonIterateIntegrality
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.EtaleNewton

open MvPowerSeries Filter Topology

section
variable {P : Type*} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}
variable {F : Fin j → MvPowerSeries (Fin j) P} {M c : ℝ}

theorem NewtonData.exists_root (h : NewtonData F M c) (S : Subfield P) (hS : IsClosed (S : Set P))
    (hFS : ∀ i I, coeff I (F i) ∈ S) (a0 : Fin j → P) (ha0 : ∀ m, ‖a0 m‖ ≤ 1)
    (ha0S : ∀ m, a0 m ∈ S) {η : ℝ} (hη0 : 0 ≤ η) (hval : ∀ i, ‖coordinateValuation F a0 i‖ ≤ η)
    (hLη : M ^ j / c * η ≤ 1) (hq : M * (M ^ j / c) ^ 2 * η ≤ 1 / 2) :
    ∃ b : Fin j → P, (∀ m, ‖b m‖ ≤ 1) ∧ (∀ m, b m ∈ S) ∧ coordinateValuation F b = 0 ∧
      ∀ m, ‖b m - a0 m‖ ≤ M ^ j / c * η := by
  set L := M ^ j / c with hLdef
  have hL0 : 0 ≤ L := div_nonneg (pow_nonneg (zero_le_one.trans h.M1) _) h.c0.le
  let s : ℕ → Fin j → P := fun n => (newtonStep F)^[n] a0
  have hs : ∀ n, s (n + 1) = newtonStep F (s n) := fun n => Function.iterate_succ_apply' _ _ _
  have inv : ∀ n, (∀ m, ‖s n m‖ ≤ 1) ∧ (∀ m, s n m ∈ S) ∧
      (∀ i, ‖coordinateValuation F (s n) i‖ ≤ η * (1 / 2) ^ n) ∧ (∀ m, ‖s n m - a0 m‖ ≤ L * η) ∧
      ∀ m, ‖s (n + 1) m - s n m‖ ≤ L * (η * (1 / 2) ^ n) := by
    intro n
    induction n with
    | zero =>
      have st := h.newtonIterate_spec a0 ha0 hη0 hval hLη
      have e0 : s 0 = a0 := rfl
      refine ⟨ha0, ha0S, fun i => by rw [e0, pow_zero, mul_one]; exact hval i,
        fun m => by rw [e0, sub_self, norm_zero]; exact mul_nonneg hL0 hη0, ?_⟩
      intro m; rw [hs, e0, pow_zero, mul_one]; exact st.1 m
    | succ n ih =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih
      have hηn : 0 ≤ η * (1 / 2) ^ n := by positivity
      have hηle : η * (1 / 2) ^ n ≤ η :=
        mul_le_of_le_one_right hη0 (pow_le_one₀ (by norm_num) (by norm_num))
      have st := h.newtonIterate_spec (s n) h1 hηn h3 ((mul_le_mul_of_nonneg_left hηle hL0).trans hLη)
      rw [← hs] at st
      have hv : ∀ i, ‖coordinateValuation F (s (n + 1)) i‖ ≤ η * (1 / 2) ^ (n + 1) := by
        intro i
        refine (st.2.2 i).trans ?_
        have hq' : M * L ^ 2 * (η * (1 / 2) ^ n) ≤ 1 / 2 :=
          (mul_le_mul_of_nonneg_left hηle
            (mul_nonneg (zero_le_one.trans h.M1) (sq_nonneg L))).trans hq
        calc M * (L * (η * (1 / 2) ^ n)) ^ 2
            = (M * L ^ 2 * (η * (1 / 2) ^ n)) * (η * (1 / 2) ^ n) := by ring
          _ ≤ 1 / 2 * (η * (1 / 2) ^ n) := mul_le_mul_of_nonneg_right hq' hηn
          _ = η * (1 / 2) ^ (n + 1) := by ring
      have hηn1 : 0 ≤ η * (1 / 2) ^ (n + 1) := by positivity
      have hηle1 : η * (1 / 2) ^ (n + 1) ≤ η :=
        mul_le_of_le_one_right hη0 (pow_le_one₀ (by norm_num) (by norm_num))
      have st2 := h.newtonIterate_spec (s (n + 1)) st.2.1 hηn1 hv
        ((mul_le_mul_of_nonneg_left hηle1 hL0).trans hLη)
      refine ⟨st.2.1, ?_, hv, ?_, ?_⟩
      · intro m; rw [hs]; exact newtonIterate_mem S hS h.restr hFS (s n) h1 h2 m
      · intro m
        have e : s (n + 1) m - a0 m = (s (n + 1) m - s n m) + (s n m - a0 m) := by ring
        rw [e]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le ((h5 m).trans (mul_le_mul_of_nonneg_left hηle hL0)) (h4 m))
      · intro m; rw [hs (n + 1)]; exact st2.1 m
  have hcau : ∀ m, CauchySeq fun n => s n m := by
    intro m
    refine cauchySeq_of_le_geometric_two (C := 2 * (L * η)) fun n => ?_
    rw [dist_eq_norm, norm_sub_rev]
    refine ((inv n).2.2.2.2 m).trans (le_of_eq ?_)
    rw [one_div, inv_pow]
    field_simp
  choose b hb using fun m => cauchySeq_tendsto_of_complete (hcau m)
  have hbn : ∀ m, Tendsto (fun n => ‖b m - s n m‖) atTop (𝓝 0) := by
    intro m
    have := (hb m).sub_const (b m)
    rw [sub_self] at this
    have := this.norm
    rw [norm_zero] at this
    simpa [norm_sub_rev] using this
  refine ⟨b, fun m => ?_, fun m => ?_, ?_, fun m => ?_⟩
  · exact le_of_tendsto' ((hb m).norm) fun n => (inv n).1 m
  · exact hS.mem_of_tendsto (hb m) (Eventually.of_forall fun n => (inv n).2.1 m)
  · have hb1 : ∀ m, ‖b m‖ ≤ 1 := fun m => le_of_tendsto' ((hb m).norm) fun n => (inv n).1 m
    funext i
    rw [Pi.zero_apply, ← norm_le_zero_iff]
    have hT : Tendsto (fun n => M * ∑ m, ‖b m - s n m‖ + η * (1 / 2) ^ n) atTop (𝓝 0) := by
      have t1 : Tendsto (fun n => ∑ m, ‖b m - s n m‖) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum (Finset.univ : Finset (Fin j)) fun m _ => hbn m
      have t2 : Tendsto (fun n : ℕ => η * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)).const_mul η
      simpa using (t1.const_mul M).add t2
    refine ge_of_tendsto' hT fun n => ?_
    have hd : ∀ m, ‖b m - s n m‖ ≤ ∑ m, ‖b m - s n m‖ := fun m =>
      Finset.single_le_sum (f := fun m => ‖b m - s n m‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ m)
    have lip := (h.taylor_vector (s n) b (inv n).1 hb1
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) hd i).1
    calc ‖coordinateValuation F b i‖ = ‖(coordinateValuation F b i - coordinateValuation F (s n) i) + coordinateValuation F (s n) i‖ := by ring_nf
      _ ≤ ‖coordinateValuation F b i - coordinateValuation F (s n) i‖ + ‖coordinateValuation F (s n) i‖ := norm_add_le _ _
      _ ≤ M * ∑ m, ‖b m - s n m‖ + η * (1 / 2) ^ n := add_le_add lip ((inv n).2.2.1 i)
  · exact le_of_tendsto' (((hb m).sub_const (a0 m)).norm) fun n => (inv n).2.2.2.1 m

theorem NewtonData.root_unique (h : NewtonData F M c) (a b : Fin j → P) (ha : ∀ m, ‖a m‖ ≤ 1)
    (hb : ∀ m, ‖b m‖ ≤ 1) (hva : coordinateValuation F a = 0) (hvb : coordinateValuation F b = 0)
    (hab : ∀ m, ‖b m - a m‖ * (M * (M ^ j / c)) < 1) : a = b := by
  by_contra hne
  have : ∃ m, b m ≠ a m := by
    by_contra h0; push_neg at h0; exact hne (funext fun m => (h0 m).symm)
  obtain ⟨m1, hm1⟩ := this
  haveI : Nonempty (Fin j) := ⟨m1⟩
  obtain ⟨m0, -, hm0⟩ := Finset.exists_max_image Finset.univ (fun m => ‖b m - a m‖)
    Finset.univ_nonempty
  set δ := ‖b m0 - a m0‖
  have hδpos : 0 < δ :=
    lt_of_lt_of_le (norm_pos_iff.2 (sub_ne_zero.2 hm1)) (hm0 m1 (Finset.mem_univ _))
  have hT : ∀ i, ‖(jacobianMatrix F a).mulVec (b - a) i‖ ≤ M * δ ^ 2 := by
    intro i
    have := (h.taylor_vector a b ha hb hδpos.le (fun m => hm0 m (Finset.mem_univ _)) i).2
    rw [hva, hvb] at this
    simpa using this
  have hv := norm_inv_le (jacobianMatrix F a) h.M1 h.c0 (h.norm_jacobian_le a ha) (h.jac a ha) (b - a)
    (mul_nonneg (zero_le_one.trans h.M1) (sq_nonneg _)) hT m0
  rw [Pi.sub_apply] at hv
  have h1 := hab m0
  have : δ * (M * (M ^ j / c)) ≥ 1 := by
    have e : M ^ j / c * (M * δ ^ 2) = δ * (δ * (M * (M ^ j / c))) := by ring
    rw [e] at hv
    by_contra hlt; push_neg at hlt
    have := mul_lt_mul_of_pos_left hlt hδpos
    linarith
  linarith

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.EtaleNewton

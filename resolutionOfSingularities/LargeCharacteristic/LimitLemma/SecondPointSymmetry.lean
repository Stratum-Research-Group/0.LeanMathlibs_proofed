import LargeCharacteristic.LimitLemma.Scale
import LargeCharacteristic.LimitLemma.WeightPart
import LargeCharacteristic.LimitLemma.SecondPointField

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries
open scoped ENNReal NNReal

universe u

theorem secondPointSymmetry_map_mem {σ k : Type*} [Fintype σ] [Field k] {C C' : Centre σ k}
    (τ : MvPowerSeries σ k →+* MvPowerSeries σ k) (hτ : ∀ s, τ (C'.Y s) ∈ C.ideal (C'.w s))
    {a : ℝ} {G : MvPowerSeries σ k} (hG : G ∈ C'.ideal a) : τ G ∈ C.ideal a := by
  classical
  have hle : Ideal.map τ (C'.ideal a) ≤ C.ideal a := by
    show Ideal.map τ (Ideal.span {g | ∃ b : σ →₀ ℕ, a ≤ exponentWeight C'.w b ∧
      familyMonomial C'.Y b = g}) ≤ C.ideal a
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    have h : τ (familyMonomial C'.Y b) = ∏ s, (τ (C'.Y s)) ^ b s := by
      simp only [familyMonomial, map_prod, map_pow]
    rw [SetLike.mem_coe, h]
    exact C.ideal_antitone hb
      (ProjectedData.scale_prod_mem C (fun s => τ (C'.Y s)) C'.w hτ b Finset.univ)
  exact hle (Ideal.mem_map_of_mem _ hG)

theorem secondPointSymmetry_constantCoeff {σ k : Type*} [Fintype σ] [Field k]
    (τ : MvPowerSeries σ k ≃+* MvPowerSeries σ k) {f : MvPowerSeries σ k}
    (hf : constantCoeff f = 0) : constantCoeff (τ f) = 0 := by
  by_contra h
  have h1 : IsUnit (constantCoeff (τ f)) := (isUnit_iff_ne_zero (a := constantCoeff (τ f))).2 h
  have hu : IsUnit (τ f) := MvPowerSeries.isUnit_iff_constantCoeff.2 h1
  have hu' : IsUnit f := (isUnit_map_iff τ f).1 hu
  have h2 : IsUnit (constantCoeff f) := MvPowerSeries.isUnit_iff_constantCoeff.1 hu'
  rw [hf] at h2
  exact not_isUnit_zero h2

section Tau

variable {p n : ℕ} {S₀ S : Setting.{u} p n}

theorem secondPointSymmetry_phi_C (D : S₀.GenericChangeData S) (c : S.k) :
    D.φ (MvPowerSeries.C c) = MvPowerSeries.C c := by
  rw [MvPowerSeries.c_eq_algebraMap]
  exact D.φ.commutes c

theorem secondPointSymmetry_phi_symm_X (D : S₀.GenericChangeData S) (i : Fin n) :
    D.φ.symm (X i) = ∑ l, MvPowerSeries.C (D.gg i l) * X l := by
  classical
  rw [AlgEquiv.symm_apply_eq]
  symm
  have h : ∀ m, ∑ l, D.gg i l * D.gg⁻¹ l m = if i = m then 1 else 0 := by
    intro m
    rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv _ D.gg_det, Matrix.one_apply]
  calc D.φ (∑ l, MvPowerSeries.C (D.gg i l) * X l)
        = ∑ l, MvPowerSeries.C (D.gg i l) * ∑ m, MvPowerSeries.C (D.gg⁻¹ l m) * X m := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [map_mul, secondPointSymmetry_phi_C, D.φ_X]
    _ = ∑ m, MvPowerSeries.C (∑ l, D.gg i l * D.gg⁻¹ l m) * X m := by
          simp only [Finset.mul_sum, map_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
          rw [map_mul]
          ring
    _ = X i := by
          simp only [h]
          simp [apply_ite]

def secondPointSymmetry_tau (D : S₀.GenericChangeData S) (io : S.k ≃+* S.k) : S.Ser ≃+* S.Ser :=
  (D.φ.symm.toRingEquiv.trans
    (RingEquiv.ofRingHom (MvPowerSeries.map (io : S.k →+* S.k) : S.Ser →+* S.Ser)
      (MvPowerSeries.map (io.symm : S.k →+* S.k))
      (RingHom.ext fun f => MvPowerSeries.ext fun e => by simp)
      (RingHom.ext fun f => MvPowerSeries.ext fun e => by simp))).trans D.φ.toRingEquiv

theorem secondPointSymmetry_tau_apply (D : S₀.GenericChangeData S) (io : S.k ≃+* S.k)
    (h : S.Ser) :
    secondPointSymmetry_tau D io h = D.φ (MvPowerSeries.map (io : S.k →+* S.k) (D.φ.symm h)) :=
  rfl

theorem secondPointSymmetry_tau_C (D : S₀.GenericChangeData S) (io : S.k ≃+* S.k) (c : S.k) :
    secondPointSymmetry_tau D io (MvPowerSeries.C c) = MvPowerSeries.C (io c) := by
  rw [secondPointSymmetry_tau_apply]
  have h1 : D.φ.symm (MvPowerSeries.C c) = MvPowerSeries.C c := by
    rw [AlgEquiv.symm_apply_eq, secondPointSymmetry_phi_C]
  rw [h1, MvPowerSeries.map_C, secondPointSymmetry_phi_C]
  rfl

theorem secondPointSymmetry_tau_symm (D : S₀.GenericChangeData S) (io : S.k ≃+* S.k) (h : S.Ser) :
    secondPointSymmetry_tau D io (secondPointSymmetry_tau D io.symm h) = h := by
  simp only [secondPointSymmetry_tau_apply, AlgEquiv.symm_apply_apply]
  have : MvPowerSeries.map (io : S.k →+* S.k) (MvPowerSeries.map (io.symm : S.k →+* S.k)
      (D.φ.symm h)) = D.φ.symm h := by
    ext e
    simp
  rw [this, AlgEquiv.apply_symm_apply]

theorem secondPointSymmetry_tau_Fbar (D : S₀.GenericChangeData S) (io : S.k ≃+* S.k)
    (hio : ∀ b, io (D.j b) = D.j b) (a : ℝ) (h : S.Ser) (hh : h ∈ S.Fbar a) :
    secondPointSymmetry_tau D io h ∈ S.Fbar a := by
  rw [D.Fbar_eq] at hh ⊢
  have key : Ideal.map D.φ (Ideal.map (MvPowerSeries.map D.j) (S₀.Fbar a)) ≤
      Ideal.comap (secondPointSymmetry_tau D io)
        (Ideal.map D.φ (Ideal.map (MvPowerSeries.map D.j) (S₀.Fbar a))) := by
    rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    intro f hf
    simp only [Ideal.mem_comap]
    have e1 : secondPointSymmetry_tau D io (D.φ (MvPowerSeries.map D.j f)) =
        D.φ (MvPowerSeries.map D.j f) := by
      rw [secondPointSymmetry_tau_apply, AlgEquiv.symm_apply_apply]
      congr 1
      ext e
      simp [hio]
    rw [e1]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hf)
  exact key hh

theorem secondPointSymmetry_tau_X (D : S₀.GenericChangeData S) (io : S.k ≃+* S.k)
    (E : Matrix (Fin n) (Fin n) S.k) (hgg : ∀ i l, io (D.gg i l) = (D.gg * E) i l) (i : Fin n) :
    secondPointSymmetry_tau D io (X i) =
      ∑ m, MvPowerSeries.C ((D.gg * E * D.gg⁻¹) i m) * X m := by
  classical
  rw [secondPointSymmetry_tau_apply, secondPointSymmetry_phi_symm_X, map_sum, map_sum]
  calc ∑ l, D.φ (MvPowerSeries.map (io : S.k →+* S.k) (MvPowerSeries.C (D.gg i l) * X l))
        = ∑ l, MvPowerSeries.C ((D.gg * E) i l) * ∑ m, MvPowerSeries.C (D.gg⁻¹ l m) * X m := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [map_mul, MvPowerSeries.map_C, MvPowerSeries.map_X, map_mul,
            secondPointSymmetry_phi_C, D.φ_X]
          congr 2
          exact hgg i l
    _ = ∑ m, MvPowerSeries.C (∑ l, (D.gg * E) i l * D.gg⁻¹ l m) * X m := by
          simp only [Finset.mul_sum, map_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
          rw [map_mul]
          ring
    _ = ∑ m, MvPowerSeries.C ((D.gg * E * D.gg⁻¹) i m) * X m := by
          simp only [Matrix.mul_apply]

end Tau

namespace ProjectedData

variable {p n : ℕ} {g : Gauge (n + 2)} {S : Setting.{u} p (n + 2)} (P : ProjectedData g S)

theorem secondPointSymmetry_mem_Fbar_of_lt {h : S.Ser} {a : ℝ} (ha : 0 ≤ a)
    (h1 : ENNReal.ofReal a < S.ubar h) : h ∈ S.Fbar a := by
  unfold Setting.ubar at h1
  obtain ⟨a', h2⟩ := lt_iSup_iff.1 h1
  obtain ⟨hmem, h3⟩ := lt_iSup_iff.1 h2
  rw [ENNReal.ofReal, ENNReal.coe_lt_coe, Real.toNNReal_lt_iff_lt_coe ha] at h3
  exact scale_Fbar_antitone h3.le hmem

theorem secondPointSymmetry_mem_V0 {sc : P.ScaleData} (pr : P.ScalePair sc)
    (τ : S.Ser →+* S.Ser) (hτ : ∀ (a : ℝ) (h : S.Ser), h ∈ S.Fbar a → τ h ∈ S.Fbar a)
    (s : Fin (n + 2)) {a : ℝ} (ha : 0 ≤ a)
    (hab : a < (Fin.cons P.be1 P.be : Fin (n + 2) → ℝ) s) :
    τ ((P.splitCentre P.cu P.constantCoeff_cu (P.om1 sc.Z1 sc.Xs) sc.om1_nonneg).Y s) ∈
      pr.V0.ideal a := by
  have hV0 : S.Dominates pr.V0 := P.dominates_centreVCap pr.c0 pr.constantCoeff_c0 pr.dominates
  refine hV0 a ha (hτ a _ ?_)
  rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨i, rfl⟩
  · rw [Fin.cons_zero] at hab
    simpa [splitCentre] using P.scale_mem_Fbar_x ha hab
  · rw [Fin.cons_succ] at hab
    have h1 : ENNReal.ofReal a < P.tail.ubar (P.Xp i) := by
      by_cases htop : P.tail.ubar (P.Xp i) = ⊤
      · rw [htop]
        exact ENNReal.ofReal_lt_top
      · exact (ENNReal.ofReal_lt_iff_lt_toReal ha htop).2 hab
    have h2 := lt_of_lt_of_le h1 (P.ubar_tail_le (P.Xp i))
    simpa [splitCentre] using secondPointSymmetry_mem_Fbar_of_lt ha h2

theorem secondPointSymmetry_map_Y' (heta : 0 < P.eta) {sc : P.ScaleData} (pr : P.ScalePair sc)
    (τ : S.Ser ≃+* S.Ser) (hτ : ∀ (a : ℝ) (h : S.Ser), h ∈ S.Fbar a → τ h ∈ S.Fbar a)
    (s : Fin (n + 2)) :
    τ ((P.splitCentre P.cu P.constantCoeff_cu (P.om1 sc.Z1 sc.Xs) sc.om1_nonneg).Y s) ∈
      pr.V1.ideal (P.om1 sc.Z1 sc.Xs s) := by
  classical
  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable pr.V1.Y).1 pr.V1.isParameters
  have hφ0 : ∀ t, φ (pr.V0.Y t) = X t := hφ
  set V' := P.splitCentre P.cu P.constantCoeff_cu (P.om1 sc.Z1 sc.Xs) sc.om1_nonneg with hV'
  set y := τ (V'.Y s) with hy
  set β := (Fin.cons P.be1 P.be : Fin (n + 2) → ℝ) s with hβ
  have hZ1pos := P.scale_Z1_pos heta sc
  have hX0 := P.scale_Xs_nonneg heta sc
  obtain ⟨hgap1, hgap2⟩ := P.scale_Za_gap heta sc pr
  have hZa0 : (0 : ℝ) ≤ pr.Za := pr.Za.2
  have hZa := pr.Za_le
  have hL : gaugeL = 100 := rfl
  have hmaxZ : max P.eta P.deltaLow ≤ sc.Z1 / gaugeL := by
    rw [le_div_iff₀ (by norm_num [gaugeL])]
    linarith [sc.Z1_ge]
  have hetaZ : P.eta ≤ sc.Z1 / gaugeL := (le_max_left _ _).trans hmaxZ
  have hDeZ : P.deltaLow ≤ sc.Z1 / gaugeL := (le_max_right _ _).trans hmaxZ
  have hZL0 : 0 ≤ sc.Z1 / gaugeL := by rw [hL]; positivity
  have hZLZ : sc.Z1 / gaugeL ≤ sc.Z1 := div_le_self hZ1pos.le (by norm_num [gaugeL])

  have hβ0 : 0 ≤ β := by
    rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨i, rfl⟩
    · simpa [hβ] using P.be1_nonneg
    · simp only [hβ, Fin.cons_succ]
      exact ENNReal.toReal_nonneg
  have hβb : P.bExt s - 2 * (sc.Z1 / gaugeL) ≤ β := by
    rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨i, rfl⟩
    · simp only [hβ, Fin.cons_zero, scale_bExt_zero]
      have : P.eta = S.maxWeight - P.be1 := rfl
      linarith
    · simp only [hβ, Fin.cons_succ, scale_bExt_succ]
      have h1 := P.b_le_be i
      have h2 : P.deltaLow = (S.tailSetting P.a P.a_isParameters).defect P.Xp := rfl
      show P.b i - 2 * (sc.Z1 / gaugeL) ≤ ((S.tailSetting P.a P.a_isParameters).ubar (P.Xp i)).toReal
      linarith
  have hom1s : P.om1 sc.Z1 sc.Xs s ≤ P.bExt s + sc.Z1 + sc.Z1 / gaugeL := by
    by_cases hl : P.IsLow sc.Z1 s
    · rw [P.scale_om1_low hl]
      linarith [P.scale_class_le hZ1pos.le s]
    · rw [P.scale_om1_not_low hl]
      unfold IsLow at hl
      rw [not_lt, abs_le] at hl
      linarith [hl.1]
  have hle0 := P.scale_om1_le_zero sc
  have hlowt : ∀ t, P.IsLow sc.Z1 t → pr.V0.w t + (sc.Z1 - pr.Za) ≤ P.om1 sc.Z1 sc.Xs t := by
    intro t ht
    have := P.scale_om1_ge_low heta sc ht
    have := (P.scale_V0_w_le sc pr t).2
    linarith

  have hW0 : ∀ ν, coeff ν (φ y) ≠ 0 → β ≤ exponentWeight pr.V0.w ν := by
    intro ν hν
    by_contra hlt
    push Not at hlt
    have hw0 := WeightedInitialForm.exponentWeight_nonneg pr.V0.nonneg ν
    have hm := P.secondPointSymmetry_mem_V0 pr τ.toRingHom hτ s
      (a := (exponentWeight pr.V0.w ν + β) / 2) (by linarith) (by linarith)
    have := (pr.V0.mem_ideal_iff hφ0 _ _).1 hm ν hν
    linarith
  have hcc : constantCoeff (φ y) = 0 := by
    have h0 : constantCoeff (V'.Y s) = 0 := mem_seriesMaximalIdeal.1 (V'.isParameters.mem_maximalIdeal s)
    exact scale_constantCoeff_straighten φ (secondPointSymmetry_constantCoeff τ h0)
  refine (pr.V1.mem_ideal_iff hφ _ _).2 fun ν hν => ?_
  show P.om1 sc.Z1 sc.Xs s ≤ exponentWeight (P.om1 sc.Z1 sc.Xs) ν
  have hν0 : ν ≠ 0 := by
    rintro rfl
    exact hν (by rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hcc)
  have hWν := hW0 ν hν
  unfold exponentWeight at hWν ⊢
  by_cases hB : ∃ t, ν t ≠ 0 ∧ ¬ P.IsLow sc.Z1 t
  · obtain ⟨t, ht, htl⟩ := hB
    have h1 : (1 : ℝ) ≤ ν t := by exact_mod_cast Nat.one_le_iff_ne_zero.2 ht
    have h2 : P.om1 sc.Z1 sc.Xs t = S.maxWeight - sc.Xs := P.scale_om1_not_low htl
    have h3 : (ν t : ℝ) * P.om1 sc.Z1 sc.Xs t ≤ ∑ j, (ν j : ℝ) * P.om1 sc.Z1 sc.Xs j :=
      Finset.single_le_sum (f := fun j => (ν j : ℝ) * P.om1 sc.Z1 sc.Xs j)
        (fun j _ => mul_nonneg (Nat.cast_nonneg _) (sc.om1_nonneg _)) (Finset.mem_univ t)
    have hRX : 0 ≤ S.maxWeight - sc.Xs := by rw [← h2]; exact sc.om1_nonneg _
    have h4 := hle0 s
    rw [h2] at h3
    nlinarith
  · push Not at hB
    have hterm : ∀ t, (ν t : ℝ) * (pr.V0.w t + (sc.Z1 - pr.Za)) ≤
        (ν t : ℝ) * P.om1 sc.Z1 sc.Xs t := by
      intro t
      by_cases ht : ν t = 0
      · simp [ht]
      · exact mul_le_mul_of_nonneg_left (hlowt t (hB t ht)) (Nat.cast_nonneg _)
    have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hterm t
    simp only [mul_add, Finset.sum_add_distrib] at hsum
    rw [← Finset.sum_mul] at hsum
    obtain ⟨l, hl⟩ : ∃ l, ν l ≠ 0 := by
      by_contra h
      push Not at h
      exact hν0 (Finsupp.ext h)
    have hll : P.IsLow sc.Z1 l := hB l hl
    set m := ∑ t, ν t with hm
    have hmR : (m : ℝ) = ∑ t, (ν t : ℝ) := by rw [hm, Nat.cast_sum]
    have hlm : ν l ≤ m := Finset.single_le_sum (f := fun t => ν t) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ l)
    by_cases h2 : 2 ≤ m
    · have h2R : (2 : ℝ) ≤ ∑ t, (ν t : ℝ) := by rw [← hmR]; exact_mod_cast h2
      have hZZ : 0 ≤ sc.Z1 - pr.Za := by linarith
      have h5 : 2 * (sc.Z1 - pr.Za) ≤ (∑ t, (ν t : ℝ)) * (sc.Z1 - pr.Za) :=
        mul_le_mul_of_nonneg_right h2R hZZ
      rw [hL] at hβb hom1s
      linarith
    ·
      have hm1 : m = 1 := by
        have : 1 ≤ ν l := Nat.one_le_iff_ne_zero.2 hl
        omega
      have hνl : ν l = 1 := by
        have : 1 ≤ ν l := Nat.one_le_iff_ne_zero.2 hl
        omega
      have hνt : ∀ t, t ≠ l → ν t = 0 := by
        intro t ht
        have : ν t + ν l ≤ m := by
          rw [hm, ← Finset.sum_pair ht]
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        omega
      have hsingle : ∀ w : Fin (n + 2) → ℝ, ∑ t, (ν t : ℝ) * w t = w l := by
        intro w
        rw [Finset.sum_eq_single l (fun t _ ht => by rw [hνt t ht]; simp) (by simp), hνl]
        simp
      rw [hsingle] at hWν ⊢
      have hV0l := (P.scale_V0_w_le sc pr l).2
      have hdiff : P.bExt s - P.bExt l ≤ pr.Za + 2 * (sc.Z1 / gaugeL) := by linarith
      have hl1 := P.scale_om1_ge_low heta sc hll
      rcases sc.gap s l with hsl | hsl
      ·
        have hsl' := abs_le.1 hsl
        have hsLow : P.IsLow sc.Z1 s := by
          by_contra hns
          have hns' := hns
          unfold IsLow at hns' hll
          rw [not_lt, abs_le] at hns'
          rcases sc.gap l 0 with h | h
          · rw [scale_bExt_zero] at h
            linarith
          · rw [scale_bExt_zero, lt_abs] at h
            rw [lt_abs] at hll
            rcases h with h | h <;> linarith
        rw [P.scale_om1_low hsLow, P.scale_om1_low hll]
        have hsub : {t | ∃ i, |P.bExt i - P.bExt s| ≤ sc.Z1 / gaugeL ∧ P.bExt i = t} ⊆
            {t | ∃ i, |P.bExt i - P.bExt l| ≤ sc.Z1 / gaugeL ∧ P.bExt i = t} := by
          rintro _ ⟨i, hi, rfl⟩
          refine ⟨i, ?_, rfl⟩
          rcases sc.gap i l with h | h
          · exact h
          · exfalso
            rw [abs_le] at hi
            rw [lt_abs] at h
            rcases h with h | h <;> linarith
        have := csSup_le_csSup (P.scale_class_bddAbove sc.Z1 l)
          (P.scale_class_nonempty hZ1pos.le s) hsub
        linarith
      ·
        rw [lt_abs] at hsl
        rcases hsl with h | h
        · rw [hL] at hdiff
          linarith
        · linarith

theorem secondPointSymmetry_map_V1 (hw : ∀ i, 0 < S.centre.w i) (heta : 0 < P.eta)
    {sc : P.ScaleData} (pr : P.ScalePair sc) (τ : S.Ser ≃+* S.Ser)
    (hτ : ∀ (a : ℝ) (h : S.Ser), h ∈ S.Fbar a → τ h ∈ S.Fbar a) (s : Fin (n + 2)) :
    τ (pr.V1.Y s) ∈ pr.V1.ideal (pr.V1.w s) := by
  have hE := P.V1_equiv hw heta pr
  have h1 : pr.V1.Y s ∈ (P.splitCentre P.cu P.constantCoeff_cu (P.om1 sc.Z1 sc.Xs)
      sc.om1_nonneg).ideal (pr.V1.w s) := by
    rw [← hE]
    exact pr.V1.Y_mem_ideal s
  exact secondPointSymmetry_map_mem (C := pr.V1)
    (C' := P.splitCentre P.cu P.constantCoeff_cu (P.om1 sc.Z1 sc.Xs) sc.om1_nonneg)
    τ.toRingHom (fun t => P.secondPointSymmetry_map_Y' heta pr τ hτ t) h1

end ProjectedData

end LimitLemma

end LargeCharacteristic

end

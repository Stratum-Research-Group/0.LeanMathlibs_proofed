import LargeCharacteristic.CentreFacts

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries FormalInverseFunction

variable {k : Type*} [Field k] {m : ℕ}

theorem firstVariableSplit_rename_mem_pow {a : MvPowerSeries (Fin m) k} {N : ℕ}
    (ha : a ∈ seriesMaximalIdeal (Fin m) k ^ N) :
    rename Fin.succ a ∈ seriesMaximalIdeal (Fin (m + 1)) k ^ N := by
  classical
  rw [← le_seriesOrder_iff_mem_pow] at ha ⊢
  refine nat_le_order fun x hx => ?_
  by_cases hr : x ∈ Set.range (Finsupp.mapDomain (Fin.succ : Fin m → Fin (m + 1)))
  · obtain ⟨x', rfl⟩ := hr
    have hx' : Finsupp.mapDomain (Fin.succ : Fin m → Fin (m + 1)) x' =
        Finsupp.embDomain (Fin.succEmb m) x' := by
      rw [Finsupp.embDomain_eq_mapDomain]
      rfl
    have h := coeff_embDomain_rename (R := k) (Fin.succEmb m) a x'
    rw [hx']
    simp only [Fin.coe_succEmb] at h
    rw [h]
    apply coeff_of_lt_order
    refine lt_of_lt_of_le ?_ ha
    have hdeg : (Finsupp.embDomain (Fin.succEmb m) x').degree = x'.degree := by
      rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fin.sum_univ_succ]
      have h0 : Finsupp.embDomain (Fin.succEmb m) x' 0 = 0 := by
        rw [Finsupp.embDomain_of_notMem_range]
        rintro ⟨i, hi⟩
        exact Fin.succ_ne_zero i hi
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact Finsupp.embDomain_apply_self (Fin.succEmb m) x' i
    rw [hx', hdeg] at hx
    exact_mod_cast hx
  · exact coeff_rename_eq_zero _ a hr

theorem firstVariableSplit_algEquiv_rename
    (ψ : MvPowerSeries (Fin (m + 1)) k ≃ₐ[k] MvPowerSeries (Fin (m + 1)) k)
    (hψ : ∀ i : Fin m, ψ (X i.succ) = X i.succ) (a : MvPowerSeries (Fin m) k) :
    ψ (rename Fin.succ a) = rename Fin.succ a := by
  classical
  have hpoly : ∀ P : MvPolynomial (Fin m) k,
      ψ (rename Fin.succ (P : MvPowerSeries (Fin m) k)) = rename Fin.succ (P : MvPowerSeries (Fin m) k) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.coe_C, rename_C]
      exact ψ.commutes c
    | add p q hp hq => rw [MvPolynomial.coe_add, map_add, map_add, hp, hq]
    | mul_X p i hp => rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, map_mul, hp, rename_X, hψ]
  rw [← sub_eq_zero]
  apply eq_zero_of_forall_mem_pow
  intro N
  have hr : a - (truncTotal N a : MvPowerSeries (Fin m) k) ∈ seriesMaximalIdeal (Fin m) k ^ N := by
    rw [← le_seriesOrder_iff_mem_pow]
    refine nat_le_order fun x hx => ?_
    rw [map_sub, MvPolynomial.coeff_coe, coeff_truncTotal _ hx, sub_self]
  have he : ψ (rename Fin.succ a) - rename Fin.succ a =
      ψ (rename Fin.succ (a - (truncTotal N a : MvPowerSeries (Fin m) k))) -
        rename Fin.succ (a - (truncTotal N a : MvPowerSeries (Fin m) k)) := by
    rw [map_sub (rename Fin.succ), map_sub ψ, hpoly]
    ring
  rw [he]
  exact Ideal.sub_mem _ (algEquiv_mem_pow ψ (firstVariableSplit_rename_mem_pow hr))
    (firstVariableSplit_rename_mem_pow hr)

theorem firstVariableSplit_isParameters (f : MvPowerSeries (Fin (m + 1)) k)
    (hf0 : constantCoeff f = 0) (hf1 : coeff (Finsupp.single 0 1) f ≠ 0) :
    IsParameters (Fin.cons f fun i => X i.succ : Fin (m + 1) → MvPowerSeries (Fin (m + 1)) k) := by
  classical
  set Y : Fin (m + 1) → MvPowerSeries (Fin (m + 1)) k := Fin.cons f fun i => X i.succ with hYdef
  refine ⟨fun s => ?_, ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) s
    · simpa [Y, mem_seriesMaximalIdeal] using hf0
    · simpa [Y] using X_mem_seriesMaximalIdeal (k := k) i.succ
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have hlin : ∀ t, ∑ s, g s * linearPart (Y s) t = 0 := by
      intro t
      have := congrFun hg t
      simpa using this
    have h0 : g 0 = 0 := by
      have := hlin 0
      rw [Fin.sum_univ_succ] at this
      have hz : ∀ x : Fin m, ((0 : Fin (m + 1)) = x.succ) = False :=
        fun x => eq_false (Fin.succ_ne_zero x).symm
      simp only [Y, Fin.cons_zero, Fin.cons_succ, linearPart_X, Pi.single_apply, hz, if_false,
        mul_zero, Finset.sum_const_zero, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_right hf1
    intro s
    refine Fin.cases h0 (fun t => ?_) s
    have := hlin t.succ
    rw [Fin.sum_univ_succ, h0, zero_mul, zero_add] at this
    simpa [Y, linearPart_X, Pi.single_apply, Fin.succ_inj] using this

theorem firstVariableSplit_X_dvd (H : MvPowerSeries (Fin (m + 1)) k) :
    (X 0 : MvPowerSeries (Fin (m + 1)) k) ∣ H - rename Fin.succ (killCompl (Fin.succEmb m) H) := by
  classical
  rw [X_dvd_iff]
  intro x hx
  set x' : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => x i.succ
  have hxe : Finsupp.embDomain (Fin.succEmb m) x' = x := by
    ext j
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [hx, Finsupp.embDomain_of_notMem_range]
      rintro ⟨i, hi⟩
      exact Fin.succ_ne_zero i hi
    · have := Finsupp.embDomain_apply_self (Fin.succEmb m) x' i
      simp only [Fin.coe_succEmb] at this
      rw [this]
      simp [x']
  have h1 := coeff_embDomain_rename (R := k) (Fin.succEmb m) (killCompl (Fin.succEmb m) H) x'
  simp only [Fin.coe_succEmb] at h1
  rw [map_sub, ← hxe, h1, coeff_killCompl, sub_self]

theorem firstVariableSplit_exists (f : MvPowerSeries (Fin (m + 1)) k)
    (hf0 : constantCoeff f = 0) (hf1 : coeff (Finsupp.single 0 1) f ≠ 0) :
    ∃ (c : MvPowerSeries (Fin m) k) (u : MvPowerSeries (Fin (m + 1)) k),
      constantCoeff c = 0 ∧ IsUnit u ∧ f = u * (X 0 - rename Fin.succ c) := by
  classical
  set Y : Fin (m + 1) → MvPowerSeries (Fin (m + 1)) k := Fin.cons f fun i => X i.succ with hYdef
  have hY : IsParameters Y := firstVariableSplit_isParameters f hf0 hf1
  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable Y).1 hY
  have hφ0 : φ f = X 0 := by simpa [Y] using hφ 0
  have hφs : ∀ i : Fin m, φ (X i.succ) = X i.succ := fun i => by simpa [Y] using hφ i.succ
  have hψs : ∀ i : Fin m, φ.symm (X i.succ) = X i.succ := fun i => by
    rw [AlgEquiv.symm_apply_eq, hφs]
  set h := φ (X 0) with hh
  set c : MvPowerSeries (Fin m) k := killCompl (Fin.succEmb m) h with hc
  have hdvd : (X 0 : MvPowerSeries (Fin (m + 1)) k) ∣ h - rename Fin.succ c :=
    firstVariableSplit_X_dvd h
  obtain ⟨q, hq⟩ := hdvd
  have hmain : X 0 - rename Fin.succ c = f * φ.symm q := by
    have := congrArg φ.symm hq
    have hX0 : φ.symm (X 0) = f := by rw [AlgEquiv.symm_apply_eq, hφ0]
    rw [map_sub, map_mul, firstVariableSplit_algEquiv_rename φ.symm hψs, hh,
      AlgEquiv.symm_apply_apply, hX0] at this
    exact this
  have hc0 : constantCoeff c = 0 := by
    have hm : h ∈ seriesMaximalIdeal (Fin (m + 1)) k := by
      have := algEquiv_mem_pow φ (n := 1) (g := X 0) (by rw [pow_one]; exact X_mem_seriesMaximalIdeal 0)
      rwa [pow_one] at this
    rw [← coeff_zero_eq_constantCoeff_apply, hc, coeff_killCompl, Finsupp.embDomain_zero,
      coeff_zero_eq_constantCoeff_apply]
    exact mem_seriesMaximalIdeal.1 hm
  have hunit : IsUnit (φ.symm q) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    intro hv
    have hsq : f * φ.symm q ∈ seriesMaximalIdeal (Fin (m + 1)) k ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul (mem_seriesMaximalIdeal.2 hf0) (mem_seriesMaximalIdeal.2 hv)
    rw [← hmain, ← le_seriesOrder_iff_mem_pow] at hsq
    have hlt : ((Finsupp.single (0 : Fin (m + 1)) (1 : ℕ)).degree : ℕ∞) <
        (X 0 - rename Fin.succ c : MvPowerSeries (Fin (m + 1)) k).order :=
      lt_of_lt_of_le (by simp) hsq
    have hco := coeff_of_lt_order hlt
    rw [map_sub, coeff_X, if_pos rfl, coeff_rename_eq_zero] at hco
    · simp at hco
    · rintro ⟨x', hx'⟩
      have h0 := Finsupp.mapDomain_of_notMem_range x' (0 : Fin (m + 1))
        (by rintro ⟨i, hi⟩; exact Fin.succ_ne_zero i hi)
      rw [hx'] at h0
      simp at h0
  refine ⟨c, (hunit.unit⁻¹ : (MvPowerSeries (Fin (m + 1)) k)ˣ), hc0, Units.isUnit _, ?_⟩
  rw [hmain, ← mul_assoc, mul_comm _ f, mul_assoc, hunit.val_inv_mul, mul_one]

theorem firstVariableSplit_linearPart_eq_zero {σ : Type*} [Fintype σ] {G : MvPowerSeries σ k}
    (hG : G ∈ seriesMaximalIdeal σ k ^ 2) : linearPart G = 0 := by
  classical
  funext t
  rw [← le_seriesOrder_iff_mem_pow] at hG
  have hlt : ((Finsupp.single t (1 : ℕ)).degree : ℕ∞) < G.order :=
    lt_of_lt_of_le (by simp) hG
  exact coeff_of_lt_order hlt

theorem firstVariableSplit_linearPart_algEquiv {σ : Type*} [Fintype σ]
    (φ : MvPowerSeries σ k ≃ₐ[k] MvPowerSeries σ k) {F : MvPowerSeries σ k}
    (hF : F ∈ seriesMaximalIdeal σ k) (t : σ) :
    linearPart (φ F) t = ∑ i, linearPart F i * linearPart (φ (X i)) t := by
  classical
  set L : MvPowerSeries σ k := ∑ i, C (linearPart F i) * X i with hL
  have hlinL : linearPart L = linearPart F := by
    funext s
    simp only [hL, linearPart, map_sum, coeff_C_mul, coeff_X, Finsupp.single_left_inj one_ne_zero]
    simp
  have hLm : L ∈ seriesMaximalIdeal σ k :=
    Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (X_mem_seriesMaximalIdeal i)
  have hsq : F - L ∈ seriesMaximalIdeal σ k ^ 2 := by
    refine mem_sq_of_linearPart_eq_zero (Ideal.sub_mem _ hF hLm) ?_
    rw [← linearPartMap_apply, map_sub, linearPartMap_apply, linearPartMap_apply, hlinL, sub_self]
  have h0 := firstVariableSplit_linearPart_eq_zero (algEquiv_mem_pow φ hsq)
  have h1 : linearPart (φ F) = linearPart (φ L) := by
    rw [← sub_eq_zero, ← linearPartMap_apply, ← linearPartMap_apply, ← map_sub, ← map_sub,
      linearPartMap_apply, h0]
  rw [h1, hL, map_sum]
  simp only [map_mul]
  rw [← linearPartMap_apply, map_sum]
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hC : φ (C (linearPart F i)) = C (linearPart F i) := φ.commutes _
  rw [hC, linearPartMap_apply]
  simp [linearPart, coeff_C_mul]

theorem firstVariableSplit_coeff_X_sub (c : MvPowerSeries (Fin m) k) :
    coeff (Finsupp.single 0 1) (X 0 - rename Fin.succ c : MvPowerSeries (Fin (m + 1)) k) = 1 := by
  classical
  rw [map_sub, coeff_X, if_pos rfl, coeff_rename_eq_zero, sub_zero]
  rintro ⟨x', hx'⟩
  have h0 := Finsupp.mapDomain_of_notMem_range x' (0 : Fin (m + 1))
    (by rintro ⟨i, hi⟩; exact Fin.succ_ne_zero i hi)
  rw [hx'] at h0
  simp at h0

theorem firstVariableSplit_decomp {c : MvPowerSeries (Fin m) k} (hc : constantCoeff c = 0)
    (G : MvPowerSeries (Fin (m + 1)) k) :
    ∃ (a : MvPowerSeries (Fin m) k) (q : MvPowerSeries (Fin (m + 1)) k),
      G = rename Fin.succ a + (X 0 - rename Fin.succ c) * q := by
  classical
  have hf0 : constantCoeff (X 0 - rename Fin.succ c : MvPowerSeries (Fin (m + 1)) k) = 0 := by
    rw [map_sub, constantCoeff_X, constantCoeff_rename, hc, sub_zero]
  have hY := firstVariableSplit_isParameters (X 0 - rename Fin.succ c) hf0
    (by rw [firstVariableSplit_coeff_X_sub]; exact one_ne_zero)
  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable _).1 hY
  have hφ0 : φ (X 0 - rename Fin.succ c) = X 0 := by simpa using hφ 0
  have hφs : ∀ i : Fin m, φ (X i.succ) = X i.succ := fun i => by simpa using hφ i.succ
  have hψs : ∀ i : Fin m, φ.symm (X i.succ) = X i.succ := fun i => by
    rw [AlgEquiv.symm_apply_eq, hφs]
  obtain ⟨q, hq⟩ := firstVariableSplit_X_dvd (φ G)
  refine ⟨killCompl (Fin.succEmb m) (φ G), φ.symm q, ?_⟩
  have := congrArg φ.symm hq
  have hX0 : φ.symm (X 0) = X 0 - rename Fin.succ c := by rw [AlgEquiv.symm_apply_eq, hφ0]
  rw [map_sub, map_mul, firstVariableSplit_algEquiv_rename φ.symm hψs, AlgEquiv.symm_apply_apply,
    hX0] at this
  rw [← this]
  ring

theorem firstVariableSplit_linearPart_mul {σ : Type*} [Fintype σ] (f : MvPowerSeries σ k)
    {g : MvPowerSeries σ k} (hg : g ∈ seriesMaximalIdeal σ k) :
    linearPart (f * g) = constantCoeff f • linearPart g := by
  have hsq : (f - C (constantCoeff f)) * g ∈ seriesMaximalIdeal σ k ^ 2 := by
    rw [pow_two]
    refine Ideal.mul_mem_mul (mem_seriesMaximalIdeal.2 ?_) hg
    rw [map_sub, constantCoeff_C, sub_self]
  have h0 := firstVariableSplit_linearPart_eq_zero hsq
  rw [sub_mul, ← linearPartMap_apply, map_sub, sub_eq_zero] at h0
  rw [← linearPartMap_apply, h0]
  funext t
  simp [linearPart, coeff_C_mul]

theorem firstVariableSplit_linearPart_rename (c : MvPowerSeries (Fin m) k) (t : Fin m) :
    linearPart (rename Fin.succ c : MvPowerSeries (Fin (m + 1)) k) t.succ = linearPart c t := by
  classical
  have h5 := coeff_embDomain_rename (R := k) (Fin.succEmb m) c (Finsupp.single t 1)
  simp only [Fin.coe_succEmb, Finsupp.embDomain_single] at h5
  exact h5

theorem firstVariableSplit_linearPart_rename_zero (c : MvPowerSeries (Fin m) k) :
    linearPart (rename Fin.succ c : MvPowerSeries (Fin (m + 1)) k) 0 = 0 := by
  classical
  have h := firstVariableSplit_coeff_X_sub c
  rw [map_sub, coeff_X, if_pos rfl, sub_eq_self] at h
  exact h

theorem firstVariableSplit_isParameters_of_triangular
    {Y Y' : Fin (m + 1) → MvPowerSeries (Fin (m + 1)) k} (hY : IsParameters Y)
    {v : MvPowerSeries (Fin (m + 1)) k} (hv : IsUnit v) (h0 : Y' 0 = v * Y 0)
    (q : Fin m → MvPowerSeries (Fin (m + 1)) k) (hs : ∀ i, Y' i.succ = Y i.succ - Y' 0 * q i) :
    IsParameters Y' := by
  classical
  have hm0 : Y' 0 ∈ seriesMaximalIdeal (Fin (m + 1)) k := by
    rw [h0]
    exact Ideal.mul_mem_left _ _ (hY.mem_maximalIdeal 0)
  have hm : ∀ s, Y' s ∈ seriesMaximalIdeal (Fin (m + 1)) k := by
    intro s
    refine Fin.cases hm0 (fun i => ?_) s
    rw [hs]
    exact Ideal.sub_mem _ (hY.mem_maximalIdeal _) (Ideal.mul_mem_right _ _ hm0)
  refine ⟨hm, ?_⟩
  have hl0 : linearPart (Y' 0) = constantCoeff v • linearPart (Y 0) := by
    rw [h0, firstVariableSplit_linearPart_mul v (hY.mem_maximalIdeal 0)]
  have hls : ∀ i, linearPart (Y' i.succ) =
      linearPart (Y i.succ) - constantCoeff (q i) • linearPart (Y' 0) := by
    intro i
    rw [hs, ← linearPartMap_apply, map_sub, linearPartMap_apply, linearPartMap_apply, mul_comm,
      firstVariableSplit_linearPart_mul (q i) hm0]
  have hv0 : constantCoeff v ≠ 0 := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero] at hv
    exact hv
  rw [Fintype.linearIndependent_iff]
  intro g hg
  set v0 := constantCoeff v
  set g' : Fin (m + 1) → k := Fin.cons (v0 * g 0 - ∑ i, g i.succ * (constantCoeff (q i) * v0))
    (fun i => g i.succ) with hg'
  have hcomb : ∑ s, g' s • linearPart (Y s) = 0 := by
    funext t
    have h1 := congrFun hg t
    rw [Fin.sum_univ_succ] at h1
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hl0, hls, Pi.sub_apply,
      Pi.zero_apply, mul_sub, Finset.sum_sub_distrib] at h1
    rw [Finset.sum_apply, Fin.sum_univ_succ]
    simp only [Pi.smul_apply, smul_eq_mul, hg', Fin.cons_zero, Fin.cons_succ, Pi.zero_apply]
    have hsum : ∑ i, g i.succ * (constantCoeff (q i) * (v0 * linearPart (Y 0) t)) =
        (∑ i, g i.succ * (constantCoeff (q i) * v0)) * linearPart (Y 0) t := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsum] at h1
    linear_combination h1
  have hz := (Fintype.linearIndependent_iff.1 hY.linearIndependent) g' hcomb
  have hsucc : ∀ i : Fin m, g i.succ = 0 := fun i => by simpa [hg'] using hz i.succ
  have hz0 := hz 0
  simp only [hg', Fin.cons_zero, hsucc, zero_mul, Finset.sum_const_zero, sub_zero] at hz0
  intro s
  refine Fin.cases ((mul_eq_zero.1 hz0).resolve_left hv0) (fun i => hsucc i) s

theorem firstVariableSplit_isParameters_tail {c : MvPowerSeries (Fin m) k}
    {a : Fin m → MvPowerSeries (Fin m) k}
    (h : IsParameters (Fin.cons (X 0 - rename Fin.succ c) (fun i => rename Fin.succ (a i)) :
      Fin (m + 1) → MvPowerSeries (Fin (m + 1)) k)) : IsParameters a := by
  classical
  refine ⟨fun i => ?_, ?_⟩
  · have := h.mem_maximalIdeal i.succ
    rw [Fin.cons_succ, mem_seriesMaximalIdeal, constantCoeff_rename] at this
    exact mem_seriesMaximalIdeal.2 this
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have hz := (Fintype.linearIndependent_iff.1 h.linearIndependent) (Fin.cons 0 g) (by
      funext t
      rw [Finset.sum_apply, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Pi.zero_apply, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
      refine Fin.cases ?_ (fun t' => ?_) t
      · simp [firstVariableSplit_linearPart_rename_zero]
      · simp only [firstVariableSplit_linearPart_rename]
        have := congrFun hg t'
        simpa [Finset.sum_apply] using this)
    intro i
    simpa using hz i.succ

end LimitLemma

end LargeCharacteristic

end

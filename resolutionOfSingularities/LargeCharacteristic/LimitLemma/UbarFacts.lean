import LargeCharacteristic.LimitLemma.ExpansionMap

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries
open scoped ENNReal NNReal

universe u

namespace Setting

variable {p n : ℕ} (S : Setting.{u} p n)

theorem ubarFacts_idealL_antitone : Antitone S.idealL := fun _ _ h =>
  Ideal.comap_mono (S.centre.ideal_antitone h)

theorem ubarFacts_Fbar_antitone : Antitone S.Fbar := fun _ _ h =>
  Ideal.map_mono (S.ubarFacts_idealL_antitone h)

theorem ubarFacts_idealL_mul_le (a b : ℝ) : S.idealL a * S.idealL b ≤ S.idealL (a + b) :=
  (Ideal.le_comap_mul S.io).trans (Ideal.comap_mono (S.centre.ideal_mul_le a b))

theorem ubarFacts_Fbar_mul_le (a b : ℝ) : S.Fbar a * S.Fbar b ≤ S.Fbar (a + b) := by
  rw [Fbar, Fbar, ← Ideal.map_mul]
  exact Ideal.map_mono (S.ubarFacts_idealL_mul_le a b)

theorem ubarFacts_Fbar_zero : S.Fbar 0 = ⊤ := by
  rw [Fbar, idealL, S.centre.ideal_of_nonpos le_rfl, Ideal.comap_top, Ideal.map_top]

theorem ubarFacts_le_ubar {h : S.Ser} {a : ℝ≥0} (ha : h ∈ S.Fbar a) : (a : ℝ≥0∞) ≤ S.ubar h :=
  le_iSup₂ (f := fun (a : ℝ≥0) (_ : h ∈ S.Fbar a) => (a : ℝ≥0∞)) a ha

theorem ubarFacts_add_le_mul (g h : S.Ser) : S.ubar g + S.ubar h ≤ S.ubar (g * h) := by
  have h0 : ∀ x : S.Ser, x ∈ S.Fbar ((0 : ℝ≥0) : ℝ) := fun x => by
    rw [NNReal.coe_zero, S.ubarFacts_Fbar_zero]
    exact Submodule.mem_top
  refine ENNReal.biSup_add_biSup_le' ⟨0, h0 g⟩ ⟨0, h0 h⟩ fun a ha b hb => ?_
  have hab : g * h ∈ S.Fbar ((a + b : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_add]
    exact S.ubarFacts_Fbar_mul_le a b (Ideal.mul_mem_mul ha hb)
  have := S.ubarFacts_le_ubar hab
  rwa [ENNReal.coe_add] at this

theorem ubarFacts_min_le_add (g h : S.Ser) : min (S.ubar g) (S.ubar h) ≤ S.ubar (g + h) := by
  refine le_of_forall_lt fun x hx => ?_
  obtain ⟨a, ha, hxa⟩ : ∃ a : ℝ≥0, g ∈ S.Fbar a ∧ x < a := by
    simpa [ubar, lt_iSup_iff] using lt_of_lt_of_le hx (min_le_left _ _)
  obtain ⟨b, hb, hxb⟩ : ∃ b : ℝ≥0, h ∈ S.Fbar b ∧ x < b := by
    simpa [ubar, lt_iSup_iff] using lt_of_lt_of_le hx (min_le_right _ _)
  have hg : g ∈ S.Fbar (min a b : ℝ≥0) :=
    S.ubarFacts_Fbar_antitone (by exact_mod_cast min_le_left a b) ha
  have hh : h ∈ S.Fbar (min a b : ℝ≥0) :=
    S.ubarFacts_Fbar_antitone (by exact_mod_cast min_le_right a b) hb
  refine lt_of_lt_of_le ?_ (S.ubarFacts_le_ubar (Ideal.add_mem _ hg hh))
  rw [ENNReal.coe_min]
  exact lt_min hxa hxb

theorem ubarFacts_nuK_eq_zero_of_isUnit {g : S.Lam} (hg : IsUnit g) : S.nuK g = 0 := by
  obtain ⟨u, rfl⟩ := hg
  have h := S.centre.value_mul (S.io u) (S.io ↑u⁻¹)
  rw [← map_mul, Units.mul_inv, map_one, Centre.value_one] at h
  exact (add_eq_zero.1 h.symm).1

theorem ubarFacts_exists_weight_lb (hw : ∀ i, 0 < S.centre.w i) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, c ≤ S.centre.w i := by
  rcases isEmpty_or_nonempty (Fin n) with h | h
  · exact ⟨1, one_pos, fun i => (IsEmpty.false i).elim⟩
  · obtain ⟨i0, hi0⟩ := Finite.exists_min S.centre.w
    exact ⟨_, hw i0, hi0⟩

theorem ubarFacts_varIdeal_le_spanY :
    AdicSubst.varIdeal (Fin n) S.K' ≤ Ideal.span (Set.range S.centre.Y) := by
  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable S.centre.Y).1 S.centre.isParameters
  intro g hg
  have hg0 : constantCoeff g = 0 := AdicSubst.varIdeal_le_ker hg
  have hφg : constantCoeff (φ g) = 0 := by
    by_contra h
    have hu : IsUnit (φ g) := (MvPowerSeries.isUnit_iff_constantCoeff).2 (isUnit_iff_ne_zero.2 h)
    have : IsUnit g := (isUnit_map_iff φ g).1 hu
    rw [MvPowerSeries.isUnit_iff_constantCoeff, hg0] at this
    exact not_isUnit_zero this
  have h1 : φ g ∈ AdicSubst.varIdeal (Fin n) S.K' := AdicSubst.mem_varIdeal_of_constantCoeff hφg
  have h2 : φ.symm (φ g) ∈ Ideal.map φ.symm (AdicSubst.varIdeal (Fin n) S.K') :=
    Ideal.mem_map_of_mem _ h1
  rw [AlgEquiv.symm_apply_apply, Ideal.map_span] at h2
  refine Ideal.span_mono ?_ h2
  rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
  exact ⟨s, ((φ.symm_apply_eq).2 (hφ s).symm).symm⟩

theorem ubarFacts_centre_ideal_pow_le (c : ℝ) (N : ℕ) :
    S.centre.ideal c ^ N ≤ S.centre.ideal (N * c) := by
  induction N with
  | zero => simp [S.centre.ideal_of_nonpos le_rfl]
  | succ N ih =>
    rw [pow_succ]
    calc S.centre.ideal c ^ N * S.centre.ideal c ≤ S.centre.ideal (N * c) * S.centre.ideal c :=
          Ideal.mul_mono_left ih
      _ ≤ S.centre.ideal (N * c + c) := S.centre.ideal_mul_le _ _
      _ = S.centre.ideal ((N + 1 : ℕ) * c) := by push_cast; ring_nf

theorem ubarFacts_exists_varIdeal_pow_le (hw : ∀ i, 0 < S.centre.w i) (a : ℝ) :
    ∃ N : ℕ, AdicSubst.varIdeal (Fin n) S.K' ^ N ≤ S.centre.ideal a := by
  obtain ⟨c, hc, hcw⟩ := S.ubarFacts_exists_weight_lb hw
  refine ⟨⌈a / c⌉₊, ?_⟩
  have hY : Ideal.span (Set.range S.centre.Y) ≤ S.centre.ideal c := by
    rw [Ideal.span_le]
    rintro _ ⟨s, rfl⟩
    exact S.centre.ideal_antitone (hcw s) (S.centre.Y_mem_ideal s)
  calc AdicSubst.varIdeal (Fin n) S.K' ^ ⌈a / c⌉₊
      ≤ Ideal.span (Set.range S.centre.Y) ^ ⌈a / c⌉₊ :=
        Ideal.pow_right_mono S.ubarFacts_varIdeal_le_spanY _
    _ ≤ S.centre.ideal c ^ ⌈a / c⌉₊ := Ideal.pow_right_mono hY _
    _ ≤ S.centre.ideal (⌈a / c⌉₊ * c) := S.ubarFacts_centre_ideal_pow_le c _
    _ ≤ S.centre.ideal a := S.centre.ideal_antitone (by
        have := Nat.le_ceil (a / c)
        calc a = a / c * c := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right this hc.le)

theorem ubarFacts_mem_idealL_of_coeff (hw : ∀ i, 0 < S.centre.w i) (a : ℝ) :
    ∃ N : ℕ, ∀ g : S.Lam, (∀ f : Fin n →₀ ℕ, f.degree < N → coeff f (S.expansionO g) = 0) →
      g ∈ S.idealL a := by
  obtain ⟨N, hN⟩ := S.ubarFacts_exists_varIdeal_pow_le hw a
  refine ⟨N, fun g hg => ?_⟩
  show S.io g ∈ S.centre.ideal a
  refine hN (AdicSubst.mem_varIdeal_pow_of_coeff N _ fun f hf => ?_)
  rw [io_eq_expansion, expansion, RingHom.comp_apply, coeff_map, hg f hf, map_zero]

theorem ubarFacts_quotient_finite_free (hw : ∀ i, 0 < S.centre.w i) (a : ℝ) :
    Module.Finite (PowerSeries S.k) (S.Lam ⧸ S.idealL a) ∧
      Module.Free (PowerSeries S.k) (S.Lam ⧸ S.idealL a) := by
  obtain ⟨N, hN⟩ := S.ubarFacts_mem_idealL_of_coeff hw a
  let ι := {f : Fin n →₀ ℕ // f.degree < N}
  have : Finite ι := (Finsupp.finite_of_degree_lt N).to_subtype
  let ψ : S.Lam →ₗ[PowerSeries S.k] (ι → S.Oint) :=
    { toFun := fun g f => coeff f.1 (S.expansionO g)
      map_add' := fun g h => by funext f; simp
      map_smul' := fun r g => by
        funext f
        simp only [RingHom.id_apply, Pi.smul_apply]
        rw [MvPowerSeries.smul_eq_C_mul, map_mul, expansionO_C, coeff_C_mul, Algebra.smul_def] }
  let q : S.Lam →ₗ[PowerSeries S.k] S.Lam ⧸ S.idealL a :=
    (Ideal.Quotient.mkₐ (PowerSeries S.k) (S.idealL a)).toLinearMap
  have hqker : LinearMap.ker ψ ≤ LinearMap.ker q := by
    intro g hg
    rw [LinearMap.mem_ker]
    refine Ideal.Quotient.eq_zero_iff_mem.2 (hN g fun f hf => ?_)
    exact congrFun (LinearMap.mem_ker.1 hg) ⟨f, hf⟩
  have : Module.Finite (PowerSeries S.k) (LinearMap.range ψ) := Module.IsNoetherian.finite _ _
  have hfin1 : Module.Finite (PowerSeries S.k) (S.Lam ⧸ LinearMap.ker ψ) :=
    Module.Finite.equiv ψ.quotKerEquivRange.symm
  have hfin : Module.Finite (PowerSeries S.k) (S.Lam ⧸ S.idealL a) := by
    refine Module.Finite.of_surjective ((LinearMap.ker ψ).liftQ q hqker) ?_
    intro y
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Submodule.Quotient.mk g, rfl⟩
  have htf : Module.IsTorsionFree (PowerSeries S.k) (S.Lam ⧸ S.idealL a) := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun r y h => ?_
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    by_cases hr : r = 0
    · exact Or.inl hr
    · right
      rw [Algebra.smul_def, ← Ideal.Quotient.mk_algebraMap, ← map_mul,
        Ideal.Quotient.eq_zero_iff_mem] at h
      rw [Ideal.Quotient.eq_zero_iff_mem]
      have h' : S.io (C r * g) ∈ S.centre.ideal a := h
      rw [map_mul, S.expansion_io_isExpansion.apply_C] at h'
      have hu : IsUnit (C (algebraMap (PowerSeries S.k) S.K' r) : S.BB) := by
        rw [MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_C, isUnit_iff_ne_zero]
        intro h0
        exact hr (S.Oint_algebraMap_injective (by rw [h0, map_zero]))
      exact (Ideal.unit_mul_mem_iff_mem _ hu).1 h'
  exact ⟨hfin, inferInstance⟩

theorem ubarFacts_finite_weights (hw : ∀ i, 0 < S.centre.w i) (c : ℝ) :
    {b : Fin n →₀ ℕ | exponentWeight S.centre.w b ≤ c}.Finite := by
  obtain ⟨m, hm, hmw⟩ := S.ubarFacts_exists_weight_lb hw
  refine (Finsupp.finite_of_degree_le ⌈c / m⌉₊).subset fun b hb => ?_
  simp only [Set.mem_ofPred_eq] at hb ⊢
  have h1 : (b.degree : ℝ) * m ≤ exponentWeight S.centre.w b := by
    rw [exponentWeight, Finsupp.degree_eq_sum, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hmw s) (Nat.cast_nonneg _)
  have h2 : (b.degree : ℝ) ≤ c / m := by
    rw [le_div_iff₀ hm]
    linarith
  exact Nat.cast_le.1 (h2.trans (Nat.le_ceil _))

theorem ubarFacts_value_eq_weight (hw : ∀ i, 0 < S.centre.w i) {g : S.BB} (a : ℝ)
    (hg : S.centre.value g ≤ ENNReal.ofReal a) :
    ∃ b : Fin n →₀ ℕ, exponentWeight S.centre.w b ≤ max a 0 ∧
      S.centre.value g = ENNReal.ofReal (exponentWeight S.centre.w b) := by
  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable S.centre.Y).1 S.centre.isParameters
  rw [S.centre.value_eq_iInf hφ] at hg ⊢
  have hpos : 0 < max a 0 + 1 := by have := le_max_right a 0; linarith
  let T : Set (Fin n →₀ ℕ) :=
    {b | coeff b (φ g) ≠ 0 ∧ exponentWeight S.centre.w b ≤ max a 0 + 1}
  have hT : T.Finite := (S.ubarFacts_finite_weights hw _).subset fun b hb => hb.2
  have hne : T.Nonempty := by
    have hlt : (⨅ (b : Fin n →₀ ℕ) (_ : coeff b (φ g) ≠ 0),
        ENNReal.ofReal (exponentWeight S.centre.w b)) < ENNReal.ofReal (max a 0 + 1) := by
      refine lt_of_le_of_lt hg ?_
      rw [ENNReal.ofReal_lt_ofReal_iff hpos]
      linarith [le_max_left a 0]
    rw [iInf_lt_iff] at hlt
    obtain ⟨b, hb⟩ := hlt
    rw [iInf_lt_iff] at hb
    obtain ⟨hb0, hb⟩ := hb
    exact ⟨b, hb0, ((ENNReal.ofReal_lt_ofReal_iff hpos).1 hb).le⟩
  obtain ⟨b0, hb0T, hmin⟩ := Set.exists_min_image T (fun b => exponentWeight S.centre.w b) hT hne
  have heq : (⨅ (b : Fin n →₀ ℕ) (_ : coeff b (φ g) ≠ 0),
      ENNReal.ofReal (exponentWeight S.centre.w b)) =
      ENNReal.ofReal (exponentWeight S.centre.w b0) := by
    apply le_antisymm
    · exact iInf₂_le b0 hb0T.1
    · refine le_iInf₂ fun b hb => ENNReal.ofReal_le_ofReal ?_
      by_cases hbT : exponentWeight S.centre.w b ≤ max a 0 + 1
      · exact hmin b ⟨hb, hbT⟩
      · push Not at hbT
        linarith [hb0T.2]
  refine ⟨b0, ?_, heq⟩
  rw [heq] at hg
  rcases ENNReal.ofReal_le_ofReal_iff'.1 hg with h | h
  · exact h.trans (le_max_left _ _)
  · exact h.trans (le_max_right _ _)

theorem ubarFacts_finite_nuK_values_le (hw : ∀ i, 0 < S.centre.w i) (a : ℝ) :
    (Set.range S.nuK ∩ Set.Iic (ENNReal.ofReal a)).Finite := by
  refine ((S.ubarFacts_finite_weights hw (max a 0)).image
    fun b => ENNReal.ofReal (exponentWeight S.centre.w b)).subset ?_
  rintro _ ⟨⟨g, rfl⟩, hg⟩
  obtain ⟨b, hb, heq⟩ := S.ubarFacts_value_eq_weight hw (g := S.io g) a hg
  exact ⟨b, hb, heq.symm⟩

theorem ubarFacts_exists_G (i : Fin n) :
    ∃ G : S.Lam, constantCoeff (S.io G) = 0 ∧ ∃ d : ℕ, S.red G = X i ^ d := by
  classical
  obtain ⟨N, hN⟩ := S.xiO_pow_mem i
  obtain ⟨η, hη⟩ := Ideal.mem_span_singleton'.1 hN
  obtain ⟨Q, hQm, hQ⟩ := (mem_integralClosure_iff _ _).1 η.2
  let r := Q.natDegree
  let G : S.Lam := ∑ k ∈ Finset.range (r + 1),
    C (Q.coeff k * PowerSeries.X ^ (r - k)) * X i ^ (N * k)
  refine ⟨G, ?_, N * r, ?_⟩
  · have hξ : S.xi i ^ N = algebraMap (PowerSeries S.k) S.K' PowerSeries.X * (η : S.K') := by
      have := congrArg (fun z : S.Oint => (z : S.K')) hη
      simp only [xiO, SubmonoidClass.coe_pow, MulMemClass.coe_mul] at this
      rw [← this, mul_comm]
      rfl
    simp only [G, map_sum, map_mul, map_pow, S.expansion_io_isExpansion.apply_C,
      S.expansion_io_isExpansion.apply_X, constantCoeff_C, map_add, constantCoeff_X, add_zero]
    have hterm : ∀ k ∈ Finset.range (r + 1),
        algebraMap (PowerSeries S.k) S.K' (Q.coeff k) *
          algebraMap (PowerSeries S.k) S.K' PowerSeries.X ^ (r - k) * S.xi i ^ (N * k) =
        algebraMap (PowerSeries S.k) S.K' PowerSeries.X ^ r *
          (algebraMap (PowerSeries S.k) S.K' (Q.coeff k) * (η : S.K') ^ k) := by
      intro k hk
      have hk' : k ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      rw [pow_mul, hξ, mul_pow]
      calc _ = algebraMap (PowerSeries S.k) S.K' (Q.coeff k) *
            (algebraMap (PowerSeries S.k) S.K' PowerSeries.X ^ (r - k) *
              algebraMap (PowerSeries S.k) S.K' PowerSeries.X ^ k) * (η : S.K') ^ k := by ring
        _ = _ := by rw [← pow_add, Nat.sub_add_cancel hk']; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Polynomial.eval₂_eq_sum_range, hQ,
      mul_zero]
  · simp only [G, red, map_sum, map_mul, map_pow, map_C, map_X]
    rw [Finset.sum_eq_single r]
    · rw [Nat.sub_self, pow_zero, mul_one, hQm.coeff_natDegree, map_one, map_one, one_mul]
    · intro k hk hkr
      have hk' : k < r := lt_of_le_of_ne (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) hkr
      rw [PowerSeries.constantCoeff_X, map_zero, zero_pow (Nat.sub_ne_zero_of_lt hk'), mul_zero,
        zero_mul]
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_self r)) h

theorem ubarFacts_exists_pow_le_Fbar (hw : ∀ i, 0 < S.centre.w i) (a : ℝ) :
    ∃ N : ℕ, seriesMaximalIdeal (Fin n) S.k ^ N ≤ S.Fbar a := by
  obtain ⟨M, hM⟩ := S.ubarFacts_exists_varIdeal_pow_le hw a
  have hrad : AdicSubst.varIdeal (Fin n) S.k ≤ (S.Fbar a).radical := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨G, hG0, d, hGd⟩ := S.ubarFacts_exists_G i
    refine ⟨d * M, ?_⟩
    have hGM : G ^ M ∈ S.idealL a := by
      show S.io (G ^ M) ∈ S.centre.ideal a
      rw [map_pow]
      exact hM (Ideal.pow_mem_pow (AdicSubst.mem_varIdeal_of_constantCoeff hG0) M)
    have := Ideal.mem_map_of_mem S.red hGM
    rwa [map_pow, hGd, ← pow_mul] at this
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad
    (Submodule.fg_span (Set.finite_range _))
  refine ⟨N, fun g hg => hN (AdicSubst.mem_varIdeal_pow_of_coeff N g fun e he => ?_)⟩
  have hord := (le_seriesOrder_iff_mem_pow g N).2 hg
  exact coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast he) hord)

theorem ubarFacts_dominates_pos (hw : ∀ i, 0 < S.centre.w i) {V : Centre (Fin n) S.k}
    (hV : S.Dominates V) (i : Fin n) : 0 < V.w i := by
  by_contra h
  have hwi : V.w i = 0 := le_antisymm (not_lt.1 h) (V.nonneg i)
  obtain ⟨N, hN⟩ := S.ubarFacts_exists_pow_le_Fbar hw 1
  have hmem : V.Y i ^ N ∈ V.ideal 1 :=
    hV 1 zero_le_one (hN (Ideal.pow_mem_pow (V.isParameters.mem_maximalIdeal i) N))
  have h1 := V.le_value (a := 1) (by rw [NNReal.coe_one]; exact hmem)
  have hv : V.value (V.Y i) = 0 := by
    obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable V.Y).1 V.isParameters
    rw [V.value_eq_iInf hφ]
    refine le_antisymm ((iInf₂_le (Finsupp.single i 1) ?_).trans ?_) bot_le
    · rw [hφ i, coeff_X]
      simp
    · rw [exponentWeight_single, hwi, ENNReal.ofReal_zero]
  have hvN : ∀ m : ℕ, V.value (V.Y i ^ m) = 0 := by
    intro m
    induction m with
    | zero => rw [pow_zero, Centre.value_one]
    | succ m ih => rw [pow_succ, Centre.value_mul, ih, hv, add_zero]
  rw [hvN] at h1
  exact absurd h1 (by simp)

end Setting

end LimitLemma

end LargeCharacteristic

end

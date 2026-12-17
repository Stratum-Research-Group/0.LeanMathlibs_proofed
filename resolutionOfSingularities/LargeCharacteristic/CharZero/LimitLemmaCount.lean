import LargeCharacteristic.FormalInverseFunction

noncomputable section

namespace LargeCharacteristic.CharZero

open MvPowerSeries Module

variable {σ : Type*} [Fintype σ]

open Classical in

def limitLemmaCount_exps (σ : Type*) [Fintype σ] (M : ℕ) : Finset (σ →₀ ℕ) :=
  ((Finset.univ : Finset (σ → Fin M)).image fun f =>
    Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)).filter fun γ => γ.degree < M

theorem limitLemmaCount_mem_exps {M : ℕ} {γ : σ →₀ ℕ} :
    γ ∈ limitLemmaCount_exps σ M ↔ γ.degree < M := by
  classical
  unfold limitLemmaCount_exps
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rw [Finset.mem_image]
  have hle : ∀ i, γ i < M := fun i => by
    have : γ i ≤ γ.degree := by
      rw [Finsupp.degree_eq_sum]
      exact Finset.single_le_sum (fun j _ => Nat.zero_le (γ j)) (Finset.mem_univ i)
    omega
  refine ⟨fun i => ⟨γ i, hle i⟩, Finset.mem_univ _, ?_⟩
  ext i
  simp

def limitLemmaCount_trunc (R : Type*) [CommRing R] (M : ℕ) :
    MvPowerSeries σ R →ₗ[R] (limitLemmaCount_exps σ M → R) where
  toFun f γ := coeff γ.1 f
  map_add' f g := by funext γ; simp
  map_smul' c f := by funext γ; simp

@[simp]
theorem limitLemmaCount_trunc_apply (R : Type*) [CommRing R] (M : ℕ) (f : MvPowerSeries σ R)
    (γ : limitLemmaCount_exps σ M) : limitLemmaCount_trunc R M f γ = coeff γ.1 f :=
  rfl

def limitLemmaCount_lift (R : Type*) [CommRing R] (M : ℕ) :
    (limitLemmaCount_exps σ M → R) →ₗ[R] MvPowerSeries σ R where
  toFun v := ∑ γ, monomial γ.1 (v γ)
  map_add' v w := by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [smul_eq_C_mul, ← monomial_zero_eq_C, monomial_mul_monomial, zero_add]

theorem limitLemmaCount_coeff_lift (R : Type*) [CommRing R] (M : ℕ)
    (v : limitLemmaCount_exps σ M → R) (b : σ →₀ ℕ) :
    coeff b (limitLemmaCount_lift R M v) = if h : b ∈ limitLemmaCount_exps σ M then v ⟨b, h⟩ else 0 := by
  classical
  show coeff b (∑ γ, monomial γ.1 (v γ)) = _
  rw [map_sum]
  simp only [coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨b, h⟩]
    · simp
    · intro γ _ hγ
      rw [if_neg]
      intro hb
      exact hγ (Subtype.ext hb.symm)
    · simp
  · apply Finset.sum_eq_zero
    intro γ _
    rw [if_neg]
    rintro rfl
    exact h γ.2

theorem limitLemmaCount_trunc_lift (R : Type*) [CommRing R] (M : ℕ)
    (v : limitLemmaCount_exps σ M → R) : limitLemmaCount_trunc R M (limitLemmaCount_lift R M v) = v := by
  funext γ
  rw [limitLemmaCount_trunc_apply, limitLemmaCount_coeff_lift, dif_pos γ.2]

theorem limitLemmaCount_trunc_eq_zero_iff {L : Type*} [Field L] (M : ℕ) (f : MvPowerSeries σ L) :
    limitLemmaCount_trunc L M f = 0 ↔ f ∈ seriesMaximalIdeal σ L ^ M := by
  rw [← le_seriesOrder_iff_mem_pow]
  constructor
  · intro h
    apply MvPowerSeries.le_order
    intro d hd
    have hmem : d ∈ limitLemmaCount_exps σ M := limitLemmaCount_mem_exps.mpr (by exact_mod_cast hd)
    have := congrFun h ⟨d, hmem⟩
    simpa using this
  · intro h
    funext γ
    rw [limitLemmaCount_trunc_apply, Pi.zero_apply]
    apply MvPowerSeries.coeff_of_lt_order
    exact lt_of_lt_of_le (by exact_mod_cast limitLemmaCount_mem_exps.mp γ.2) h

theorem limitLemmaCount_sub_lift_mem {L : Type*} [Field L] (M : ℕ) (f : MvPowerSeries σ L) :
    f - limitLemmaCount_lift L M (limitLemmaCount_trunc L M f) ∈ seriesMaximalIdeal σ L ^ M := by
  rw [← limitLemmaCount_trunc_eq_zero_iff, map_sub, limitLemmaCount_trunc_lift, sub_self]

open Classical in

theorem limitLemmaCount_finrank_supp {L : Type*} [Field L] (M : ℕ) (P : (σ →₀ ℕ) → Prop) :
    finrank L (Submodule.span L (Set.range fun γ : {γ : limitLemmaCount_exps σ M // P γ.1} =>
      (Pi.single γ.1 1 : limitLemmaCount_exps σ M → L))) =
      Fintype.card {γ : limitLemmaCount_exps σ M // P γ.1} := by
  classical
  apply finrank_span_eq_card
  have := (Pi.basisFun L (limitLemmaCount_exps σ M)).linearIndependent.comp
    (Subtype.val : {γ : limitLemmaCount_exps σ M // P γ.1} → _) Subtype.val_injective
  simpa [Function.comp_def, Pi.basisFun_apply] using this

open Classical in

theorem limitLemmaCount_finrank {L : Type*} [Field L] (C : Centre σ L) (a : ℝ) (M : ℕ) :
    finrank L (((C.ideal a).restrictScalars L).map (limitLemmaCount_trunc L M)) =
      Fintype.card {γ : limitLemmaCount_exps σ M // a ≤ exponentWeight C.w γ.1} := by
  classical
  obtain ⟨φ, hφ⟩ := FormalInverseFunction.isStraightenable_of_isParameters C.isParameters
  set tr := limitLemmaCount_trunc (σ := σ) L M with htr
  set li := limitLemmaCount_lift (σ := σ) L M with hli
  let φbar : (limitLemmaCount_exps σ M → L) →ₗ[L] (limitLemmaCount_exps σ M → L) :=
    tr ∘ₗ φ.toLinearMap ∘ₗ li
  have hcomm : ∀ g, tr (φ g) = φbar (tr g) := by
    intro g
    have h1 := FormalInverseFunction.algEquiv_mem_pow φ (limitLemmaCount_sub_lift_mem M g)
    rw [← limitLemmaCount_trunc_eq_zero_iff, map_sub, map_sub] at h1
    exact sub_eq_zero.mp h1
  have hinj : Function.Injective φbar := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h1 : φ (li v) ∈ seriesMaximalIdeal σ L ^ M := (limitLemmaCount_trunc_eq_zero_iff M _).mp hv
    have h2 := FormalInverseFunction.algEquiv_mem_pow φ.symm h1
    rw [AlgEquiv.symm_apply_apply, ← limitLemmaCount_trunc_eq_zero_iff, hli,
      limitLemmaCount_trunc_lift] at h2
    exact h2
  set W := ((C.ideal a).restrictScalars L).map tr with hW
  have hmap : W.map φbar = Submodule.span L (Set.range fun γ : {γ : limitLemmaCount_exps σ M //
      a ≤ exponentWeight C.w γ.1} => (Pi.single γ.1 1 : limitLemmaCount_exps σ M → L)) := by
    apply le_antisymm
    · rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      rw [← hcomm]
      have hg' := (C.mem_ideal_iff hφ a g).mp hg
      have hx : tr (φ g) = ∑ γ : {γ : limitLemmaCount_exps σ M // a ≤ exponentWeight C.w γ.1},
          tr (φ g) γ.1 • (Pi.single γ.1 1 : limitLemmaCount_exps σ M → L) := by
        funext δ
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
          mul_zero]
        by_cases hδ : a ≤ exponentWeight C.w δ.1
        · rw [Finset.sum_eq_single ⟨δ, hδ⟩]
          · simp
          · intro γ _ hγ
            rw [if_neg]
            intro h
            exact hγ (Subtype.ext h.symm)
          · simp
        · have h0 : tr (φ g) δ = 0 := by
            by_contra hne
            exact hδ (hg' δ.1 hne)
          rw [h0]
          symm
          apply Finset.sum_eq_zero
          intro γ _
          rw [if_neg]
          rintro rfl
          exact hδ γ.2
      rw [hx]
      exact Submodule.sum_mem _ fun γ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨γ, rfl⟩
      refine ⟨tr (φ.symm (li (Pi.single γ.1 1))), ⟨φ.symm (li (Pi.single γ.1 1)), ?_, rfl⟩, ?_⟩
      · show _ ∈ C.ideal a
        rw [C.mem_ideal_iff hφ a, AlgEquiv.apply_symm_apply]
        intro b hb
        rw [hli, limitLemmaCount_coeff_lift] at hb
        split_ifs at hb with hbm
        · rw [Pi.single_apply] at hb
          split_ifs at hb with hbγ
          · have : b = γ.1.1 := congrArg Subtype.val hbγ
            rw [this]; exact γ.2
          · exact absurd rfl hb
        · exact absurd rfl hb
      · rw [← hcomm, AlgEquiv.apply_symm_apply, htr, hli, limitLemmaCount_trunc_lift]
  rw [← limitLemmaCount_finrank_supp (L := L) M (fun γ => a ≤ exponentWeight C.w γ), ← hmap]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective φbar hinj W))

theorem limitLemmaCount_trunc_mul (R : Type*) [CommRing R] (M : ℕ) {f f' g g' : MvPowerSeries σ R}
    (hf : limitLemmaCount_trunc R M f = limitLemmaCount_trunc R M f')
    (hg : limitLemmaCount_trunc R M g = limitLemmaCount_trunc R M g') :
    limitLemmaCount_trunc R M (f * g) = limitLemmaCount_trunc R M (f' * g') := by
  classical
  funext γ
  simp only [limitLemmaCount_trunc_apply, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have hdeg : ∀ y : σ →₀ ℕ, y ≤ γ.1 → y ∈ limitLemmaCount_exps σ M := fun y hy =>
    limitLemmaCount_mem_exps.mpr
      (lt_of_le_of_lt (Finsupp.degree_mono hy) (limitLemmaCount_mem_exps.mp γ.2))
  have h1 := congrFun hf ⟨x.1, hdeg x.1 (hx ▸ le_self_add)⟩
  have h2 := congrFun hg ⟨x.2, hdeg x.2 (hx ▸ le_add_self)⟩
  simp only [limitLemmaCount_trunc_apply] at h1 h2
  rw [h1, h2]

theorem limitLemmaCount_trunc_pow (R : Type*) [CommRing R] (M : ℕ) {f f' : MvPowerSeries σ R}
    (hf : limitLemmaCount_trunc R M f = limitLemmaCount_trunc R M f') (n : ℕ) :
    limitLemmaCount_trunc R M (f ^ n) = limitLemmaCount_trunc R M (f' ^ n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ]; exact limitLemmaCount_trunc_mul R M ih hf

theorem limitLemmaCount_trunc_prod (R : Type*) [CommRing R] (M : ℕ) {ι : Type*} (s : Finset ι)
    {f f' : ι → MvPowerSeries σ R}
    (hf : ∀ i ∈ s, limitLemmaCount_trunc R M (f i) = limitLemmaCount_trunc R M (f' i)) :
    limitLemmaCount_trunc R M (∏ i ∈ s, f i) = limitLemmaCount_trunc R M (∏ i ∈ s, f' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact limitLemmaCount_trunc_mul R M (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem limitLemmaCount_trunc_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (M : ℕ)
    (f : MvPowerSeries σ R) :
    limitLemmaCount_trunc S M (MvPowerSeries.map φ f) = fun γ => φ (limitLemmaCount_trunc R M f γ) := by
  funext γ
  simp [coeff_map]

theorem limitLemmaCount_map_lift {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (M : ℕ)
    (v : limitLemmaCount_exps σ M → R) :
    MvPowerSeries.map φ (limitLemmaCount_lift R M v) = limitLemmaCount_lift S M (fun γ => φ (v γ)) := by
  ext b
  rw [coeff_map, limitLemmaCount_coeff_lift, limitLemmaCount_coeff_lift]
  split_ifs <;> simp

theorem limitLemmaCount_pow_le_ideal {L : Type*} [Field L] (C : Centre σ L) {a : ℝ} {M : ℕ}
    (hM0 : 0 < M) (hM : ∀ i, a ≤ M * C.w i) : seriesMaximalIdeal σ L ^ M ≤ C.ideal a := by
  classical
  rcases le_or_gt a 0 with ha | ha
  · rw [C.ideal_of_nonpos ha]; exact le_top
  obtain ⟨φ, hφ⟩ := FormalInverseFunction.isStraightenable_of_isParameters C.isParameters
  intro g hg
  rw [C.mem_ideal_iff hφ a]
  intro b hb
  have hφg := FormalInverseFunction.algEquiv_mem_pow φ hg
  rw [← le_seriesOrder_iff_mem_pow] at hφg
  have hdeg : M ≤ b.degree := by
    by_contra hlt
    push_neg at hlt
    exact hb (MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hlt) hφg))
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM0
  have hw : ∀ i, a / M ≤ C.w i := fun i => by
    rw [div_le_iff₀ hMpos]; linarith [hM i]
  unfold exponentWeight
  calc a = (M : ℝ) * (a / M) := by field_simp
    _ ≤ (b.degree : ℝ) * (a / M) := by
        apply mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg) (div_nonneg ha.le hMpos.le)
    _ = ∑ s, (b s : ℝ) * (a / M) := by
        rw [Finsupp.degree_eq_sum, Nat.cast_sum, Finset.sum_mul]
    _ ≤ ∑ s, (b s : ℝ) * C.w s :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hw s) (Nat.cast_nonneg _)

end LargeCharacteristic.CharZero

end

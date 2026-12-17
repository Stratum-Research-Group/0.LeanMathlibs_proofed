import LargeCharacteristic.CharZero.LimitLemmaCount

noncomputable section

universe v

namespace LargeCharacteristic.CharZero

open MvPowerSeries

def limitLemmaSystem_ideal {n : ℕ} {L : Type*} [Field L] (T : Fin n → MvPowerSeries (Fin n) L)
    (G : Finset (Fin n →₀ ℕ)) (N : ℕ) : Ideal (MvPowerSeries (Fin n) L) :=
  Ideal.span ((fun γ : Fin n →₀ ℕ => ∏ i, T i ^ γ i) '' (G : Set (Fin n →₀ ℕ))) ⊔
    seriesMaximalIdeal (Fin n) L ^ N

def limitLemmaSystem_conditions {n : ℕ} {D R ι : Type} (M M₂ : ℕ)
    (u : R → limitLemmaCount_exps (Fin n) M → MvPolynomial D ℤ) (G : ι → Finset (Fin n →₀ ℕ))
    (A : ι → Set R) (B : Fin n → Set R) {L : Type*} [Field L] (ρ : MvPolynomial D ℤ →+* L)
    (T : Fin n → MvPowerSeries (Fin n) L) : Prop :=
  IsParameters T ∧
    (∀ j, ∀ l ∈ A j, limitLemmaCount_lift L M (fun γ => ρ (u l γ)) ∈ limitLemmaSystem_ideal T (G j) M₂) ∧
    (∀ j, seriesMaximalIdeal (Fin n) L ^ M ≤ limitLemmaSystem_ideal T (G j) M₂) ∧
    (∀ i, limitLemmaCount_trunc L M (T i) ∈
      Submodule.span L ((fun l γ => ρ (u l γ)) '' B i))

def limitLemmaSystem_comb {n : ℕ} {S : Type*} [CommRing S] (N : ℕ)
    (t : Fin n → MvPowerSeries (Fin n) S) (G : Finset (Fin n →₀ ℕ))
    (q : G → limitLemmaCount_exps (Fin n) N → S) : MvPowerSeries (Fin n) S :=
  ∑ γ : G, limitLemmaCount_lift S N (q γ) * ∏ i, t i ^ (γ : Fin n →₀ ℕ) i

theorem limitLemmaSystem_map_comb {n : ℕ} {S S' : Type*} [CommRing S] [CommRing S']
    (φ : S →+* S') (N : ℕ) (t : Fin n → MvPowerSeries (Fin n) S) (G : Finset (Fin n →₀ ℕ))
    (q : G → limitLemmaCount_exps (Fin n) N → S) :
    MvPowerSeries.map φ (limitLemmaSystem_comb N t G q) =
      limitLemmaSystem_comb N (fun i => MvPowerSeries.map φ (t i)) G (fun γ δ => φ (q γ δ)) := by
  unfold limitLemmaSystem_comb
  simp only [map_sum, map_mul, map_prod, map_pow, limitLemmaCount_map_lift]

theorem limitLemmaSystem_trunc_comb {n : ℕ} {S : Type*} [CommRing S] (N : ℕ)
    {t t' : Fin n → MvPowerSeries (Fin n) S}
    (h : ∀ i, limitLemmaCount_trunc S N (t i) = limitLemmaCount_trunc S N (t' i))
    (G : Finset (Fin n →₀ ℕ)) (q : G → limitLemmaCount_exps (Fin n) N → S) :
    limitLemmaCount_trunc S N (limitLemmaSystem_comb N t G q) =
      limitLemmaCount_trunc S N (limitLemmaSystem_comb N t' G q) := by
  unfold limitLemmaSystem_comb
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  exact limitLemmaCount_trunc_mul S N rfl
    (limitLemmaCount_trunc_prod S N _ fun i _ => limitLemmaCount_trunc_pow S N (h i) _)

theorem limitLemmaSystem_mem_ideal_iff {n : ℕ} {L : Type*} [Field L]
    (T : Fin n → MvPowerSeries (Fin n) L) (G : Finset (Fin n →₀ ℕ)) (N : ℕ)
    (f : MvPowerSeries (Fin n) L) :
    f ∈ limitLemmaSystem_ideal T G N ↔
      ∃ q : G → limitLemmaCount_exps (Fin n) N → L,
        limitLemmaCount_trunc L N (f - limitLemmaSystem_comb N T G q) = 0 := by
  constructor
  · intro hf
    obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.mp hf
    obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun _).mp hy
    refine ⟨fun γ => limitLemmaCount_trunc L N (c γ), ?_⟩
    have hy' : limitLemmaCount_trunc L N
        (limitLemmaSystem_comb N T G fun γ => limitLemmaCount_trunc L N (c γ)) =
        limitLemmaCount_trunc L N y := by
      rw [← hc]
      unfold limitLemmaSystem_comb
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      have := limitLemmaCount_trunc_mul L N
        (f := limitLemmaCount_lift L N (limitLemmaCount_trunc L N (c γ))) (f' := c γ)
        (g := ∏ i, T i ^ (γ : Fin n →₀ ℕ) i) (g' := ∏ i, T i ^ (γ : Fin n →₀ ℕ) i)
        (limitLemmaCount_trunc_lift L N _) rfl
      rw [this, smul_eq_mul]
    rw [map_sub, hy', map_add, add_sub_cancel_left, limitLemmaCount_trunc_eq_zero_iff]
    exact hw
  · rintro ⟨q, hq⟩
    rw [limitLemmaCount_trunc_eq_zero_iff] at hq
    have hf : f = limitLemmaSystem_comb N T G q + (f - limitLemmaSystem_comb N T G q) := by ring
    rw [hf]
    refine Submodule.add_mem_sup ?_ hq
    unfold limitLemmaSystem_comb
    exact Ideal.sum_mem _ fun γ _ =>
      Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨(γ : Fin n →₀ ℕ), γ.2, rfl⟩)

theorem limitLemmaSystem_ideal_congr {n : ℕ} {L : Type*} [Field L]
    {T T' : Fin n → MvPowerSeries (Fin n) L} (N : ℕ)
    (h : ∀ i, limitLemmaCount_trunc L N (T i) = limitLemmaCount_trunc L N (T' i))
    (G : Finset (Fin n →₀ ℕ)) :
    limitLemmaSystem_ideal T G N = limitLemmaSystem_ideal T' G N := by
  ext f
  rw [limitLemmaSystem_mem_ideal_iff, limitLemmaSystem_mem_ideal_iff]
  refine exists_congr fun q => ?_
  rw [map_sub, map_sub, limitLemmaSystem_trunc_comb N h]

theorem limitLemmaSystem_coeff_lift_trunc {n : ℕ} {S : Type*} [CommRing S] (N : ℕ)
    (g : MvPowerSeries (Fin n) S) {b : Fin n →₀ ℕ} (hb : b.degree < N) :
    coeff b (limitLemmaCount_lift S N (limitLemmaCount_trunc S N g)) = coeff b g := by
  rw [limitLemmaCount_coeff_lift, dif_pos (limitLemmaCount_mem_exps.mpr hb),
    limitLemmaCount_trunc_apply]

theorem limitLemmaSystem_isParameters_iff {n : ℕ} {L : Type*} [Field L]
    (T : Fin n → MvPowerSeries (Fin n) L) :
    IsParameters T ↔ (∀ i, coeff 0 (T i) = 0) ∧
      IsUnit (Matrix.of fun i t => coeff (Finsupp.single t 1) (T i)).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_rows_iff_isUnit]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i => mem_seriesMaximalIdeal.mp (h1 i), h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i => mem_seriesMaximalIdeal.mpr (h1 i), h2⟩

theorem limitLemmaSystem_pow_le_iff {n : ℕ} {L : Type*} [Field L] {M N : ℕ}
    {I : Ideal (MvPowerSeries (Fin n) L)} (hI : seriesMaximalIdeal (Fin n) L ^ N ≤ I) :
    seriesMaximalIdeal (Fin n) L ^ M ≤ I ↔
      ∀ δ : limitLemmaCount_exps (Fin n) N, M ≤ δ.1.degree → monomial δ.1 (1 : L) ∈ I := by
  classical
  constructor
  · intro h δ hδ
    apply h
    rw [← le_seriesOrder_iff_mem_pow]
    apply MvPowerSeries.le_order
    intro d hd
    rw [coeff_monomial, if_neg]
    rintro rfl
    have : δ.1.degree < M := by exact_mod_cast hd
    omega
  · intro h g hg
    have h1 := hI (limitLemmaCount_sub_lift_mem N g)
    have h2 : limitLemmaCount_lift L N (limitLemmaCount_trunc L N g) ∈ I := by
      show ∑ γ, monomial γ.1 (limitLemmaCount_trunc L N g γ) ∈ I
      refine Ideal.sum_mem _ fun γ _ => ?_
      by_cases hγ : M ≤ γ.1.degree
      · have he : monomial γ.1 (limitLemmaCount_trunc L N g γ) =
            monomial 0 (limitLemmaCount_trunc L N g γ) * monomial γ.1 1 := by
          rw [monomial_mul_monomial, zero_add, mul_one]
        rw [he]
        exact Ideal.mul_mem_left _ _ (h γ hγ)
      · have h0 : limitLemmaCount_trunc L N g γ = 0 := by
          rw [limitLemmaCount_trunc_apply]
          apply MvPowerSeries.coeff_of_lt_order
          rw [← le_seriesOrder_iff_mem_pow] at hg
          exact lt_of_lt_of_le (by exact_mod_cast not_le.mp hγ) hg
        rw [h0, map_zero]
        exact I.zero_mem
    have h3 := I.add_mem h2 h1
    have he : limitLemmaCount_lift L N (limitLemmaCount_trunc L N g) +
        (g - limitLemmaCount_lift L N (limitLemmaCount_trunc L N g)) = g := by ring
    rwa [he] at h3

theorem limitLemmaSystem_mem_span_iff {L : Type*} [Field L] {R κ : Type} [Fintype R] (B : Set R)
    (v : R → κ → L) (w : κ → L) :
    w ∈ Submodule.span L (v '' B) ↔
      ∃ s : R → L, (∀ l ∉ B, s l = 0) ∧ w = fun γ => ∑ l, s l * v l γ := by
  classical
  constructor
  · intro h
    obtain ⟨c, hc, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination L).mp h
    refine ⟨fun l => c l, fun l hl => (Finsupp.mem_supported' L c).mp hc l hl, ?_⟩
    funext γ
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype c (fun i a => a • v i) (fun i => zero_smul L (v i))]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  · rintro ⟨s, hs, rfl⟩
    have he : (fun γ => ∑ l, s l * v l γ) = ∑ l, s l • v l := by
      funext γ
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [he]
    refine Submodule.sum_mem _ fun l _ => ?_
    by_cases hl : l ∈ B
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, hl, rfl⟩)
    · rw [hs l hl, zero_smul]
      exact Submodule.zero_mem _

theorem limitLemmaSystem_pow_le_ideal {n : ℕ} {L : Type*} [Field L]
    (T : Fin n → MvPowerSeries (Fin n) L) (G : Finset (Fin n →₀ ℕ)) (N : ℕ) :
    seriesMaximalIdeal (Fin n) L ^ N ≤ limitLemmaSystem_ideal T G N :=
  le_sup_right

abbrev limitLemmaSystem_V (n : ℕ) (R ι : Type) (G : ι → Finset (Fin n →₀ ℕ)) (N : ℕ) : Type :=
  (Fin n × limitLemmaCount_exps (Fin n) N) ⊕
    ((Σ j : ι, R × {γ // γ ∈ G j} × limitLemmaCount_exps (Fin n) N) ⊕
      ((Σ j : ι, limitLemmaCount_exps (Fin n) N × {γ // γ ∈ G j} × limitLemmaCount_exps (Fin n) N) ⊕
        ((Fin n × R) ⊕ Unit)))

def limitLemmaSystem_gen (n : ℕ) (R ι : Type) (G : ι → Finset (Fin n →₀ ℕ)) (N : ℕ) (D : Type)
    (i : Fin n) :
    MvPowerSeries (Fin n) (MvPolynomial (limitLemmaSystem_V n R ι G N) (MvPolynomial D ℤ)) :=
  limitLemmaCount_lift _ N fun δ => MvPolynomial.X (Sum.inl (i, δ))

def limitLemmaSystem_E {n : ℕ} {D R ι : Type} [Fintype R] (M N : ℕ)
    (u : R → limitLemmaCount_exps (Fin n) M → MvPolynomial D ℤ) (G : ι → Finset (Fin n →₀ ℕ))
    (A : ι → Set R) (B : Fin n → Set R) :
    Set (MvPolynomial (limitLemmaSystem_V n R ι G N) (MvPolynomial D ℤ)) :=
  {e | (∃ i, e = coeff 0 (limitLemmaSystem_gen n R ι G N D i)) ∨
    e = MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) *
      (Matrix.of fun i t => coeff (Finsupp.single t 1) (limitLemmaSystem_gen n R ι G N D i)).det - 1 ∨
    (∃ j, ∃ l ∈ A j, ∃ δ : limitLemmaCount_exps (Fin n) N,
      e = coeff δ.1 (limitLemmaCount_lift _ M (fun γ => MvPolynomial.C (u l γ)) -
        limitLemmaSystem_comb N (limitLemmaSystem_gen n R ι G N D) (G j)
          fun γ δ' => MvPolynomial.X (Sum.inr (Sum.inl ⟨j, l, γ, δ'⟩)))) ∨
    (∃ j, ∃ δ₁ : limitLemmaCount_exps (Fin n) N, M ≤ δ₁.1.degree ∧
      ∃ δ : limitLemmaCount_exps (Fin n) N,
      e = coeff δ.1 (monomial δ₁.1 1 -
        limitLemmaSystem_comb N (limitLemmaSystem_gen n R ι G N D) (G j)
          fun γ δ' => MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl ⟨j, δ₁, γ, δ'⟩))))) ∨
    (∃ i, ∃ δ : limitLemmaCount_exps (Fin n) M,
      e = coeff δ.1 (limitLemmaSystem_gen n R ι G N D i - limitLemmaCount_lift _ M fun γ =>
        ∑ l, MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, l))))) *
          MvPolynomial.C (u l γ))) ∨
    (∃ i, ∃ l ∉ B i, e = MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, l))))))}

theorem limitLemmaSystem_map_gen {n : ℕ} {D R ι : Type} {G : ι → Finset (Fin n →₀ ℕ)} {N : ℕ}
    {L : Type*} [CommRing L] (ρ : MvPolynomial D ℤ →+* L)
    (z : limitLemmaSystem_V n R ι G N → L) (i : Fin n) :
    MvPowerSeries.map (MvPolynomial.eval₂Hom ρ z) (limitLemmaSystem_gen n R ι G N D i) =
      limitLemmaCount_lift L N fun δ => z (Sum.inl (i, δ)) := by
  rw [limitLemmaSystem_gen, limitLemmaCount_map_lift]
  simp only [MvPolynomial.eval₂Hom_X']

theorem limitLemmaSystem_conditions_lift_trunc {n : ℕ} {D R ι : Type} {M N : ℕ} (hMN : M ≤ N)
    (hN : 2 ≤ N) {u : R → limitLemmaCount_exps (Fin n) M → MvPolynomial D ℤ}
    {G : ι → Finset (Fin n →₀ ℕ)} {A : ι → Set R} {B : Fin n → Set R} {L : Type*} [Field L]
    (ρ : MvPolynomial D ℤ →+* L) {T : Fin n → MvPowerSeries (Fin n) L}
    (h : limitLemmaSystem_conditions M N u G A B ρ T) :
    limitLemmaSystem_conditions M N u G A B ρ
      (fun i => limitLemmaCount_lift L N (limitLemmaCount_trunc L N (T i))) := by
  obtain ⟨hP, hB, hC, hD⟩ := h
  have htr : ∀ i, limitLemmaCount_trunc L N
      ((fun i => limitLemmaCount_lift L N (limitLemmaCount_trunc L N (T i))) i) =
      limitLemmaCount_trunc L N (T i) := fun i => limitLemmaCount_trunc_lift L N _
  have hid : ∀ G', limitLemmaSystem_ideal
      (fun i => limitLemmaCount_lift L N (limitLemmaCount_trunc L N (T i))) G' N =
      limitLemmaSystem_ideal T G' N := fun G' => limitLemmaSystem_ideal_congr N htr G'
  refine ⟨?_, fun j l hl => ?_, fun j => ?_, fun i => ?_⟩
  · rw [limitLemmaSystem_isParameters_iff] at hP ⊢
    obtain ⟨h0, hd⟩ := hP
    refine ⟨fun i => ?_, ?_⟩
    · rw [limitLemmaSystem_coeff_lift_trunc N _ (by simp; omega)]
      exact h0 i
    · convert hd using 2
      ext i t
      exact limitLemmaSystem_coeff_lift_trunc N _ (by simp [Finsupp.degree_single]; omega)
  · rw [hid]
    exact hB j l hl
  · rw [hid]
    exact hC j
  · have he : limitLemmaCount_trunc L M
        (limitLemmaCount_lift L N (limitLemmaCount_trunc L N (T i))) =
        limitLemmaCount_trunc L M (T i) := by
      funext δ
      exact limitLemmaSystem_coeff_lift_trunc N _
        (lt_of_lt_of_le (limitLemmaCount_mem_exps.mp δ.2) hMN)
    rw [he]
    exact hD i

theorem limitLemmaSystem_conditions_of_zero {n : ℕ} {D R ι : Type} [Fintype R] {M N : ℕ}
    {u : R → limitLemmaCount_exps (Fin n) M → MvPolynomial D ℤ}
    {G : ι → Finset (Fin n →₀ ℕ)} {A : ι → Set R} {B : Fin n → Set R} {L : Type*} [Field L]
    (ρ : MvPolynomial D ℤ →+* L) (z : limitLemmaSystem_V n R ι G N → L)
    (hz : ∀ e ∈ limitLemmaSystem_E M N u G A B, MvPolynomial.eval₂ ρ z e = 0) :
    limitLemmaSystem_conditions M N u G A B ρ
      (fun i => limitLemmaCount_lift L N fun δ => z (Sum.inl (i, δ))) := by
  classical
  have hgen := limitLemmaSystem_map_gen (D := D) (G := G) ρ z
  have hz' : ∀ e ∈ limitLemmaSystem_E M N u G A B, MvPolynomial.eval₂Hom ρ z e = 0 := hz
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [limitLemmaSystem_isParameters_iff]
    refine ⟨fun i => ?_, ?_⟩
    · have := hz' _ (Or.inl ⟨i, rfl⟩)
      rwa [← coeff_map, hgen] at this
    · have := hz' _ (Or.inr (Or.inl rfl))
      rw [map_sub, map_mul, map_one, MvPolynomial.eval₂Hom_X', RingHom.map_det, sub_eq_zero] at this
      have hm : (MvPolynomial.eval₂Hom ρ z).mapMatrix
          (Matrix.of fun i t => coeff (Finsupp.single t 1) (limitLemmaSystem_gen n R ι G N D i)) =
          Matrix.of fun i t => coeff (Finsupp.single t 1)
            (limitLemmaCount_lift L N fun δ => z (Sum.inl (i, δ))) := by
        ext i t
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
        rw [← coeff_map, hgen]
      rw [hm] at this
      exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one this)
  · intro j l hl
    rw [limitLemmaSystem_mem_ideal_iff]
    refine ⟨fun γ δ => z (Sum.inr (Sum.inl ⟨j, l, γ, δ⟩)), ?_⟩
    funext δ
    have := hz' _ (Or.inr (Or.inr (Or.inl ⟨j, l, hl, δ, rfl⟩)))
    rw [← coeff_map, map_sub, limitLemmaSystem_map_comb, limitLemmaCount_map_lift] at this
    simp only [hgen, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X'] at this
    exact this
  · intro j
    rw [limitLemmaSystem_pow_le_iff (limitLemmaSystem_pow_le_ideal _ _ _)]
    intro δ₁ hd
    rw [limitLemmaSystem_mem_ideal_iff]
    refine ⟨fun γ δ => z (Sum.inr (Sum.inr (Sum.inl ⟨j, δ₁, γ, δ⟩))), ?_⟩
    funext δ
    have := hz' _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, δ₁, hd, δ, rfl⟩))))
    rw [← coeff_map, map_sub, limitLemmaSystem_map_comb, map_monomial, map_one] at this
    simp only [hgen, MvPolynomial.eval₂Hom_X'] at this
    exact this
  · intro i
    rw [limitLemmaSystem_mem_span_iff]
    refine ⟨fun l => z (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, l))))), fun l hl => ?_, ?_⟩
    · have := hz' _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, l, hl, rfl⟩)))))
      rwa [MvPolynomial.eval₂Hom_X'] at this
    · funext δ
      have := hz' _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, δ, rfl⟩)))))
      rw [← coeff_map, map_sub, limitLemmaCount_map_lift, hgen] at this
      simp only [map_sum, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C] at this
      rw [map_sub, limitLemmaCount_coeff_lift L M, dif_pos δ.2, sub_eq_zero] at this
      exact this

theorem limitLemmaSystem_zero_of_conditions {n : ℕ} {D R ι : Type} [Fintype R] {M N : ℕ}
    {u : R → limitLemmaCount_exps (Fin n) M → MvPolynomial D ℤ}
    {G : ι → Finset (Fin n →₀ ℕ)} {A : ι → Set R} {B : Fin n → Set R} {L : Type*} [Field L]
    (ρ : MvPolynomial D ℤ →+* L) (tv : Fin n → limitLemmaCount_exps (Fin n) N → L)
    (h : limitLemmaSystem_conditions M N u G A B ρ (fun i => limitLemmaCount_lift L N (tv i))) :
    ∃ z : limitLemmaSystem_V n R ι G N → L,
      ∀ e ∈ limitLemmaSystem_E M N u G A B, MvPolynomial.eval₂ ρ z e = 0 := by
  classical
  obtain ⟨hP, hB, hC, hD⟩ := h
  rw [limitLemmaSystem_isParameters_iff] at hP
  obtain ⟨h0, hdet⟩ := hP
  have hB' : ∀ j l, ∃ q : G j → limitLemmaCount_exps (Fin n) N → L, l ∈ A j →
      limitLemmaCount_trunc L N (limitLemmaCount_lift L M (fun γ => ρ (u l γ)) -
        limitLemmaSystem_comb N (fun i => limitLemmaCount_lift L N (tv i)) (G j) q) = 0 := by
    intro j l
    by_cases hl : l ∈ A j
    · obtain ⟨q, hq⟩ := (limitLemmaSystem_mem_ideal_iff _ _ _ _).mp (hB j l hl)
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h => absurd h hl⟩
  choose qB hqB using hB'
  have hC' : ∀ j (δ₁ : limitLemmaCount_exps (Fin n) N),
      ∃ r : G j → limitLemmaCount_exps (Fin n) N → L, M ≤ δ₁.1.degree →
      limitLemmaCount_trunc L N (monomial δ₁.1 1 -
        limitLemmaSystem_comb N (fun i => limitLemmaCount_lift L N (tv i)) (G j) r) = 0 := by
    intro j δ₁
    by_cases hd : M ≤ δ₁.1.degree
    · obtain ⟨r, hr⟩ := (limitLemmaSystem_mem_ideal_iff _ _ _ _).mp
        ((limitLemmaSystem_pow_le_iff (limitLemmaSystem_pow_le_ideal _ _ _)).mp (hC j) δ₁ hd)
      exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun h => absurd h hd⟩
  choose rC hrC using hC'
  have hD' : ∀ i, ∃ s : R → L, (∀ l ∉ B i, s l = 0) ∧
      limitLemmaCount_trunc L M (limitLemmaCount_lift L N (tv i)) =
        fun γ => ∑ l, s l * ρ (u l γ) :=
    fun i => (limitLemmaSystem_mem_span_iff _ _ _).mp (hD i)
  choose sD hsD using hD'
  set d := (Matrix.of fun i t => coeff (Finsupp.single t 1)
    (limitLemmaCount_lift L N (tv i))).det with hd
  obtain ⟨z, hz1, hz2, hz3, hz4, hz5⟩ : ∃ z : limitLemmaSystem_V n R ι G N → L,
      (∀ i δ, z (Sum.inl (i, δ)) = tv i δ) ∧
      (∀ j l γ δ, z (Sum.inr (Sum.inl ⟨j, l, γ, δ⟩)) = qB j l γ δ) ∧
      (∀ j δ₁ γ δ, z (Sum.inr (Sum.inr (Sum.inl ⟨j, δ₁, γ, δ⟩))) = rC j δ₁ γ δ) ∧
      (∀ i l, z (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, l))))) = sD i l) ∧
      z (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) = d⁻¹ :=
    ⟨Sum.elim (fun p => tv p.1 p.2) (Sum.elim (fun p => qB p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Sum.elim (fun p => rC p.1 p.2.1 p.2.2.1 p.2.2.2)
        (Sum.elim (fun p => sD p.1 p.2) fun _ => d⁻¹))),
      fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, rfl⟩
  have hgen : ∀ i, MvPowerSeries.map (MvPolynomial.eval₂Hom ρ z)
      (limitLemmaSystem_gen n R ι G N D i) = limitLemmaCount_lift L N (tv i) := by
    intro i
    rw [limitLemmaSystem_map_gen]
    simp only [hz1]
  refine ⟨z, fun e he => ?_⟩
  change MvPolynomial.eval₂Hom ρ z e = 0
  rcases he with ⟨i, rfl⟩ | rfl | ⟨j, l, hl, δ, rfl⟩ | ⟨j, δ₁, hd₁, δ, rfl⟩ | ⟨i, δ, rfl⟩ |
    ⟨i, l, hl, rfl⟩
  · rw [← coeff_map, hgen]
    exact h0 i
  · rw [map_sub, map_mul, map_one, MvPolynomial.eval₂Hom_X', hz5, RingHom.map_det]
    have hm : (MvPolynomial.eval₂Hom ρ z).mapMatrix
        (Matrix.of fun i t => coeff (Finsupp.single t 1) (limitLemmaSystem_gen n R ι G N D i)) =
        Matrix.of fun i t => coeff (Finsupp.single t 1) (limitLemmaCount_lift L N (tv i)) := by
      ext i t
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
      rw [← coeff_map, hgen]
    rw [hm, ← hd, inv_mul_cancel₀ (isUnit_iff_ne_zero.mp hdet), sub_self]
  · rw [← coeff_map, map_sub, limitLemmaSystem_map_comb, limitLemmaCount_map_lift]
    simp only [hgen, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', hz2]
    exact congrFun (hqB j l hl) δ
  · rw [← coeff_map, map_sub, limitLemmaSystem_map_comb, map_monomial, map_one]
    simp only [hgen, MvPolynomial.eval₂Hom_X', hz3]
    exact congrFun (hrC j δ₁ hd₁) δ
  · rw [← coeff_map, map_sub, limitLemmaCount_map_lift, hgen]
    simp only [map_sum, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, hz4]
    rw [map_sub, limitLemmaCount_coeff_lift L M, dif_pos δ.2, sub_eq_zero]
    exact congrFun (hsD i).2 δ
  · rw [MvPolynomial.eval₂Hom_X', hz4]
    exact (hsD i).1 l hl

theorem limitLemmaSystem_exists {n : ℕ} {D R ι : Type} [Finite R] [Finite ι] (M M₂ : ℕ)
    (hM : 0 < M) (hMM : M ≤ M₂) (hM₂ : 2 ≤ M₂)
    (u : R → limitLemmaCount_exps (Fin n) M → MvPolynomial D ℤ) (G : ι → Finset (Fin n →₀ ℕ))
    (A : ι → Set R) (B : Fin n → Set R) :
    ∃ (V : Type) (_ : Finite V) (E : Set (MvPolynomial V (MvPolynomial D ℤ))),
      ∀ (L : Type v) [Field L] (ρ : MvPolynomial D ℤ →+* L),
        (∃ z : V → L, ∀ e ∈ E, MvPolynomial.eval₂ ρ z e = 0) ↔
          ∃ T : Fin n → MvPowerSeries (Fin n) L, limitLemmaSystem_conditions M M₂ u G A B ρ T := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  refine ⟨limitLemmaSystem_V n R ι G M₂, inferInstance, limitLemmaSystem_E M M₂ u G A B, ?_⟩
  intro L _ ρ
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨_, limitLemmaSystem_conditions_of_zero ρ z hz⟩
  · rintro ⟨T, hT⟩
    exact limitLemmaSystem_zero_of_conditions ρ _
      (limitLemmaSystem_conditions_lift_trunc hMM hM₂ ρ hT)

end LargeCharacteristic.CharZero

end

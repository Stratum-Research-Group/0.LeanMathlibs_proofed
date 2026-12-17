import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation

open NNReal MvPowerSeries

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem untiltNorm_zero {V : PerfectCompleteValuation p O} (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) :
    untiltNorm V ξ 0 = 0 := by
  obtain ⟨-, -, -, -, hz, -⟩ := hN ξ hξ
  exact (hz 0).2 (Ideal.zero_mem _)

theorem untiltNorm_mul {V : PerfectCompleteValuation p O} (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    (x y : WittVector p O) : untiltNorm V ξ (x * y) = untiltNorm V ξ x * untiltNorm V ξ y :=
  (hN ξ hξ).2.1 x y

theorem untiltNorm_add_le_max {V : PerfectCompleteValuation p O} (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    (x y : WittVector p O) : untiltNorm V ξ (x + y) ≤ max (untiltNorm V ξ x) (untiltNorm V ξ y) :=
  (hN ξ hξ).2.2.1 x y

theorem untiltNorm_le_one {V : PerfectCompleteValuation p O} (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    (x : WittVector p O) : untiltNorm V ξ x ≤ 1 :=
  (hN ξ hξ).2.2.2.2.2.1 x

theorem untiltNorm_teichmuller {V : PerfectCompleteValuation p O} (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    (c : O) : untiltNorm V ξ (WittVector.teichmuller p c) = V.v c :=
  (hN ξ hξ).1 c

theorem untiltNorm_eq_zero_iff {V : PerfectCompleteValuation p O} (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    (x : WittVector p O) : untiltNorm V ξ x = 0 ↔ x ∈ Ideal.span {ξ} :=
  (hN ξ hξ).2.2.2.2.1 x

theorem untiltNorm_eq_of_sub_mem_span {V : PerfectCompleteValuation p O} (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    {x y : WittVector p O} (h : x - y ∈ Ideal.span {ξ}) : untiltNorm V ξ x = untiltNorm V ξ y :=
  (hN ξ hξ).2.2.2.2.2.2.1 x y h

theorem untiltNorm_one {V : PerfectCompleteValuation p O} (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) :
    untiltNorm V ξ 1 = 1 :=
  (hN ξ hξ).2.2.2.2.2.2.2.2.2.1 1 isUnit_one

theorem untiltNorm_of_isUnit {V : PerfectCompleteValuation p O} (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    {x : WittVector p O} (hx : IsUnit x) : untiltNorm V ξ x = 1 :=
  (hN ξ hξ).2.2.2.2.2.2.2.2.2.1 x hx

theorem untiltNorm_pow {V : PerfectCompleteValuation p O} (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    (x : WittVector p O) (k : ℕ) : untiltNorm V ξ (x ^ k) = untiltNorm V ξ x ^ k := by
  induction k with
  | zero => simp [untiltNorm_one hN hξ]
  | succ k ih => rw [pow_succ, untiltNorm_mul hN hξ, ih, pow_succ]

theorem untiltNorm_neg {V : PerfectCompleteValuation p O} (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    (x : WittVector p O) : untiltNorm V ξ (-x) = untiltNorm V ξ x := by
  rw [neg_eq_neg_one_mul, untiltNorm_mul hN hξ, untiltNorm_of_isUnit hN hξ isUnit_one.neg, one_mul]

theorem untiltNorm_sub_le_max {V : PerfectCompleteValuation p O} (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    (x y : WittVector p O) : untiltNorm V ξ (x - y) ≤ max (untiltNorm V ξ x) (untiltNorm V ξ y) := by
  rw [sub_eq_add_neg, ← untiltNorm_neg hN hξ y]
  exact untiltNorm_add_le_max hN hξ _ _

theorem untiltNorm_sub_comm {V : PerfectCompleteValuation p O} (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    (x y : WittVector p O) : untiltNorm V ξ (x - y) = untiltNorm V ξ (y - x) := by
  rw [← untiltNorm_neg hN hξ, neg_sub]

theorem untiltNorm_sum_le {V : PerfectCompleteValuation p O} (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    {ι : Type*} (s : Finset ι) (x : ι → WittVector p O) (B : ℝ≥0)
    (hx : ∀ i ∈ s, untiltNorm V ξ (x i) ≤ B) : untiltNorm V ξ (∑ i ∈ s, x i) ≤ B := by
  refine Finset.sum_induction x (fun y => untiltNorm V ξ y ≤ B) (fun y z hy hz => ?_) ?_ hx
  · exact (untiltNorm_add_le_max hN hξ y z).trans (max_le hy hz)
  · show untiltNorm V ξ 0 ≤ B
    rw [untiltNorm_zero hN hξ]
    exact zero_le

theorem untiltNorm_add_le {V : PerfectCompleteValuation p O} (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    {x y : WittVector p O} {B : ℝ≥0} (hx : untiltNorm V ξ x ≤ B) (hy : untiltNorm V ξ y ≤ B) :
    untiltNorm V ξ (x + y) ≤ B :=
  (untiltNorm_add_le_max hN hξ x y).trans (max_le hx hy)

theorem untiltNorm_sub_le {V : PerfectCompleteValuation p O} (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    {x y : WittVector p O} {B : ℝ≥0} (hx : untiltNorm V ξ x ≤ B) (hy : untiltNorm V ξ y ≤ B) :
    untiltNorm V ξ (x - y) ≤ B :=
  (untiltNorm_sub_le_max hN hξ x y).trans (max_le hx hy)

theorem untiltNorm_mul_le {V : PerfectCompleteValuation p O} (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    {x y : WittVector p O} {a b : ℝ≥0} (hx : untiltNorm V ξ x ≤ a) (hy : untiltNorm V ξ y ≤ b) :
    untiltNorm V ξ (x * y) ≤ a * b := by
  rw [untiltNorm_mul hN hξ]
  exact mul_le_mul' hx hy

theorem le_of_forall_le_max_pow {x a t : ℝ≥0} (ht : t < 1) (h : ∀ K : ℕ, x ≤ max a (t ^ (K + 1))) :
    x ≤ a := by
  by_contra hlt
  push Not at hlt
  obtain ⟨K, hK⟩ := NNReal.exists_pow_lt_of_lt_one (lt_of_le_of_lt zero_le hlt) ht
  have := h K
  rcases le_max_iff.1 this with h1 | h1
  · exact absurd h1 (not_le.2 hlt)
  · exact absurd (h1.trans (pow_le_pow_of_le_one zero_le ht.le (Nat.le_succ K))) (not_le.2 hK)

theorem map_C {n : ℕ} (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (c : WittVector p O) : ψ (C c) = c := by
  rw [MvPowerSeries.c_eq_algebraMap, AlgHom.commutes]; rfl

theorem exists_eq_sum_X_pow_mul_of_coeff_eq_zero {R : Type*} [CommRing R] {n : ℕ} (g : MvPowerSeries (Fin n) R) (N : ℕ)
    (hg : ∀ m : Fin n →₀ ℕ, (∀ i, m i ≤ N) → coeff m g = 0) :
    ∃ q : Fin n → MvPowerSeries (Fin n) R,
      g = ∑ i, (X i : MvPowerSeries (Fin n) R) ^ (N + 1) * q i := by
  classical
  let P : Fin n → MvPowerSeries (Fin n) R := fun i m =>
    if N < m i ∧ ∀ j < i, m j ≤ N then coeff m g else 0
  have hP : ∀ i m, coeff m (P i) =
      if N < m i ∧ ∀ j < i, m j ≤ N then coeff m g else 0 := fun _ _ => rfl
  have hdvd : ∀ i, (X i : MvPowerSeries (Fin n) R) ^ (N + 1) ∣ P i := by
    intro i
    rw [X_pow_dvd_iff]
    intro m hm
    rw [hP, if_neg]
    rintro ⟨h1, -⟩
    omega
  choose q hq using hdvd
  refine ⟨q, ?_⟩
  rw [← Finset.sum_congr rfl (fun i _ => hq i)]
  ext m
  rw [show (coeff m) (Finset.univ.sum P) = ∑ i, coeff m (P i) from map_sum _ _ _]
  by_cases hall : ∀ i, m i ≤ N
  · rw [hg m hall, Finset.sum_eq_zero]
    intro i _
    rw [hP, if_neg]
    rintro ⟨h1, -⟩
    exact absurd (hall i) (by omega)
  · push Not at hall
    obtain ⟨i0, hi0, hmin⟩ := WellFounded.has_min wellFounded_lt {i | N < m i} hall
    have hmin' : ∀ j < i0, m j ≤ N := fun j hj => by
      by_contra h
      exact hmin j (by simp only [Set.mem_ofPred_eq]; omega) hj
    rw [Finset.sum_eq_single i0]
    · rw [hP, if_pos ⟨hi0, hmin'⟩]
    · intro j _ hj
      rw [hP, if_neg]
      rintro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne hj with h | h
      · exact hmin j h1 h
      · have := h2 i0 h
        simp only [Set.mem_ofPred_eq] at hi0
        omega
    · intro h
      exact absurd (Finset.mem_univ i0) h

theorem exists_eq_mvPolynomial_add_sum_X_pow_mul {n : ℕ} (f : MvPowerSeries (Fin n) (WittVector p O)) (N : ℕ) :
    ∃ (P : MvPolynomial (Fin n) (WittVector p O))
      (q : Fin n → MvPowerSeries (Fin n) (WittVector p O)),
      f = (P : MvPowerSeries (Fin n) (WittVector p O)) +
        ∑ i, (X i : MvPowerSeries (Fin n) (WittVector p O)) ^ (N + 1) * q i := by
  classical
  let b : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => N
  let T : MvPolynomial (Fin n) (WittVector p O) := MvPowerSeries.trunc' (WittVector p O) b f
  have hg : ∀ m : Fin n →₀ ℕ, (∀ i, m i ≤ N) →
      coeff m (f - (T : MvPowerSeries (Fin n) (WittVector p O))) = 0 := by
    intro m hm
    have hmb : m ≤ b := fun i => by simpa [b] using hm i
    simp [T, MvPolynomial.coeff_coe, MvPowerSeries.coeff_trunc', hmb]
  obtain ⟨q, hq⟩ := exists_eq_sum_X_pow_mul_of_coeff_eq_zero _ N hg
  exact ⟨T, q, by rw [← hq]; ring⟩

theorem exists_eq_sum_X_mul_of_constantCoeff_eq_zero {R : Type*} [CommRing R] {n : ℕ} (g : MvPowerSeries (Fin n) R)
    (hg : constantCoeff g = 0) :
    ∃ G : Fin n → MvPowerSeries (Fin n) R, g = ∑ i, X i * G i ∧
      ∀ i, constantCoeff (G i) = coeff (Finsupp.single i 1) g := by
  classical
  let G : Fin n → MvPowerSeries (Fin n) R := fun i m =>
    if ∀ j < i, m j = 0 then coeff (m + Finsupp.single i 1) g else 0
  have hG : ∀ i m, coeff m (G i) =
      if ∀ j < i, m j = 0 then coeff (m + Finsupp.single i 1) g else 0 := fun i m => rfl
  refine ⟨G, ?_, fun i => ?_⟩
  swap
  · rw [← coeff_zero_eq_constantCoeff_apply, hG, if_pos (fun _ _ => by simp), zero_add]
  ext m
  rw [map_sum]
  simp_rw [X_def, coeff_monomial_mul, one_mul, hG]
  by_cases hm : m = 0
  · subst hm
    rw [coeff_zero_eq_constantCoeff_apply, hg]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    rw [if_neg]
    rw [Finsupp.single_le_iff]
    simp
  · have hne : m.support.Nonempty := Finsupp.support_nonempty_iff.2 hm
    have hi0 : m (m.support.min' hne) ≠ 0 :=
      Finsupp.mem_support_iff.1 (m.support.min'_mem hne)
    have hlt : ∀ j < m.support.min' hne, m j = 0 := fun j hj => by
      by_contra h
      exact absurd (m.support.min'_le j (Finsupp.mem_support_iff.2 h)) (not_le.2 hj)
    rw [Finset.sum_eq_single (m.support.min' hne)]
    · have hle : Finsupp.single (m.support.min' hne) 1 ≤ m := by
        rw [Finsupp.single_le_iff]
        omega
      rw [if_pos hle, if_pos, tsub_add_cancel_of_le hle]
      intro j hj
      simp [(ne_of_lt hj).symm, hlt j hj]
    · intro i _ hi
      split_ifs with h1 h2 <;> try rfl
      exfalso
      rw [Finsupp.single_le_iff] at h1
      rcases lt_or_gt_of_ne hi with h | h
      · have := hlt i h
        omega
      · have := h2 _ h
        simp [(ne_of_lt h)] at this
        exact hi0 this
    · simp

theorem untiltNorm_sum_X_pow_mul_le {V : PerfectCompleteValuation p O} (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    {n : ℕ}
    (φ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) {s : ℝ≥0}
    (hs : ∀ i, untiltNorm V ξ (φ (X i)) ≤ s)
    (N : ℕ) (q : Fin n → MvPowerSeries (Fin n) (WittVector p O)) :
    untiltNorm V ξ (φ (∑ i, (X i : MvPowerSeries (Fin n) (WittVector p O)) ^ (N + 1) * q i)) ≤
      s ^ (N + 1) := by
  rw [map_sum]
  refine untiltNorm_sum_le hN hξ _ _ _ fun i _ => ?_
  rw [map_mul, map_pow]
  calc _ ≤ s ^ (N + 1) * 1 :=
        untiltNorm_mul_le hN hξ (by rw [untiltNorm_pow hN hξ]; exact pow_le_pow_left₀ zero_le (hs i) _)
          (untiltNorm_le_one hN hξ _)
    _ = _ := mul_one _

theorem untiltNorm_sub_coe_mvPolynomial_le {V : PerfectCompleteValuation p O} (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    {n : ℕ}
    (φ φ' : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    {δ : ℝ≥0}
    (hδ : ∀ i, untiltNorm V ξ (φ (X i) - φ' (X i)) ≤ δ) (P : MvPolynomial (Fin n) (WittVector p O)) :
    untiltNorm V ξ (φ (P : MvPowerSeries (Fin n) (WittVector p O)) -
      φ' (P : MvPowerSeries (Fin n) (WittVector p O))) ≤ δ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.coe_C, map_C, map_C, sub_self, untiltNorm_zero hN hξ]
    exact zero_le
  | add P Q hP hQ =>
    rw [MvPolynomial.coe_add, map_add, map_add, add_sub_add_comm]
    exact untiltNorm_add_le hN hξ hP hQ
  | mul_X P i h =>
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, map_mul]
    have e : φ (P : MvPowerSeries (Fin n) (WittVector p O)) * φ (X i) -
        φ' (P : MvPowerSeries (Fin n) (WittVector p O)) * φ' (X i) =
        (φ (P : MvPowerSeries (Fin n) (WittVector p O)) -
          φ' (P : MvPowerSeries (Fin n) (WittVector p O))) * φ (X i) +
        φ' (P : MvPowerSeries (Fin n) (WittVector p O)) * (φ (X i) - φ' (X i)) := by
      ring
    rw [e]
    refine untiltNorm_add_le hN hξ ?_ ?_
    · simpa using untiltNorm_mul_le hN hξ h (untiltNorm_le_one hN hξ (φ (X i)))
    · simpa using untiltNorm_mul_le hN hξ (untiltNorm_le_one hN hξ _) (hδ i)

theorem untiltNorm_sub_le_of_X_sub_le {V : PerfectCompleteValuation p O} (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {n : ℕ}
    (φ φ' : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    {s δ : ℝ≥0} (hst : s < 1)
    (hs : ∀ i, untiltNorm V ξ (φ (X i)) ≤ s) (hs' : ∀ i, untiltNorm V ξ (φ' (X i)) ≤ s)
    (hδ : ∀ i, untiltNorm V ξ (φ (X i) - φ' (X i)) ≤ δ) (f : MvPowerSeries (Fin n) (WittVector p O)) :
    untiltNorm V ξ (φ f - φ' f) ≤ δ := by
  refine le_of_forall_le_max_pow hst fun K => ?_
  obtain ⟨P, q, hf⟩ := exists_eq_mvPolynomial_add_sum_X_pow_mul f K
  rw [hf, map_add, map_add, add_sub_add_comm]
  refine (untiltNorm_add_le_max hN hξ _ _).trans (max_le_max (untiltNorm_sub_coe_mvPolynomial_le hN hξ φ φ' hδ P) ?_)
  exact untiltNorm_sub_le hN hξ (untiltNorm_sum_X_pow_mul_le hN hξ φ hs K q) (untiltNorm_sum_X_pow_mul_le hN hξ φ' hs' K q)

theorem sub_mem_span_of_sub_X_mem_span {V : PerfectCompleteValuation p O} (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    {n : ℕ}
    (φ φ' : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    {s : ℝ≥0} (hst : s < 1)
    (hs : ∀ i, untiltNorm V ξ (φ (X i)) ≤ s) (hs' : ∀ i, untiltNorm V ξ (φ' (X i)) ≤ s)
    (hX : ∀ i, φ (X i) - φ' (X i) ∈ Ideal.span {ξ}) (f : MvPowerSeries (Fin n) (WittVector p O)) :
    φ f - φ' f ∈ Ideal.span {ξ} := by
  rw [← untiltNorm_eq_zero_iff hN hξ]
  exact le_antisymm (untiltNorm_sub_le_of_X_sub_le hN hξ φ φ' (δ := 0) hst hs hs'
    (fun i => ((untiltNorm_eq_zero_iff hN hξ _).2 (hX i)).le) f) zero_le

theorem untiltNorm_le_of_constantCoeff_eq_zero {V : PerfectCompleteValuation p O} (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    {n : ℕ}
    (φ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) {s : ℝ≥0}
    (hs : ∀ i, untiltNorm V ξ (φ (X i)) ≤ s)
    (g : MvPowerSeries (Fin n) (WittVector p O)) (hg : constantCoeff g = 0) :
    untiltNorm V ξ (φ g) ≤ s := by
  obtain ⟨G, hG, -⟩ := exists_eq_sum_X_mul_of_constantCoeff_eq_zero g hg
  rw [hG, map_sum]
  refine untiltNorm_sum_le hN hξ _ _ _ fun i _ => ?_
  rw [map_mul]
  simpa using untiltNorm_mul_le hN hξ (hs i) (untiltNorm_le_one hN hξ (φ (G i)))

theorem untiltNorm_sub_sub_linearPart_le {V : PerfectCompleteValuation p O} (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {n : ℕ}
    (φ φ' : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    {s δ : ℝ≥0} (hst : s < 1)
    (hs : ∀ i, untiltNorm V ξ (φ (X i)) ≤ s) (hs' : ∀ i, untiltNorm V ξ (φ' (X i)) ≤ s)
    (hδ : ∀ i, untiltNorm V ξ (φ (X i) - φ' (X i)) ≤ δ) (f : MvPowerSeries (Fin n) (WittVector p O)) :
    untiltNorm V ξ (φ f - φ' f - ∑ k, coeff (Finsupp.single k 1) f * (φ (X k) - φ' (X k))) ≤
      s * δ := by
  classical
  obtain ⟨g, hgdef⟩ : ∃ g : MvPowerSeries (Fin n) (WittVector p O),
      g = f - C (constantCoeff f) - ∑ k, C (coeff (Finsupp.single k 1) f) * X k := ⟨_, rfl⟩
  have hg0 : constantCoeff g = 0 := by simp [hgdef]
  have hg1 : ∀ i, coeff (Finsupp.single i 1) g = 0 := by
    intro i
    simp only [hgdef, map_sub, map_sum, coeff_C_mul, coeff_X, coeff_C]
    rw [Finset.sum_eq_single i, if_neg (Finsupp.single_ne_zero.2 one_ne_zero), if_pos rfl]
    · ring
    · intro k _ hk
      rw [if_neg (fun h => hk ((Finsupp.single_left_inj one_ne_zero).1 h).symm)]
      ring
    · simp
  obtain ⟨G, hG, hG0⟩ := exists_eq_sum_X_mul_of_constantCoeff_eq_zero g hg0
  have hφ : ∀ ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O,
      ψ g = ψ f - constantCoeff f - ∑ k, coeff (Finsupp.single k 1) f * ψ (X k) := by
    intro ψ
    simp only [hgdef, map_sub, map_sum, map_mul, map_C]
  have e : φ f - φ' f - ∑ k, coeff (Finsupp.single k 1) f * (φ (X k) - φ' (X k)) =
      φ g - φ' g := by
    rw [hφ, hφ]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [e, hG, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine untiltNorm_sum_le hN hξ _ _ _ fun k _ => ?_
  rw [map_mul, map_mul, show φ (X k) * φ (G k) - φ' (X k) * φ' (G k) =
    (φ (X k) - φ' (X k)) * φ (G k) + φ' (X k) * (φ (G k) - φ' (G k)) by ring]
  have hGk : constantCoeff (G k) = 0 := by rw [hG0, hg1]
  refine untiltNorm_add_le hN hξ ?_ ?_
  · rw [mul_comm s]
    exact untiltNorm_mul_le hN hξ (hδ k) (untiltNorm_le_of_constantCoeff_eq_zero hN hξ φ hs _ hGk)
  · exact untiltNorm_mul_le hN hξ (hs' k) (untiltNorm_sub_le_of_X_sub_le hN hξ φ φ' hst hs hs' hδ _)

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation

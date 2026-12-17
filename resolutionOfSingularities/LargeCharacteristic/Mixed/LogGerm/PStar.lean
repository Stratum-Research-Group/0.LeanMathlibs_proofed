import LargeCharacteristic.Mixed.LogGerm.Optimal

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section PStarHelpers

variable {D : Type u} [CommRing D] {s : ℕ} {e : Fin s → D}

private theorem logPStarN_filtration_anti {m a : ℕ} {x : Fin m → D} {Y : Fin a → D}
    {w : Fin a → ℚ} (ε : Fin s → ℝ) {r r' : ℝ} (h : r ≤ r') :
    logFiltration (e := e) x Y w ε r' ≤ logFiltration (e := e) x Y w ε r := by
  refine Ideal.span_mono fun z hz => ?_
  obtain ⟨α, β, γ, hw, hg⟩ := hz
  exact ⟨α, β, γ, h.trans hw, hg⟩

private theorem logPStarN_pow_mem {m a : ℕ} {x : Fin m → D} {Y : Fin a → D} {w : Fin a → ℚ}
    (ε : Fin s → ℝ) (r : ℝ) :
    (∀ i, x i ∈ logFiltration (e := e) x Y w ε 1) ∧
    (∀ j (k : ℕ), r ≤ k * (w j : ℝ) → Y j ^ k ∈ logFiltration (e := e) x Y w ε r) ∧
    (∀ j (k : ℕ), r ≤ k * ε j → e j ^ k ∈ logFiltration (e := e) x Y w ε r) := by
  refine ⟨fun i => Ideal.subset_span ⟨Pi.single i 1, 0, 0, ?_, ?_⟩,
    fun j k hk => Ideal.subset_span ⟨0, Pi.single j k, 0, ?_, ?_⟩,
    fun j k hk => Ideal.subset_span ⟨0, 0, Pi.single j k, ?_, ?_⟩⟩
  · simp [Pi.single_apply]
  · simp [Pi.single_apply, pow_ite]
  · simpa [Pi.single_apply] using hk
  · simp [Pi.single_apply, pow_ite]
  · simpa [Pi.single_apply] using hk
  · simp [Pi.single_apply, pow_ite]

private theorem logPStarN_level_smul {R : Type*} [CommRing R] {n : ℕ} (z : Fin n → R)
    (ω : Fin n → ℝ) (r : ℝ) {c : ℝ} (hc : 0 < c) :
    valuativeLevel z (fun i => c * ω i) (c * r) = valuativeLevel z ω r := by
  have hc0 : c ≠ 0 := hc.ne'
  ext g
  constructor
  · intro hg v hv h0 t ht hz
    have h := hg v hv h0 (t / c) (div_nonneg ht hc.le) fun i => by
      refine le_trans (le_of_eq ?_) (hz i)
      congr 1
      field_simp
    refine le_trans (le_of_eq ?_) h
    congr 1
    field_simp
  · intro hg v hv h0 t ht hz
    have h := hg v hv h0 (c * t) (mul_nonneg hc.le ht) fun i => by
      refine le_trans (le_of_eq ?_) (hz i)
      congr 1
      ring
    refine le_trans (le_of_eq ?_) h
    congr 1
    ring

private theorem logPStarN_common_denom {k : ℕ} (q : Fin k → ℚ) (hq : ∀ j, 0 ≤ q j) (M : ℕ)
    (hM : 0 < M) (hdvd : ∀ j, (q j).den ∣ M) : ∃ n : Fin k → ℕ, ∀ j, q j = (n j : ℚ) / M := by
  refine ⟨fun j => (q j).num.toNat * (M / (q j).den), fun j => ?_⟩
  have hnum : 0 ≤ (q j).num := Rat.num_nonneg.2 (hq j)
  obtain ⟨c, hc⟩ := hdvd j
  have hden : 0 < (q j).den := (q j).den_pos
  have hc' : M / (q j).den = c := by rw [hc, Nat.mul_div_cancel_left _ hden]
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hc
    omega
  have hcq : (c : ℚ) ≠ 0 := by exact_mod_cast hc0
  have hnumq : (((q j).num.toNat : ℕ) : ℚ) = ((q j).num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum
  have hMq : (M : ℚ) = (q j).den * c := by rw [hc]; push_cast; ring
  simp only [hc']
  rw [Nat.cast_mul, hnumq, hMq, mul_div_mul_right _ _ hcq, Rat.num_div_den]

end PStarHelpers

section PStarCone

variable {D : Type u} [CommRing D] {s : ℕ} {e : Fin s → D} {m a : ℕ} {x : Fin m → D}
  {Y : Fin a → D} {w : Fin a → ℚ}

private theorem logPStarN_top {ε : Fin s → ℝ} {r : ℝ} (hr : r ≤ 0) :
    logFiltration (e := e) x Y w ε r = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  exact Ideal.subset_span ⟨0, 0, 0, by simpa using hr, by simp⟩

private theorem logPStarN_mul (ε : Fin s → ℝ) (r r' : ℝ) :
    logFiltration (e := e) x Y w ε r * logFiltration (e := e) x Y w ε r' ≤
      logFiltration (e := e) x Y w ε (r + r') := by
  unfold logFiltration
  rw [Ideal.span_mul_span']
  apply Ideal.span_mono
  rintro _ ⟨_, ⟨α, β, γ, hw, rfl⟩, _, ⟨α', β', γ', hw', rfl⟩, rfl⟩
  refine ⟨α + α', β + β', γ + γ', ?_, ?_⟩
  · simp only [Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    linarith
  · simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    ring

private theorem logPStarN_prod_single {ι : Type*} [Fintype ι] (l : ι → (Fin 1 → ℤ)) (c : ι → D) :
    ∏ i, (AddMonoidAlgebra.single (l i) (c i) : Laurent D 1) =
      AddMonoidAlgebra.single (∑ i, l i) (∏ i, c i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.one_def]
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, ih, AddMonoidAlgebra.single_mul_single, Finset.sum_insert hi,
      Finset.prod_insert hi]

variable {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}

private theorem logPStarN_coeff (hN : 0 < N) (hw : ∀ j, (w j : ℝ) = nY j / N) :
    ∀ f ∈ logVertexAlgebra x Y e N nY nE, ∀ l : Fin 1 → ℤ,
      f.coeff l ∈ logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) (-(l 0 : ℝ) / N) := by
  classical
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    intro l
    rcases hf with ((hf | hf) | hf) | hf
    · rw [Set.mem_singleton_iff] at hf
      subst hf
      simp only [Laurent.tau, Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · rw [logPStarN_top]
        · trivial
        · rw [← h]
          simp only [Pi.single_eq_same, Int.cast_one]
          exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hN'.le
      · exact Ideal.zero_mem _
    · obtain ⟨i, rfl⟩ := hf
      simp only [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · rw [← h]
        have h1 : (-(((fun _ : Fin 1 => -(N : ℤ)) 0 : ℤ) : ℝ) / N) = 1 := by
          simp only [Int.cast_neg, Int.cast_natCast, neg_neg]
          field_simp
        rw [h1]
        exact (logPStarN_pow_mem (e := e) (x := x) (Y := Y) (w := w) _ 1).1 i
      · exact Ideal.zero_mem _
    · obtain ⟨j, rfl⟩ := hf
      simp only [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · rw [← h]
        have h1 : (-(((fun _ : Fin 1 => -(nY j : ℤ)) 0 : ℤ) : ℝ) / N) = 1 * (w j : ℝ) := by
          simp only [Int.cast_neg, Int.cast_natCast, neg_neg, one_mul, hw j]
        rw [h1]
        simpa using (logPStarN_pow_mem (e := e) (x := x) (Y := Y) (w := w)
          (fun j => (nE j : ℝ) / N) (1 * (w j : ℝ))).2.1 j 1 (by simp)
      · exact Ideal.zero_mem _
    · obtain ⟨j, rfl⟩ := hf
      simp only [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · rw [← h]
        have h1 : (-(((fun _ : Fin 1 => -(nE j : ℤ)) 0 : ℤ) : ℝ) / N) =
            ((1 : ℕ) : ℝ) * ((nE j : ℝ) / N) := by
          simp only [Int.cast_neg, Int.cast_natCast, neg_neg, Nat.cast_one, one_mul]
        rw [h1]
        simpa using (logPStarN_pow_mem (e := e) (x := x) (Y := Y) (w := w)
          (fun j => (nE j : ℝ) / N) (((1 : ℕ) : ℝ) * ((nE j : ℝ) / N))).2.2 j 1 le_rfl
      · exact Ideal.zero_mem _
  | algebraMap d =>
    intro l
    rw [AddMonoidAlgebra.coe_algebraMap]
    simp only [Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · rw [logPStarN_top]
      · trivial
      · rw [← h]
        simp
    · exact Ideal.zero_mem _
  | add f g _ _ hf hg =>
    intro l
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact Ideal.add_mem _ (hf l) (hg l)
  | mul f g _ _ hf hg =>
    intro l
    rw [AddMonoidAlgebra.coeff_mul]
    refine Ideal.sum_mem _ fun l₁ _ => Ideal.sum_mem _ fun l₂ _ => ?_
    dsimp only
    split_ifs with h
    · have := logPStarN_mul (e := e) (x := x) (Y := Y) (w := w) (fun j => (nE j : ℝ) / N) _ _
        (Ideal.mul_mem_mul (hf l₁) (hg l₂))
      convert this using 2
      rw [← h]
      simp only [Pi.add_apply, Int.cast_add]
      ring
    · exact Ideal.zero_mem _

end PStarCone

section PStarCone2

variable {D : Type u} [CommRing D] {s : ℕ} {e : Fin s → D} {m a : ℕ} {x : Fin m → D}
  {Y : Fin a → D} {w : Fin a → ℚ} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}

private theorem logPStarN_weight (hN : 0 < N) (hw : ∀ j, (w j : ℝ) = nY j / N)
    (α : Fin m → ℕ) (β : Fin a → ℕ) (γ : Fin s → ℕ) :
    ∑ i, (α i : ℝ) + ∑ j, (β j : ℝ) * (w j : ℝ) + ∑ j, (γ j : ℝ) * ((nE j : ℝ) / N) =
      ((N * ∑ i, α i + ∑ j, β j * nY j + ∑ j, γ j * nE j : ℕ) : ℝ) / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  push_cast
  simp only [hw, mul_div_assoc', ← Finset.sum_div]
  field_simp

private theorem logPStarN_round (hN : 0 < N) (hw : ∀ j, (w j : ℝ) = nY j / N) (r : ℝ) :
    logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) r ≤
      logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) ((⌈r * N⌉₊ : ℕ) / N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine Ideal.span_mono fun z hz => ?_
  obtain ⟨α, β, γ, hwt, hz⟩ := hz
  refine ⟨α, β, γ, ?_, hz⟩
  rw [logPStarN_weight hN hw] at hwt ⊢
  have h1 : r * N ≤ ((N * ∑ i, α i + ∑ j, β j * nY j + ∑ j, γ j * nE j : ℕ) : ℝ) := by
    rwa [le_div_iff₀ hN'] at hwt
  have h2 := Nat.ceil_le.2 h1
  exact div_le_div_of_nonneg_right (by exact_mod_cast h2) hN'.le

private theorem logPStarN_class (hN : 0 < N) (hw : ∀ j, (w j : ℝ) = nY j / N) (k : ℕ) {g : D}
    (hg : g ∈ logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) ((k : ℝ) / N)) :
    ∃ b : logVertexAlgebra x Y e N nY nE,
      (b : Laurent D 1) = Laurent.monomial (fun _ => -(k : ℤ)) g ∧
      (k < N → Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}) b ∈
        (logConeMap x Y e N nY nE).range) := by
  classical
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have halg : ∀ d : D, Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE})
      (algebraMap D (logVertexAlgebra x Y e N nY nE) d) ∈ (logConeMap x Y e N nY nE).range := by
    intro d
    refine ⟨MvPolynomial.C (Ideal.Quotient.mk _ d), ?_⟩
    simp only [logConeMap, MvPolynomial.eval₂Hom_C, RingHom.kerLift_mk]
    rfl
  let M : Ideal D :=
    { carrier := {g | ∃ b : logVertexAlgebra x Y e N nY nE,
        (b : Laurent D 1) = Laurent.monomial (fun _ => -(k : ℤ)) g ∧
        (k < N → Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}) b ∈
          (logConeMap x Y e N nY nE).range)}
      add_mem' := by
        rintro g₁ g₂ ⟨b₁, hb₁, hr₁⟩ ⟨b₂, hb₂, hr₂⟩
        refine ⟨b₁ + b₂, ?_, fun hk => ?_⟩
        · rw [Subalgebra.coe_add, hb₁, hb₂]
          simp only [Laurent.monomial, AddMonoidAlgebra.single_add]
        · rw [map_add]
          exact add_mem (hr₁ hk) (hr₂ hk)
      zero_mem' := ⟨0, by simp [Laurent.monomial], fun _ => ⟨0, by simp⟩⟩
      smul_mem' := by
        rintro d g₁ ⟨b, hb, hr⟩
        refine ⟨algebraMap D _ d * b, ?_, fun hk => ?_⟩
        · rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, hb, AddMonoidAlgebra.coe_algebraMap]
          simp only [Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply, Laurent.monomial,
            AddMonoidAlgebra.single_mul_single, zero_add, smul_eq_mul]
        · rw [map_mul]
          exact mul_mem (halg d) (hr hk) }
  suffices h : logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) ((k : ℝ) / N) ≤ M from h hg
  refine Ideal.span_le.2 fun z hz => ?_
  obtain ⟨α, β, γ, hwt, rfl⟩ := hz
  set W := N * ∑ i, α i + ∑ j, β j * nY j + ∑ j, γ j * nE j with hW
  have hkW : k ≤ W := by
    rw [logPStarN_weight hN hw] at hwt
    have : (k : ℝ) ≤ W := by
      have := (div_le_div_iff_of_pos_right hN').1 hwt
      exact_mod_cast this
    exact_mod_cast this
  refine ⟨(∏ i, logVertexX x Y e N nY nE i ^ α i) * (∏ j, logVertexY x Y e N nY nE j ^ β j) *
    (∏ j, logVertexE x Y e N nY nE j ^ γ j) * logVertexT x Y e N nY nE ^ (W - k), ?_, fun hkN => ?_⟩
  · simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow, SubmonoidClass.coe_finsetProd,
      logVertexX, logVertexY, logVertexE, logVertexT, Laurent.tau, Laurent.monomial,
      AddMonoidAlgebra.single_pow]
    rw [logPStarN_prod_single, logPStarN_prod_single, logPStarN_prod_single,
      AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single, one_pow, mul_one]
    congr 1
    funext t
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
    simp only [nsmul_eq_mul, Pi.single_apply, Subsingleton.elim t 0, if_true, mul_one]
    rw [Nat.cast_sub hkW, hW]
    push_cast
    try simp only [mul_neg, neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]
    ring
  · by_cases hn : W - k = 0
    · have hα : ∀ i, α i = 0 := by
        intro i
        by_contra hi
        have h1 : α i ≤ ∑ i, α i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        have h2 : N ≤ N * ∑ i, α i := Nat.le_mul_of_pos_right N (by omega)
        omega
      rw [hn, pow_zero, mul_one, map_mul, map_mul]
      refine mul_mem (mul_mem ?_ ?_) ?_
      · rw [map_prod]
        refine prod_mem fun i _ => ?_
        rw [hα i, pow_zero, map_one]
        exact one_mem _
      · rw [map_prod]
        refine prod_mem fun j _ => ?_
        rw [map_pow]
        refine pow_mem (RingHom.mem_range.2 ⟨MvPolynomial.X (Sum.inl j), ?_⟩) _
        simp only [logConeMap, MvPolynomial.eval₂Hom_X']
        rfl
      · rw [map_prod]
        refine prod_mem fun j _ => ?_
        rw [map_pow]
        refine pow_mem ?_ _
        by_cases hj : 0 < nE j
        · refine RingHom.mem_range.2 ⟨MvPolynomial.X (Sum.inr ⟨j, hj⟩), ?_⟩
          simp only [logConeMap, MvPolynomial.eval₂Hom_X']
          rfl
        · have hE : logVertexE x Y e N nY nE j = algebraMap D _ (e j) := by
            apply Subtype.ext
            rw [Subalgebra.coe_algebraMap, AddMonoidAlgebra.coe_algebraMap]
            simp only [logVertexE, Laurent.monomial, Function.comp_apply, Algebra.algebraMap_self,
              RingHom.id_apply, Nat.eq_zero_of_not_pos hj, Nat.cast_zero, neg_zero]
            rfl
          rw [hE]
          exact halg (e j)
    · have hT : Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE})
          (logVertexT x Y e N nY nE) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
      rw [map_mul, map_pow, hT, zero_pow hn, mul_zero]
      exact zero_mem _

private theorem logPStarN_level_of_zero (hN : 0 < N) (hw : ∀ j, (w j : ℝ) = nY j / N) {k : ℕ}
    {g : D} (b : logVertexAlgebra x Y e N nY nE)
    (hb : (b : Laurent D 1) = Laurent.monomial (fun _ => -(k : ℤ)) g)
    (h0 : Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}) b = 0) :
    g ∈ logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) (((k + 1 : ℕ) : ℝ) / N) := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at h0
  obtain ⟨c, hc⟩ := h0
  have hcoe : (b : Laurent D 1) = (c : Laurent D 1) * Laurent.tau 0 := by
    rw [← hc]
    rfl
  have h1 := logPStarN_coeff (e := e) (x := x) (Y := Y) (w := w) hN hw (c : Laurent D 1) c.2
    (fun _ => -((k + 1 : ℕ) : ℤ))
  have hexp : (fun _ : Fin 1 => -(k : ℤ)) = (fun _ => -((k + 1 : ℕ) : ℤ)) + Pi.single 0 1 := by
    funext t
    simp only [Pi.add_apply, Pi.single_apply, Subsingleton.elim t 0, if_true]
    push_cast
    ring
  have h2 : ((c : Laurent D 1) * Laurent.tau 0).coeff (fun _ => -(k : ℤ)) =
      (c : Laurent D 1).coeff (fun _ => -((k + 1 : ℕ) : ℤ)) := by
    rw [hexp, Laurent.tau, Laurent.monomial, AddMonoidAlgebra.coeff_mul_single_add, mul_one]
  rw [← hcoe, hb] at h2
  simp only [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h2
  rw [h2]
  convert h1 using 2
  push_cast
  ring

end PStarCone2

theorem logPStar_isPrime_and_primary {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ}
    {e : Fin s → D} {p₀ N₀ : ℕ} [NeZero N₀] (g : Gauge N₀)
    (hg : g.Good (ringChar (ResidueField D))) (hD : IsLogGerm D e p₀ N₀) :
    (logPStar D e g g).IsPrime ∧ (∀ j, e j ∈ logPStar D e g g ↔ 0 < logEpStar D e g g j) ∧
      ((logEpStar D e g g ≠ 0 ∨ ((ringChar (ResidueField D) : ℕ) : D) = 0) →
        ∀ r : ℝ, 0 < r → r ≤ 1 →
        (logDIdeal D e g g r).IsPrimary ∧ (logDIdeal D e g g r).radical = logPStar D e g g) := by
  classical
  have hnoeth := hD.isNoetherianRing
  obtain ⟨hΩ, -, -⟩ := logEpStar_spec g hg hD
  obtain ⟨m, a, f, x, Y, u, w, hL, hεL⟩ := hΩ
  obtain ⟨hd, hP⟩ := logDIdeal_eq g hg hD hL hεL
  obtain ⟨-, hprime, -, hdim, -⟩ := logOmega_centre_isPrime g hD hL hεL
  have hset : {z | ∃ j, 0 < (logEpStar D e g g j : ℝ) ∧ z = e j} =
      {z | ∃ j, 0 < logEpStar D e g g j ∧ z = e j} := by
    ext z
    simp only [Set.mem_ofPred_eq, Rat.cast_pos]
  have hfilt : (Finset.univ.filter fun j => (logEpStar D e g g j : ℝ) = 0) =
      Finset.univ.filter fun j => logEpStar D e g g j = 0 := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Rat.cast_eq_zero]
  rw [hset] at hprime hdim
  rw [hfilt] at hdim
  have hε0 : ∀ j, 0 ≤ logEpStar D e g g j := fun j => by
    have h : (0 : ℝ) ≤ (logEpStar D e g g j : ℝ) := hεL.1 j
    exact_mod_cast h
  set P := Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < logEpStar D e g g j ∧ z = e j})
    with hPdef
  refine ⟨hP ▸ hprime, fun j => ?_, fun hallow r hr0 hr1 => ?_⟩
  · rw [hP]
    constructor
    · intro hj
      by_contra hneg
      have hj0 : logEpStar D e g g j = 0 := le_antisymm (not_lt.1 hneg) (hε0 j)
      have : Nontrivial (D ⧸ P) := Ideal.Quotient.nontrivial_iff.2 hprime.ne_top
      have : IsLocalRing (D ⧸ P) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
      let φ : Fin f ⊕ {j' : Fin s // logEpStar D e g g j' = 0 ∧ j' ≠ j} → D ⧸ P :=
        Sum.elim (fun k => Ideal.Quotient.mk P (u k)) (fun j' => Ideal.Quotient.mk P (e j'.1))
      have hmax : maximalIdeal (D ⧸ P) = Ideal.span (Set.range φ) := by
        rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective,
          ← hL.1, Ideal.map_span]
        apply le_antisymm
        · rw [Ideal.span_le]
          rintro _ ⟨z, hz, rfl⟩
          have hzP : z ∈ P → Ideal.Quotient.mk P z ∈ Ideal.span (Set.range φ) := fun h => by
            rw [Ideal.Quotient.eq_zero_iff_mem.2 h]
            exact Ideal.zero_mem _
          rcases hz with ((hz | hz) | hz) | hz
          · exact hzP (Ideal.subset_span (Or.inl (Or.inl hz)))
          · exact hzP (Ideal.subset_span (Or.inl (Or.inr hz)))
          · obtain ⟨k, rfl⟩ := hz
            exact Ideal.subset_span ⟨Sum.inl k, rfl⟩
          · obtain ⟨j', rfl⟩ := hz
            by_cases hpos : 0 < logEpStar D e g g j'
            · exact hzP (Ideal.subset_span (Or.inr ⟨j', hpos, rfl⟩))
            by_cases hjj : j' = j
            · subst hjj
              exact hzP hj
            · exact Ideal.subset_span ⟨Sum.inr ⟨j', le_antisymm (not_lt.1 hpos) (hε0 j'), hjj⟩, rfl⟩
        · rw [Ideal.span_le]
          rintro _ ⟨k | j', rfl⟩
          · exact Ideal.subset_span ⟨u k, Or.inl (Or.inr ⟨k, rfl⟩), rfl⟩
          · exact Ideal.subset_span ⟨e j'.1, Or.inr ⟨j'.1, rfl⟩, rfl⟩
      have h1 := ringKrullDim_le_spanFinrank_maximalIdeal (D ⧸ P)
      rw [hmax, hdim] at h1
      have h2 := Submodule.spanFinrank_span_le_encard (R := D ⧸ P) (M := D ⧸ P) (Set.range φ)
      have hspan : (Ideal.span (Set.range φ)).spanFinrank =
          (Submodule.span (D ⧸ P) (Set.range φ)).spanFinrank := rfl
      have h3 : (Set.range φ).encard ≤
          (Fintype.card (Fin f ⊕ {j' : Fin s // logEpStar D e g g j' = 0 ∧ j' ≠ j}) : ℕ∞) := by
        rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image,
          Set.encard_coe_eq_coe_finsetCard]
        exact_mod_cast Finset.card_image_le
      have hcard : Fintype.card {j' : Fin s // logEpStar D e g g j' = 0 ∧ j' ≠ j} + 1 =
          (Finset.univ.filter fun j => logEpStar D e g g j = 0).card := by
        rw [Fintype.card_subtype]
        have : (Finset.univ.filter fun j' => logEpStar D e g g j' = 0 ∧ j' ≠ j) =
            (Finset.univ.filter fun j => logEpStar D e g g j = 0).erase j := by
          ext j'
          simp [and_comm]
        rw [this, Finset.card_erase_add_one (by simp [hj0])]
      rw [Fintype.card_sum, Fintype.card_fin] at h3
      have h1' : ((f + (Finset.univ.filter fun j => logEpStar D e g g j = 0).card : ℕ) : ℕ∞) ≤
          ((Submodule.span (D ⧸ P) (Set.range φ)).spanFinrank : ℕ∞) := by
        rw [← hspan]
        exact_mod_cast h1
      have h4 : ((f + (Finset.univ.filter fun j => logEpStar D e g g j = 0).card : ℕ) : ℕ∞) ≤
          (f + Fintype.card {j' : Fin s // logEpStar D e g g j' = 0 ∧ j' ≠ j} : ℕ) :=
        h1'.trans (h2.trans h3)
      have h5 := ENat.natCast_le_natCast.1 h4
      omega
    · intro hj
      exact Ideal.subset_span (Or.inr ⟨j, hj, rfl⟩)
  · have hdr := hd r hr0 hr1
    have hrad : (logDIdeal D e g g r).radical = logPStar D e g g := by
      rw [hdr, hP]
      apply le_antisymm
      · refine (Ideal.radical_mono ?_).trans hprime.radical.le
        refine Ideal.span_le.2 fun z hz => ?_
        obtain ⟨α, β, γ, hw, rfl⟩ := hz
        by_cases hα : ∃ i, α i ≠ 0
        · obtain ⟨i, hi⟩ := hα
          apply Ideal.mul_mem_right
          apply Ideal.mul_mem_right
          refine Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem (fun i => x i ^ α i) (Finset.mem_univ i)) ?_
          have hxP : x i ∈ P := Ideal.subset_span (Or.inl (Or.inl ⟨i, rfl⟩))
          exact Ideal.pow_mem_of_mem P hxP _ (Nat.pos_of_ne_zero hi)
        push Not at hα
        by_cases hβ : ∃ j, β j ≠ 0
        · obtain ⟨j, hj⟩ := hβ
          apply Ideal.mul_mem_right
          apply Ideal.mul_mem_left
          refine Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem (fun j => Y j ^ β j) (Finset.mem_univ j)) ?_
          have hYP : Y j ∈ P := Ideal.subset_span (Or.inl (Or.inr ⟨j, rfl⟩))
          exact Ideal.pow_mem_of_mem P hYP _ (Nat.pos_of_ne_zero hj)
        push Not at hβ
        have hpos : 0 < ∑ j, (γ j : ℝ) * (logEpStar D e g g j : ℝ) := by
          simp only [hα, hβ, Nat.cast_zero, Finset.sum_const_zero, zero_mul, zero_add] at hw
          linarith
        obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
          (f := fun _ => (0 : ℝ)) (g := fun j => (γ j : ℝ) * (logEpStar D e g g j : ℝ))
          (by simpa using hpos)
        have hγj : 0 < γ j := by
          by_contra h0
          push Not at h0
          simp [Nat.le_zero.1 h0] at hj
        have hεj : 0 < logEpStar D e g g j := by
          by_contra h0
          push Not at h0
          have : (logEpStar D e g g j : ℝ) ≤ 0 := by exact_mod_cast h0
          nlinarith [(Nat.cast_nonneg (α := ℝ) (γ j))]
        apply Ideal.mul_mem_left
        refine Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem (fun j => e j ^ γ j) (Finset.mem_univ j)) ?_
        have heP : e j ∈ P := Ideal.subset_span (Or.inr ⟨j, hεj, rfl⟩)
        exact Ideal.pow_mem_of_mem P heP _ hγj
      · rw [Ideal.span_le]
        obtain ⟨hx, hY, hE⟩ := logPStarN_pow_mem (e := e) (x := x) (Y := Y) (w := w)
          (fun j => (logEpStar D e g g j : ℝ)) r
        rintro z ((hz | hz) | hz)
        · obtain ⟨i, rfl⟩ := hz
          exact Ideal.le_radical (logPStarN_filtration_anti _ hr1 (hx i))
        · obtain ⟨j, rfl⟩ := hz
          have hw : (0 : ℝ) < w j := by exact_mod_cast (hL.2.2.1 j).1
          refine ⟨⌈r / w j⌉₊, hY j _ ?_⟩
          have := Nat.le_ceil (r / w j)
          rwa [div_le_iff₀ hw] at this
        · obtain ⟨j, hj, rfl⟩ := hz
          have hεj : (0 : ℝ) < logEpStar D e g g j := by exact_mod_cast hj
          refine ⟨⌈r / (logEpStar D e g g j : ℝ)⌉₊, hE j _ ?_⟩
          have := Nat.le_ceil (r / (logEpStar D e g g j : ℝ))
          rwa [div_le_iff₀ hεj] at this
    refine ⟨?_, hrad⟩

    obtain ⟨M, hMdef⟩ : ∃ M, M = (∏ j, (w j).den) * ∏ j, (logEpStar D e g g j).den := ⟨_, rfl⟩
    have hM : 0 < M := by
      rw [hMdef]
      exact Nat.mul_pos (Finset.prod_pos fun j _ => (w j).den_pos)
        (Finset.prod_pos fun j _ => (logEpStar D e g g j).den_pos)
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have hMq : (0 : ℚ) < M := by exact_mod_cast hM
    obtain ⟨nY, hwN⟩ := logPStarN_common_denom w (fun j => (hL.2.2.1 j).1.le) M hM
      (fun j => hMdef ▸ Dvd.dvd.mul_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _)
    obtain ⟨nE, hεN⟩ := logPStarN_common_denom (logEpStar D e g g) hε0 M hM
      (fun j => hMdef ▸ Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _)
    have hw : ∀ j, (w j : ℝ) = nY j / M := fun j => by rw [hwN j]; push_cast; rfl
    have hεR : (fun j => (logEpStar D e g g j : ℝ)) = fun j => (nE j : ℝ) / M :=
      funext fun j => by rw [hεN j]; push_cast; rfl
    have hposE : ∀ j, 0 < nE j ↔ 0 < logEpStar D e g g j := fun j => by
      rw [hεN j]
      constructor
      · intro h
        exact div_pos (by exact_mod_cast h) hMq
      · intro h
        exact_mod_cast (div_pos_iff_of_pos_right hMq).1 h

    have hweights : Fin.append (fun j => (nY j : ℝ)) (fun j => (nE j : ℝ)) =
        fun k => (M : ℝ) * Fin.append (fun j => ((w j : ℚ) : ℝ))
          (fun j => (logEpStar D e g g j : ℝ)) k := by
      funext k
      refine Fin.addCases (fun j => ?_) (fun j => ?_) k
      · simp only [Fin.append_left, hw j]
        field_simp
      · simp only [Fin.append_right, congrFun hεR j]
        field_simp
    have hdata : IsLogConeData (e := e) p₀ N₀ x Y u M nY nE :=
      { germ := hD
        preLift := hL.isLogPreLift g hD
        N_pos := hM
        nY_pos := fun j => by
          have h := (hL.2.2.1 j).1
          rw [hwN j] at h
          exact_mod_cast (div_pos_iff_of_pos_right hMq).1 h
        mem := fun i => by
          have e2 := logPStarN_level_smul (Fin.append Y e)
            (Fin.append (fun j => ((w j : ℚ) : ℝ)) (fun j => (logEpStar D e g g j : ℝ))) 1 hM'
          rw [mul_one] at e2
          rw [hweights, e2]
          exact hεL.2 i
        allowed := by
          rcases hallow with h | h
          · left
            obtain ⟨j, hj⟩ := Function.ne_iff.1 h
            exact ⟨j, (hposE j).2 (lt_of_le_of_ne (hε0 j) (Ne.symm hj))⟩
          · exact Or.inr h }
    have hker : logConeKer x Y e M nY nE = P := by
      rw [logConeKer_eq hdata, hPdef]
      congr 2
      ext z
      simp only [Set.mem_ofPred_eq, hposE]
    have : (RingHom.ker (algebraMap D (logGr x Y e M nY nE))).IsPrime := by
      have h := hker
      unfold logConeKer at h
      rw [h]
      exact hprime

    rw [Ideal.isPrimary_iff]
    refine ⟨fun htop => ?_, fun {z₁ z₂} hz => ?_⟩
    · apply hprime.ne_top
      rw [← hP, ← hrad, htop, Ideal.radical_top]
    by_cases hz₂ : z₂ ∈ (logDIdeal D e g g r).radical
    · exact Or.inr hz₂
    left
    rw [hrad, hP] at hz₂
    rw [hdr, hεR] at hz ⊢
    by_contra hz₁
    set K := ⌈r * M⌉₊ with hK
    have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (mul_pos hr0 hM')).ne'
    have hKM : K ≤ M := Nat.ceil_le.2 (by nlinarith)
    have hKr : r ≤ (K : ℝ) / M := by
      rw [le_div_iff₀ hM']
      exact Nat.le_ceil _
    have hex : ∃ k, z₁ ∉ logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / M) (((k + 1 : ℕ) : ℝ) / M) :=
      ⟨K - 1, fun h => hz₁ (logPStarN_filtration_anti _ hKr (by rwa [Nat.sub_add_cancel hK1] at h))⟩
    have hk := Nat.find_spec hex
    have hkK : Nat.find hex ≤ K - 1 := Nat.find_min' hex
      (fun h => hz₁ (logPStarN_filtration_anti _ hKr (by rwa [Nat.sub_add_cancel hK1] at h)))
    have hkM : Nat.find hex < M := by omega
    have hz₁k : z₁ ∈ logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / M)
        ((Nat.find hex : ℝ) / M) := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
      · rw [h0, Nat.cast_zero, zero_div, logPStarN_top le_rfl]
        trivial
      · have := Nat.find_min hex (Nat.sub_lt h0 one_pos)
        push Not at this
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find hex)] at this
    obtain ⟨b, hb, hbr⟩ := logPStarN_class hM hw (Nat.find hex) hz₁k
    obtain ⟨ρ, hρ⟩ := hbr hkM
    have hz21 : z₂ * z₁ ∈ logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / M)
        (((Nat.find hex + 1 : ℕ) : ℝ) / M) := by
      have hz' : z₂ * z₁ ∈ logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / M) r := by
        rw [mul_comm]
        exact hz
      have h1 := logPStarN_round (e := e) (x := x) (Y := Y) hM hw r hz'
      refine logPStarN_filtration_anti _ ?_ h1
      exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : Nat.find hex + 1 ≤ K)) hM'.le
    obtain ⟨c, hc, -⟩ := logPStarN_class hM hw (Nat.find hex + 1) hz21
    have hTc : algebraMap D _ z₂ * b = logVertexT x Y e M nY nE * c := by
      apply Subtype.ext
      rw [Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, hb, hc,
        AddMonoidAlgebra.coe_algebraMap]
      simp only [logVertexT, Laurent.tau, Laurent.monomial, Function.comp_apply,
        Algebra.algebraMap_self, RingHom.id_apply, AddMonoidAlgebra.single_mul_single, zero_add,
        one_mul]
      congr 1
      funext t
      simp only [Pi.add_apply, Pi.single_apply, Subsingleton.elim t 0, if_true]
      push_cast
      ring
    have hzero : Ideal.Quotient.mk (Ideal.span {logVertexT x Y e M nY nE})
        (algebraMap D _ z₂ * b) = 0 := by
      rw [hTc, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), zero_mul]
    have halg : Ideal.Quotient.mk (Ideal.span {logVertexT x Y e M nY nE})
        (algebraMap D (logVertexAlgebra x Y e M nY nE) z₂) =
        logConeMap x Y e M nY nE (MvPolynomial.C (Ideal.Quotient.mk _ z₂)) := by
      simp only [logConeMap, MvPolynomial.eval₂Hom_C, RingHom.kerLift_mk]
      rfl
    rw [map_mul, ← hρ, halg, ← map_mul] at hzero
    have h0 : MvPolynomial.C (Ideal.Quotient.mk _ z₂) * ρ = 0 :=
      logConeMap_injective hdata (by rw [hzero, map_zero])
    have hC : MvPolynomial.C (Ideal.Quotient.mk (RingHom.ker (algebraMap D (logGr x Y e M nY nE))) z₂)
        ≠ (0 : MvPolynomial (LogConeVar a nE) (logConeBase x Y e M nY nE)) := by
      rw [Ne, MvPolynomial.C_eq_zero, Ideal.Quotient.eq_zero_iff_mem]
      intro hmem
      apply hz₂
      have h := hker
      unfold logConeKer at h
      rw [← h]
      exact hmem
    have hρ0 : ρ = 0 := (mul_eq_zero.1 h0).resolve_left hC
    have hb0 : Ideal.Quotient.mk (Ideal.span {logVertexT x Y e M nY nE}) b = 0 := by
      rw [← hρ, hρ0, map_zero]
    exact hk (logPStarN_level_of_zero hM hw b hb hb0)

end LargeCharacteristic.Mixed

end

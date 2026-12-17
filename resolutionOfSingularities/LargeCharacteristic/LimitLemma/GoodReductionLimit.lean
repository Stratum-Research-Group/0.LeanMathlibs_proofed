import LargeCharacteristic.LimitLemma.GoodReductionExpansion
import LargeCharacteristic.Foundations.CentreIdeals

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries
open scoped ENNReal NNReal

universe u

namespace Setting

variable {p n : ℕ}

variable (S : Setting.{u} p n)

theorem goodRedLim_of_mem_idealL {Xc : Fin n → S.Lam} (hX : S.IsCoordinates Xc)
    (hL : ∀ i, 0 < S.centre.w i → Xc i ∈ S.idealL (S.centre.w i)) : S.HasGoodReduction := by
  have hev : ∀ i, 0 < S.centre.w i → S.ev (Xc i) = 0 := by
    intro i hi
    exact mem_seriesMaximalIdeal.1 (S.centre.ideal_le_seriesMaximalIdeal hi (hL i hi))
  refine ⟨Xc, hX, hev, ⟨S.recentred Xc, S.centre.w, S.isParameters_recentred hX,
    S.centre.nonneg⟩, rfl, rfl, ?_⟩
  apply Centre.Equiv.symm
  apply Centre.equiv_of_mem_ideal S.centre
  intro s
  by_cases hs : 0 < S.centre.w s
  · have h1 : S.recentred Xc s = S.io (Xc s) := by
      rw [recentred, hev s hs, map_zero, sub_zero]
    rw [h1]
    exact hL s hs
  · have h1 : S.centre.w s = 0 := le_antisymm (not_lt.1 hs) (S.centre.nonneg s)
    rw [h1, S.centre.ideal_of_nonpos le_rfl]
    trivial

def goodRedLim_lin (g : S.Lam) : Fin n → S.k := linearPart (S.red g)

theorem goodRedLim_lin_add (f g : S.Lam) :
    S.goodRedLim_lin (f + g) = S.goodRedLim_lin f + S.goodRedLim_lin g := by
  funext t
  simp [goodRedLim_lin, linearPart]

theorem goodRedLim_lin_sub (f g : S.Lam) :
    S.goodRedLim_lin (f - g) = S.goodRedLim_lin f - S.goodRedLim_lin g := by
  funext t
  simp [goodRedLim_lin, linearPart]

theorem goodRedLim_lin_smul (c : S.k) (g : S.Lam) :
    S.goodRedLim_lin (C (PowerSeries.C c) * g) = c • S.goodRedLim_lin g := by
  funext t
  simp [goodRedLim_lin, linearPart, red, coeff_C_mul]

theorem goodRedLim_red_mem_of_mem_max {g : S.Lam} (hg : g ∈ IsLocalRing.maximalIdeal S.Lam) :
    S.red g ∈ seriesMaximalIdeal (Fin n) S.k := by
  rw [mem_seriesMaximalIdeal, red, MvPowerSeries.constantCoeff_map]
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
    PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not] at hg
  exact hg

theorem goodRedLim_lin_mul_eq_zero {f g : S.Ser} (hf : f ∈ seriesMaximalIdeal (Fin n) S.k)
    (hg : g ∈ seriesMaximalIdeal (Fin n) S.k) : linearPart (f * g) = 0 := by
  classical
  funext t
  rw [linearPart, coeff_mul]
  refine Finset.sum_eq_zero fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  have hcases : q.1 = 0 ∨ q.2 = 0 := by
    by_contra h
    push Not at h
    have h1 := congrArg Finsupp.degree hq
    rw [map_add, Finsupp.degree_single] at h1
    have h2 : q.1.degree ≠ 0 := fun h0 => h.1 ((Finsupp.degree_eq_zero_iff _).1 h0)
    have h3 : q.2.degree ≠ 0 := fun h0 => h.2 ((Finsupp.degree_eq_zero_iff _).1 h0)
    omega
  rcases hcases with h | h
  · rw [h, coeff_zero_eq_constantCoeff_apply, mem_seriesMaximalIdeal.1 hf, zero_mul]
  · rw [h, coeff_zero_eq_constantCoeff_apply, mem_seriesMaximalIdeal.1 hg, mul_zero]

theorem goodRedLim_lin_of_mem_sq {g : S.Lam} (hg : g ∈ IsLocalRing.maximalIdeal S.Lam ^ 2) :
    S.goodRedLim_lin g = 0 := by
  rw [pow_two] at hg
  refine Submodule.mul_induction_on hg (fun x hx y hy => ?_) (fun x y hx hy => ?_)
  · rw [goodRedLim_lin, map_mul]
    exact S.goodRedLim_lin_mul_eq_zero (S.goodRedLim_red_mem_of_mem_max hx)
      (S.goodRedLim_red_mem_of_mem_max hy)
  · rw [goodRedLim_lin_add, hx, hy, add_zero]

def goodRedLim_W (a : ℝ) : Submodule S.k (Fin n → S.k) where
  carrier := {v | ∃ g ∈ S.idealL a, S.goodRedLim_lin g = v}
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, Ideal.add_mem _ hf hg, S.goodRedLim_lin_add f g⟩
  zero_mem' := ⟨0, Ideal.zero_mem _, by
    funext t
    simp [goodRedLim_lin, linearPart]⟩
  smul_mem' := by
    rintro c _ ⟨g, hg, rfl⟩
    exact ⟨C (PowerSeries.C c) * g, Ideal.mul_mem_left _ _ hg, S.goodRedLim_lin_smul c g⟩

theorem goodRedLim_W_anti {a b : ℝ} (h : a ≤ b) : S.goodRedLim_W b ≤ S.goodRedLim_W a := by
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨g, Ideal.comap_mono (S.centre.ideal_antitone h) hg, rfl⟩

theorem goodRedLim_greedy {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (N : ℕ) (U : ℕ → Submodule K V)
    (hmono : ∀ l j, l ≤ j → j < N → U l ≤ U j)
    (hrank : ∀ j, j < N → j < Module.finrank K (U j)) :
    ∃ v : Fin N → V, LinearIndependent K v ∧ ∀ j : Fin N, v j ∈ U j := by
  have key : ∀ m, m ≤ N → ∃ v : Fin m → V, LinearIndependent K v ∧ ∀ j : Fin m, v j ∈ U j := by
    intro m
    induction m with
    | zero => intro _; exact ⟨Fin.elim0, linearIndependent_empty_type, fun j => j.elim0⟩
    | succ m ih =>
      intro hm
      obtain ⟨v, hv, hvU⟩ := ih (by omega)
      have hle : Submodule.span K (Set.range v) ≤ U m := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        exact hmono j m (by omega) (by omega) (hvU j)
      have hnot : ¬ U m ≤ Submodule.span K (Set.range v) := by
        intro h
        have h1 := Submodule.finrank_mono h
        have h2 : Module.finrank K (Submodule.span K (Set.range v)) ≤ Fintype.card (Fin m) :=
          finrank_range_le_card (R := K) v
        have h3 := hrank m (by omega)
        simp only [Fintype.card_fin] at h2
        omega
      obtain ⟨x, hxU, hxs⟩ := SetLike.not_le_iff_exists.1 hnot
      refine ⟨Fin.snoc v x, (linearIndependent_finSnoc).2 ⟨hv, hxs⟩, fun j => ?_⟩
      refine Fin.lastCases ?_ (fun j => ?_) j
      · rw [Fin.snoc_last, Fin.val_last]
        exact hxU
      · rw [Fin.snoc_castSucc, Fin.val_castSucc]
        exact hvU j
  exact key N le_rfl

theorem goodRedLim_vectors {K : Type*} [Field K] (w : Fin n → ℝ)
    (W : ℝ → Submodule K (Fin n → K)) (hW : ∀ a b, a ≤ b → W b ≤ W a)
    (hrank : ∀ i, 0 < w i →
      (Finset.univ.filter fun j => w i ≤ w j).card ≤ Module.finrank K (W (w i))) :
    ∃ v : Fin n → (Fin n → K), LinearIndependent K v ∧ ∀ i, 0 < w i → v i ∈ W (w i) := by
  classical
  set σ := Tuple.sort fun i => -w i
  have hσ : Monotone ((fun i => -w i) ∘ σ) := Tuple.monotone_sort _
  have hanti : ∀ l j : Fin n, l ≤ j → w (σ j) ≤ w (σ l) := fun l j h => by
    have := hσ h
    simp only [Function.comp_apply] at this
    linarith
  let U : ℕ → Submodule K (Fin n → K) := fun j =>
    if h : j < n then (if 0 < w (σ ⟨j, h⟩) then W (w (σ ⟨j, h⟩)) else ⊤) else ⊤
  have hmono : ∀ l j, l ≤ j → j < n → U l ≤ U j := by
    intro l j hlj hj
    simp only [U, dif_pos hj, dif_pos (lt_of_le_of_lt hlj hj)]
    by_cases h2 : 0 < w (σ ⟨j, hj⟩)
    · have h1 : 0 < w (σ ⟨l, by omega⟩) := lt_of_lt_of_le h2 (hanti ⟨l, by omega⟩ ⟨j, hj⟩ hlj)
      rw [if_pos h1, if_pos h2]
      exact hW _ _ (hanti ⟨l, by omega⟩ ⟨j, hj⟩ hlj)
    · rw [if_neg h2]
      exact le_top
  have hrk : ∀ j, j < n → j < Module.finrank K (U j) := by
    intro j hj
    have hU : U j = if 0 < w (σ ⟨j, hj⟩) then W (w (σ ⟨j, hj⟩)) else ⊤ := dif_pos hj
    rw [hU]
    by_cases h1 : 0 < w (σ ⟨j, hj⟩)
    · rw [if_pos h1]
      have h2 := hrank _ h1
      have h3 : j + 1 ≤ (Finset.univ.filter fun i => w (σ ⟨j, hj⟩) ≤ w i).card := by
        have : (Finset.Iic (⟨j, hj⟩ : Fin n)).card = j + 1 := Fin.card_Iic _
        rw [← this]
        refine Finset.card_le_card_of_injOn σ (fun l hl => ?_) σ.injective.injOn
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
          Finset.coe_Iic, Set.mem_Iic] at hl ⊢
        exact hanti l ⟨j, hj⟩ hl
      omega
    · rw [if_neg h1, finrank_top, Module.finrank_fin_fun]
      exact hj
  obtain ⟨v, hv, hvU⟩ := goodRedLim_greedy n U hmono hrk
  refine ⟨v ∘ σ.symm, hv.comp _ σ.symm.injective, fun i hi => ?_⟩
  have h1 := hvU (σ.symm i)
  simp only [U, dif_pos (σ.symm i).2, Fin.eta, Equiv.apply_symm_apply, if_pos hi] at h1
  exact h1

theorem goodRedLim_mem_max_of_mem_idealL {a : ℝ} (ha : 0 < a) {g : S.Lam} (hg : g ∈ S.idealL a) :
    g ∈ IsLocalRing.maximalIdeal S.Lam := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have h1 : S.io g ∈ seriesMaximalIdeal (Fin n) S.K' := S.centre.ideal_le_seriesMaximalIdeal ha hg
  rw [seriesMaximalIdeal_eq, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h1
  exact h1 (hu.map S.io)

theorem goodRedLim_of_rank (hrank : ∀ i, 0 < S.centre.w i →
    (Finset.univ.filter fun j => S.centre.w i ≤ S.centre.w j).card ≤
      Module.finrank S.k (S.goodRedLim_W (S.centre.w i))) : S.HasGoodReduction := by
  classical
  obtain ⟨v, hv, hvW⟩ := goodRedLim_vectors S.centre.w S.goodRedLim_W
    (fun a b h => S.goodRedLim_W_anti h) hrank
  have hch : ∀ i, 0 < S.centre.w i → ∃ g ∈ S.idealL (S.centre.w i), S.goodRedLim_lin g = v i :=
    fun i hi => hvW i hi
  let lift : (Fin n → S.k) → S.Lam := fun u => ∑ j, C (PowerSeries.C (u j)) * X j
  have hredlift : ∀ u, S.red (lift u) = ∑ j, C (u j) * X j := by
    intro u
    simp [lift, red, map_sum]
  have hliftlin : ∀ u, S.goodRedLim_lin (lift u) = u := by
    intro u
    funext t
    rw [goodRedLim_lin, hredlift, linearPart, map_sum]
    simp only [coeff_C_mul, coeff_X]
    rw [Finset.sum_eq_single t]
    · simp
    · intro j _ hj
      rw [if_neg, mul_zero]
      intro h
      exact hj (Finsupp.single_left_injective one_ne_zero h).symm
    · simp
  let Xc : Fin n → S.Lam := fun i =>
    if hi : 0 < S.centre.w i then (hch i hi).choose else lift (v i)
  have hlin : ∀ i, S.goodRedLim_lin (Xc i) = v i := by
    intro i
    by_cases hi : 0 < S.centre.w i
    · simp only [Xc, dif_pos hi]
      exact (hch i hi).choose_spec.2
    · simp only [Xc, dif_neg hi]
      exact hliftlin _
  have hmax : ∀ i, S.red (Xc i) ∈ seriesMaximalIdeal (Fin n) S.k := by
    intro i
    by_cases hi : 0 < S.centre.w i
    · simp only [Xc, dif_pos hi]
      exact S.goodRedLim_red_mem_of_mem_max
        (S.goodRedLim_mem_max_of_mem_idealL hi (hch i hi).choose_spec.1)
    · simp only [Xc, dif_neg hi]
      rw [hredlift, mem_seriesMaximalIdeal, map_sum]
      simp
  have hX : S.IsCoordinates Xc := by
    refine ⟨hmax, ?_⟩
    have : (fun i => linearPart (S.red (Xc i))) = v := funext hlin
    rw [this]
    exact hv
  refine S.goodRedLim_of_mem_idealL hX fun i hi => ?_
  simp only [Xc, dif_pos hi]
  exact (hch i hi).choose_spec.1

theorem goodRedLim_mem_of_forall_sup_pow {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] (J : Ideal R) {g : R}
    (hg : ∀ N : ℕ, g ∈ J ⊔ IsLocalRing.maximalIdeal R ^ N) : g ∈ J := by
  have hK := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (R := R) (M := R ⧸ J)
    (IsLocalRing.maximalIdeal R) (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  have hmem : Ideal.Quotient.mk J g ∈
      (⨅ i : ℕ, IsLocalRing.maximalIdeal R ^ i • ⊤ : Submodule R (R ⧸ J)) := by
    rw [Submodule.mem_iInf]
    intro N
    obtain ⟨j, hj, x, hx, rfl⟩ := Submodule.mem_sup.1 (hg N)
    have e : Ideal.Quotient.mk J (j + x) = x • Ideal.Quotient.mk J 1 := by
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.2 hj, zero_add, Algebra.smul_def,
        Ideal.Quotient.algebraMap_eq, map_one, mul_one]
    rw [e]
    exact Submodule.smul_mem_smul hx Submodule.mem_top
  rw [hK, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hmem
  exact hmem

section Descent

variable {k : Type*} [Field k]

def goodRedLim_Ix (N : ℕ) : Finset (ℕ × (Fin n →₀ ℕ)) :=
  Finset.range N ×ˢ goodRedExp_lowDeg N

def goodRedLim_tau (N : ℕ) (g : MvPowerSeries (Fin n) (PowerSeries k)) :
    goodRedLim_Ix (n := n) N → k :=
  fun x => PowerSeries.coeff x.1.1 (coeff x.1.2 g)

theorem goodRedLim_tau_add (N : ℕ) (f g : MvPowerSeries (Fin n) (PowerSeries k)) :
    goodRedLim_tau N (f + g) = goodRedLim_tau N f + goodRedLim_tau N g := by
  funext x
  simp [goodRedLim_tau]

theorem goodRedLim_tau_smul (N : ℕ) (c : k) (g : MvPowerSeries (Fin n) (PowerSeries k)) :
    goodRedLim_tau N (C (PowerSeries.C c) * g) = c • goodRedLim_tau N g := by
  funext x
  simp [goodRedLim_tau, coeff_C_mul, PowerSeries.coeff_C_mul]

def goodRedLim_S (N : ℕ) (A : Ideal (MvPowerSeries (Fin n) (PowerSeries k))) :
    Submodule k (goodRedLim_Ix (n := n) N → k) where
  carrier := goodRedLim_tau N '' A
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, A.add_mem hf hg, goodRedLim_tau_add N f g⟩
  zero_mem' := ⟨0, A.zero_mem, by funext x; simp [goodRedLim_tau]⟩
  smul_mem' := by
    rintro c _ ⟨g, hg, rfl⟩
    exact ⟨C (PowerSeries.C c) * g, A.mul_mem_left _ hg, goodRedLim_tau_smul N c g⟩

theorem goodRedLim_S_mono (N : ℕ) {A A' : Ideal (MvPowerSeries (Fin n) (PowerSeries k))}
    (h : A ≤ A') : goodRedLim_S N A ≤ goodRedLim_S N A' := by
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨g, h hg, rfl⟩

theorem goodRedLim_stabilize (N : ℕ) (A : ℕ → Ideal (MvPowerSeries (Fin n) (PowerSeries k)))
    (hA : Antitone A) : ∃ M0, ∀ M, M0 ≤ M → goodRedLim_S N (A M) = goodRedLim_S N (A M0) := by
  let f : ℕ → ℕ := fun M => Module.finrank k (goodRedLim_S N (A M))
  refine ⟨Function.argmin f, fun M hM => ?_⟩
  apply Submodule.eq_of_le_of_finrank_eq (goodRedLim_S_mono N (hA hM))
  exact le_antisymm (Submodule.finrank_mono (goodRedLim_S_mono N (hA hM)))
    (Function.argmin_le f M)

theorem goodRedLim_X_pow_prod_mem {R : Type*} [CommRing R] [IsLocalRing R] (d : Fin n →₀ ℕ) :
    (monomial d (1 : R) : MvPowerSeries (Fin n) R) ∈
      IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) R) ^ d.degree := by
  classical
  rw [goodRedExp_monomial_eq_prod, Finsupp.degree_eq_sum]
  have hX : ∀ i, (X i : MvPowerSeries (Fin n) R) ∈ IsLocalRing.maximalIdeal _ := by
    intro i
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
      constantCoeff_X]
    exact not_isUnit_zero
  have : ∀ s : Finset (Fin n), ∏ i ∈ s, (X i : MvPowerSeries (Fin n) R) ^ d i ∈
      IsLocalRing.maximalIdeal _ ^ (∑ i ∈ s, d i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hX a) _) ih
  exact this Finset.univ

theorem goodRedLim_ker_tau (N : ℕ) {g : MvPowerSeries (Fin n) (PowerSeries k)}
    (hg : goodRedLim_tau N g = 0) :
    g ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) (PowerSeries k)) ^ N := by
  classical
  set m := IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) (PowerSeries k))
  have hdiv : ∀ e : Fin n →₀ ℕ, e.degree < N → PowerSeries.X ^ N ∣ coeff e g := by
    intro e he
    rw [PowerSeries.X_pow_dvd_iff]
    intro i hi
    have := congrFun hg ⟨(i, e), Finset.mem_product.2 ⟨Finset.mem_range.2 hi,
      goodRedExp_mem_lowDeg he⟩⟩
    simpa [goodRedLim_tau] using this
  let Q' : MvPowerSeries (Fin n) (PowerSeries k) := fun e =>
    if he : e.degree < N then (hdiv e he).choose else 0
  let Q : MvPowerSeries (Fin n) (PowerSeries k) := C (PowerSeries.X ^ N) * Q'
  have hQ : ∀ e, coeff e Q = if e.degree < N then coeff e g else 0 := by
    intro e
    simp only [Q, coeff_C_mul]
    by_cases he : e.degree < N
    · rw [if_pos he]
      show PowerSeries.X ^ N * (if he : e.degree < N then (hdiv e he).choose else 0) = _
      rw [dif_pos he]
      exact (hdiv e he).choose_spec.symm
    · rw [if_neg he]
      show PowerSeries.X ^ N * (if he : e.degree < N then (hdiv e he).choose else 0) = _
      rw [dif_neg he, mul_zero]
  have hP : g - Q ∈ m ^ N := by
    have hspan := goodRedExp_mem_span_monomial (U := {d : Fin n →₀ ℕ | N ≤ d.degree}) (g - Q)
      (fun e he => by
        by_contra hlt
        simp only [Set.mem_ofPred_eq, not_le] at hlt
        apply he
        rw [map_sub, hQ, if_pos hlt, sub_self])
    refine (Ideal.span_le.2 ?_) hspan
    rintro _ ⟨d, hd, rfl⟩
    exact Ideal.pow_le_pow_right hd (goodRedLim_X_pow_prod_mem d)
  have hQm : Q ∈ m ^ N := by
    refine Ideal.mul_mem_right _ _ ?_
    rw [map_pow]
    refine Ideal.pow_mem_pow ?_ N
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
      constantCoeff_C, PowerSeries.isUnit_iff_constantCoeff]
    simp
  have : g = (g - Q) + Q := by ring
  rw [this]
  exact Ideal.add_mem _ hP hQm

end Descent

section Descent2

variable {k : Type*} [Field k]

theorem goodRedLim_mem_lowDeg_iff {N : ℕ} {e : Fin n →₀ ℕ} :
    e ∈ goodRedExp_lowDeg N ↔ e.degree < N :=
  ⟨fun h => (Finset.mem_filter.1 h).2, goodRedExp_mem_lowDeg⟩

theorem goodRedLim_Ix_mono {N N' : ℕ} (h : N ≤ N') {x : ℕ × (Fin n →₀ ℕ)}
    (hx : x ∈ goodRedLim_Ix (n := n) N) : x ∈ goodRedLim_Ix (n := n) N' := by
  rw [goodRedLim_Ix, Finset.mem_product, Finset.mem_range, goodRedLim_mem_lowDeg_iff] at hx ⊢
  omega

theorem goodRedLim_mem_Ix_max (i : ℕ) (e : Fin n →₀ ℕ) :
    (i, e) ∈ goodRedLim_Ix (n := n) (max i e.degree + 2) :=
  Finset.mk_mem_product (Finset.mem_range.2 (by omega)) (goodRedLim_mem_lowDeg_iff.2 (by omega))

theorem goodRedLim_tau_sub (N : ℕ) (f g : MvPowerSeries (Fin n) (PowerSeries k)) :
    goodRedLim_tau N (f - g) = goodRedLim_tau N f - goodRedLim_tau N g := by
  funext x
  simp [goodRedLim_tau]

theorem goodRedLim_descend_linear (A : ℕ → Ideal (MvPowerSeries (Fin n) (PowerSeries k)))
    (hA : Antitone A) (B : Ideal (MvPowerSeries (Fin n) (PowerSeries k)))
    (hB : ∀ g, (∀ M, g ∈ A M) → g ∈ B) :
    ∃ M0, ∀ g ∈ A M0, ∃ h ∈ B, goodRedLim_tau 2 g = goodRedLim_tau 2 h := by
  classical
  choose Mst hst using fun N => goodRedLim_stabilize (n := n) N A hA
  let T : ∀ N, Submodule k (goodRedLim_Ix (n := n) N → k) := fun N => goodRedLim_S N (A (Mst N))
  have hsub : ∀ N M, T N ≤ goodRedLim_S N (A M) := fun N M => by
    have h1 := hst N (max M (Mst N)) (le_max_right _ _)
    show goodRedLim_S N (A (Mst N)) ≤ _
    rw [← h1]
    exact goodRedLim_S_mono N (hA (le_max_left _ _))
  have hsurj : ∀ N (s : goodRedLim_Ix (n := n) N → k), s ∈ T N → ∃ s' ∈ T (N + 1),
      ∀ x : goodRedLim_Ix (n := n) N, s x = s' ⟨x.1, goodRedLim_Ix_mono (Nat.le_succ N) x.2⟩ := by
    intro N s hs
    have h1 : s ∈ goodRedLim_S N (A (max (Mst N) (Mst (N + 1)))) := by
      rw [hst N _ (le_max_left _ _)]
      exact hs
    obtain ⟨h, hh, rfl⟩ := h1
    refine ⟨goodRedLim_tau (N + 1) h, ?_, fun x => rfl⟩
    show _ ∈ goodRedLim_S (N + 1) (A (Mst (N + 1)))
    rw [← hst (N + 1) (max (Mst N) (Mst (N + 1))) (le_max_right _ _)]
    exact ⟨h, hh, rfl⟩
  refine ⟨Mst 2, fun g hg => ?_⟩
  let u : (j : ℕ) → {s : goodRedLim_Ix (n := n) (j + 2) → k // s ∈ T (j + 2)} := fun j =>
    Nat.rec (motive := fun j => {s : goodRedLim_Ix (n := n) (j + 2) → k // s ∈ T (j + 2)})
      ⟨goodRedLim_tau 2 g, ⟨g, hg, rfl⟩⟩
      (fun j uj => ⟨(hsurj (j + 2) uj.1 uj.2).choose, (hsurj (j + 2) uj.1 uj.2).choose_spec.1⟩) j
  have hcomp : ∀ j (x : goodRedLim_Ix (n := n) (j + 2)),
      (u j).1 x = (u (j + 1)).1 ⟨x.1, goodRedLim_Ix_mono (by omega) x.2⟩ := fun j x =>
    (hsurj (j + 2) (u j).1 (u j).2).choose_spec.2 x
  have hcomp' : ∀ j j' (_ : j ≤ j') (x : goodRedLim_Ix (n := n) (j + 2)),
      (u j).1 x = (u j').1 ⟨x.1, goodRedLim_Ix_mono (by omega) x.2⟩ := by
    intro j j' hjj'
    induction j', hjj' using Nat.le_induction with
    | base => intro x; rfl
    | succ j' hj' ih =>
      intro x
      rw [ih x, hcomp j' _]
  let G : MvPowerSeries (Fin n) (PowerSeries k) := fun e => PowerSeries.mk fun i =>
    (u (max i e.degree)).1 ⟨(i, e), goodRedLim_mem_Ix_max i e⟩
  have hG : ∀ j (x : goodRedLim_Ix (n := n) (j + 2)), goodRedLim_tau (j + 2) G x = (u j).1 x := by
    intro j x
    obtain ⟨⟨i, e⟩, hx⟩ := x
    have hGc : goodRedLim_tau (j + 2) G ⟨(i, e), hx⟩ =
        (u (max i e.degree)).1 ⟨(i, e), goodRedLim_mem_Ix_max i e⟩ := by
      show PowerSeries.coeff i (G e) = _
      exact PowerSeries.coeff_mk _ _
    rw [hGc, hcomp' (max i e.degree) (max (max i e.degree) j) (le_max_left _ _),
      hcomp' j (max (max i e.degree) j) (le_max_right _ _)]
  have hGA : ∀ M, G ∈ A M := by
    intro M
    refine goodRedLim_mem_of_forall_sup_pow (A M) fun N => ?_
    obtain ⟨h, hh, hhu⟩ := hsub (N + 2) M (u N).2
    have h1 : goodRedLim_tau (N + 2) (G - h) = 0 := by
      rw [goodRedLim_tau_sub, hhu]
      funext x
      rw [Pi.sub_apply, hG N x, sub_self]
      rfl
    have h2 := goodRedLim_ker_tau (N + 2) h1
    have h3 : G = h + (G - h) := by ring
    rw [h3]
    exact Submodule.mem_sup.2 ⟨h, hh, G - h, Ideal.pow_le_pow_right (by omega) h2, rfl⟩
  refine ⟨G, hB G hGA, ?_⟩
  funext x
  exact (hG 0 x).symm

end Descent2

theorem goodRedLim_sort_le (be w : Fin n → ℝ)
    (hcard : ∀ t : ℝ, (Finset.univ.filter fun l => t ≤ be l).card ≤
      (Finset.univ.filter fun i => t ≤ w i).card) (j : Fin n) :
    be (Tuple.sort be j) ≤ w (Tuple.sort w j) := by
  classical
  set σb := Tuple.sort be
  set σw := Tuple.sort w
  have hmb : Monotone (be ∘ σb) := Tuple.monotone_sort be
  have hmw : Monotone (w ∘ σw) := Tuple.monotone_sort w
  have hcardj : (Finset.univ.filter fun i : Fin n => j ≤ i).card =
      (Finset.univ.filter fun i : Fin n => j < i).card + 1 := by
    have e : (Finset.univ.filter fun i : Fin n => j ≤ i) =
        insert j (Finset.univ.filter fun i : Fin n => j < i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h
        rcases eq_or_lt_of_le h with h | h
        · exact Or.inl h.symm
        · exact Or.inr h
      · rintro (h | h)
        · exact h ▸ le_rfl
        · exact h.le
    rw [e, Finset.card_insert_of_notMem (by simp)]
  by_contra hlt
  push Not at hlt
  set t := be (σb j)
  have h1 : (Finset.univ.filter fun i : Fin n => j ≤ i).card ≤
      (Finset.univ.filter fun l => t ≤ be l).card := by
    refine Finset.card_le_card_of_injOn σb (fun i hi => ?_) (σb.injective.injOn)
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
    exact hmb hi
  have h2 : (Finset.univ.filter fun i => t ≤ w i).card ≤
      (Finset.univ.filter fun i : Fin n => j < i).card := by
    refine Finset.card_le_card_of_injOn σw.symm (fun i hi => ?_) (σw.symm.injective.injOn)
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
    by_contra hji
    push Not at hji
    have h3 : w (σw (σw.symm i)) ≤ w (σw j) := hmw hji
    simp only [Equiv.apply_symm_apply] at h3
    linarith
  have := hcard t
  omega

theorem goodRedLim_count (be w : Fin n → ℝ)
    (hcard : ∀ t : ℝ, (Finset.univ.filter fun l => t ≤ be l).card ≤
      (Finset.univ.filter fun i => t ≤ w i).card)
    (a Δ : ℝ) (hΔ : ∑ i, w i - ∑ l, be l ≤ Δ) :
    (Finset.univ.filter fun i => a ≤ w i).card ≤ (Finset.univ.filter fun l => a - Δ ≤ be l).card := by
  classical
  set σb := Tuple.sort be
  set σw := Tuple.sort w
  have hle := goodRedLim_sort_le be w hcard
  have hterm : ∀ j, w (σw j) - be (σb j) ≤ Δ := by
    intro j
    have hsum : ∑ j, (w (σw j) - be (σb j)) = ∑ i, w i - ∑ l, be l := by
      rw [Finset.sum_sub_distrib, Equiv.sum_comp σw w, Equiv.sum_comp σb be]
    have := Finset.single_le_sum (f := fun j => w (σw j) - be (σb j))
      (fun j _ => sub_nonneg.2 (hle j)) (Finset.mem_univ j)
    linarith
  refine Finset.card_le_card_of_injOn (fun i => σb (σw.symm i)) (fun i hi => ?_)
    ((σb.injective.comp σw.symm.injective).injOn)
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
  have := hterm (σw.symm i)
  simp only [Equiv.apply_symm_apply] at this
  linarith

theorem goodRedLim_gap (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (a : ℝ) (ha : 0 < a) :
    ∃ γ > 0, ∀ b : Fin n →₀ ℕ, exponentWeight w b < a → exponentWeight w b ≤ a - γ := by
  classical
  have hfin := Centre.finite_exponentWeight_le w hw a
  set F := hfin.toFinset.filter (· < a)
  by_cases hF : F.Nonempty
  · refine ⟨a - F.max' hF, ?_, fun b hb => ?_⟩
    · have := (Finset.mem_filter.1 (F.max'_mem hF)).2
      linarith
    · have hmem : exponentWeight w b ∈ F := Finset.mem_filter.2
        ⟨hfin.mem_toFinset.2 ⟨⟨b, rfl⟩, hb.le⟩, hb⟩
      have := F.le_max' _ hmem
      linarith
  · refine ⟨a, ha, fun b hb => ?_⟩
    exfalso
    exact hF ⟨_, Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 ⟨⟨b, rfl⟩, hb.le⟩, hb⟩⟩

end Setting

end LimitLemma

end LargeCharacteristic

end

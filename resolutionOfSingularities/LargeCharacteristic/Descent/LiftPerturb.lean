import LargeCharacteristic.Descent.Defs
import LargeCharacteristic.Descent.LiftProjection
import LargeCharacteristic.LocalInvariant.RootIdeal
import LargeCharacteristic.LocalInvariant.AdmissibleParameters
import LargeCharacteristic.LocalInvariant.Multiplicity
import LargeCharacteristic.LocalInvariant.Admissible
import LargeCharacteristic.Foundations.CoefficientFields
import LargeCharacteristic.CentreIdealFacts

noncomputable section

namespace LargeCharacteristic

namespace Descent

open IsLocalRing MvPowerSeries

open IsLocalRing

section Filtration

variable {O : Type*} [CommRing O] {m e : ℕ}

def liftPerturb_fil (x : Fin m → O) (Y : Fin e → O) (w : Fin e → ℝ) (a : ℝ) : Ideal O :=
  Ideal.span (Set.range x) ⊔ weightedMonomialIdeal Y w a

theorem liftPerturb_prod_add (Y : Fin e → O) (b c : Fin e →₀ ℕ) :
    ∏ j, Y j ^ (b + c) j = (∏ j, Y j ^ b j) * ∏ j, Y j ^ c j := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by rw [Finsupp.add_apply, pow_add]

theorem liftPerturb_wmi_mul (Y : Fin e → O) (w : Fin e → ℝ) (a b : ℝ) :
    weightedMonomialIdeal Y w a * weightedMonomialIdeal Y w b ≤
      weightedMonomialIdeal Y w (a + b) := by
  rw [weightedMonomialIdeal, weightedMonomialIdeal, Ideal.span_mul_span', Ideal.span_le]
  rintro _ ⟨_, ⟨b₁, h₁, rfl⟩, _, ⟨b₂, h₂, rfl⟩, rfl⟩
  refine Ideal.subset_span ⟨b₁ + b₂, ?_, liftPerturb_prod_add Y b₁ b₂⟩
  have : ∑ j, ((b₁ + b₂) j : ℝ) * w j = ∑ j, (b₁ j : ℝ) * w j + ∑ j, (b₂ j : ℝ) * w j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by push_cast [Finsupp.add_apply]; ring
  rw [this]
  linarith

theorem liftPerturb_wmi_antitone (Y : Fin e → O) (w : Fin e → ℝ) :
    Antitone (weightedMonomialIdeal Y w) := fun _ _ h =>
  Ideal.span_mono fun _ ⟨b, hb, hg⟩ => ⟨b, h.trans hb, hg⟩

theorem liftPerturb_wmi_of_nonpos (Y : Fin e → O) (w : Fin e → ℝ) {a : ℝ} (ha : a ≤ 0) :
    weightedMonomialIdeal Y w a = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  exact Ideal.subset_span ⟨0, by simpa using ha, by simp⟩

theorem liftPerturb_prod_single (Y : Fin e → O) (j : Fin e) :
    ∏ k, Y k ^ (Finsupp.single j 1 : Fin e →₀ ℕ) k = Y j := by
  classical
  rw [Finset.prod_eq_single j (fun k _ hk => by rw [Finsupp.single_eq_of_ne hk, pow_zero])
    (fun h => absurd (Finset.mem_univ j) h), Finsupp.single_eq_same, pow_one]

theorem liftPerturb_Y_mem_wmi (Y : Fin e → O) (w : Fin e → ℝ) (j : Fin e) :
    Y j ∈ weightedMonomialIdeal Y w (w j) := by
  classical
  refine Ideal.subset_span ⟨Finsupp.single j 1, le_of_eq ?_, liftPerturb_prod_single Y j⟩
  rw [Finset.sum_eq_single j (fun k _ hk => by rw [Finsupp.single_eq_of_ne hk]; simp)
    (fun h => absurd (Finset.mem_univ j) h)]
  simp

theorem liftPerturb_wmi_le_span (Y : Fin e → O) (w : Fin e → ℝ) {a : ℝ}
    (ha : 0 < a) : weightedMonomialIdeal Y w a ≤ Ideal.span (Set.range Y) := by
  classical
  rw [weightedMonomialIdeal, Ideal.span_le]
  rintro _ ⟨b, hb, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, b j ≠ 0 := by
    by_contra h
    push Not at h
    have : ∑ j, (b j : ℝ) * w j = 0 := Finset.sum_eq_zero fun j _ => by rw [h j]; simp
    linarith
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  refine Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_range_self j)) _
    (Nat.pos_of_ne_zero hj))

variable (x : Fin m → O) (Y : Fin e → O) (w : Fin e → ℝ)

theorem liftPerturb_fil_mul (a b : ℝ) :
    liftPerturb_fil x Y w a * liftPerturb_fil x Y w b ≤ liftPerturb_fil x Y w (a + b) := by
  unfold liftPerturb_fil
  rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
  refine sup_le (sup_le (le_sup_of_le_left Ideal.mul_le_left)
    (le_sup_of_le_left Ideal.mul_le_left)) (sup_le (le_sup_of_le_left Ideal.mul_le_right)
    (le_sup_of_le_right (liftPerturb_wmi_mul Y w a b)))

theorem liftPerturb_fil_antitone : Antitone (liftPerturb_fil x Y w) := fun _ _ h =>
  sup_le_sup_left (liftPerturb_wmi_antitone Y w h) _

theorem liftPerturb_fil_of_nonpos {a : ℝ} (ha : a ≤ 0) : liftPerturb_fil x Y w a = ⊤ := by
  unfold liftPerturb_fil
  rw [liftPerturb_wmi_of_nonpos Y w ha, sup_top_eq]

theorem liftPerturb_x_mem_fil (i : Fin m) (a : ℝ) : x i ∈ liftPerturb_fil x Y w a :=
  Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)

theorem liftPerturb_Y_mem_fil (j : Fin e) : Y j ∈ liftPerturb_fil x Y w (w j) :=
  Ideal.mem_sup_right (liftPerturb_Y_mem_wmi Y w j)

theorem liftPerturb_fil_le_span {a : ℝ} (ha : 0 < a) :
    liftPerturb_fil x Y w a ≤ Ideal.span (Set.range x ∪ Set.range Y) :=
  sup_le (Ideal.span_mono Set.subset_union_left)
    ((liftPerturb_wmi_le_span Y w ha).trans (Ideal.span_mono Set.subset_union_right))

end Filtration

section Perturb

variable {O : Type*} [CommRing O]

def liftPerturb_close (F : ℝ → Ideal O) (M : Ideal O) (c : ℝ) (u u' : O) : Prop :=
  u ∈ F c ∧ u' ∈ F c ∧ u - u' ∈ M * F c

theorem liftPerturb_close_mul {F : ℝ → Ideal O} (hF : ∀ a b, F a * F b ≤ F (a + b))
    {M : Ideal O} {c d : ℝ} {u u' v v' : O} (h₁ : liftPerturb_close F M c u u')
    (h₂ : liftPerturb_close F M d v v') : liftPerturb_close F M (c + d) (u * v) (u' * v') := by
  obtain ⟨hu, hu', hd₁⟩ := h₁
  obtain ⟨hv, hv', hd₂⟩ := h₂
  refine ⟨hF c d (Ideal.mul_mem_mul hu hv), hF c d (Ideal.mul_mem_mul hu' hv'), ?_⟩
  have e1 : u * v - u' * v' = u * (v - v') + (u - u') * v' := by ring
  rw [e1]
  refine Ideal.add_mem _ ?_ ?_
  · have : u * (v - v') ∈ F c * (M * F d) := Ideal.mul_mem_mul hu hd₂
    rw [mul_left_comm] at this
    exact Ideal.mul_mono_right (hF c d) this
  · have : (u - u') * v' ∈ M * F c * F d := Ideal.mul_mem_mul hd₁ hv'
    rw [mul_assoc] at this
    exact Ideal.mul_mono_right (hF c d) this

theorem liftPerturb_close_one {F : ℝ → Ideal O} (hF0 : F 0 = ⊤) (M : Ideal O) :
    liftPerturb_close F M 0 1 1 :=
  ⟨hF0 ▸ Submodule.mem_top, hF0 ▸ Submodule.mem_top, by rw [sub_self]; exact Ideal.zero_mem _⟩

theorem liftPerturb_close_pow {F : ℝ → Ideal O} (hF : ∀ a b, F a * F b ≤ F (a + b))
    (hF0 : F 0 = ⊤) {M : Ideal O} {c : ℝ} {u u' : O} (h : liftPerturb_close F M c u u') :
    ∀ n : ℕ, liftPerturb_close F M (n * c) (u ^ n) (u' ^ n)
  | 0 => by simpa using liftPerturb_close_one hF0 M
  | n + 1 => by
    have := liftPerturb_close_mul hF (liftPerturb_close_pow hF hF0 h n) h
    rw [pow_succ, pow_succ]
    convert this using 2
    push_cast
    ring

theorem liftPerturb_close_prod {F : ℝ → Ideal O} (hF : ∀ a b, F a * F b ≤ F (a + b))
    (hF0 : F 0 = ⊤) {M : Ideal O} {e : ℕ} {c : Fin e → ℝ} {u u' : Fin e → O}
    (h : ∀ j, liftPerturb_close F M (c j) (u j) (u' j)) (b : Fin e →₀ ℕ) :
    liftPerturb_close F M (∑ j, (b j : ℝ) * c j) (∏ j, u j ^ b j) (∏ j, u' j ^ b j) := by
  classical
  have key : ∀ t : Finset (Fin e), liftPerturb_close F M (∑ j ∈ t, (b j : ℝ) * c j)
      (∏ j ∈ t, u j ^ b j) (∏ j ∈ t, u' j ^ b j) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using liftPerturb_close_one hF0 M
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
      exact liftPerturb_close_mul hF (liftPerturb_close_pow hF hF0 (h a) (b a)) ih
  exact key Finset.univ

end Perturb

section Nakayama

variable {D : Type*} [CommRing D] [IsLocalRing D] [IsNoetherianRing D]

theorem liftPerturb_nakayama {N N' : Ideal D} (h : N ≤ N' ⊔ maximalIdeal D * N) : N ≤ N' :=
  Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian N)
    (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]) h

end Nakayama

section Append

variable {e f : ℕ}

theorem liftPerturb_range_append {α : Type*} (Y : Fin e → α) (u : Fin f → α) :
    Set.range (Fin.append Y u) = Set.range Y ∪ Set.range u := by
  ext z
  constructor
  · rintro ⟨s, rfl⟩
    induction s using Fin.addCases with
    | left j => exact Or.inl ⟨j, (Fin.append_left Y u j).symm⟩
    | right k => exact Or.inr ⟨k, (Fin.append_right Y u k).symm⟩
  · rintro (⟨j, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨Fin.castAdd f j, Fin.append_left Y u j⟩
    · exact ⟨Fin.natAdd e k, Fin.append_right Y u k⟩

def liftPerturb_wt (W : Fin e → ℝ) (η : ℝ) : Fin (e + f) → ℝ :=
  Fin.append W fun _ => η

theorem liftPerturb_wt_nonneg {W : Fin e → ℝ} (hW : ∀ j, 0 ≤ W j) {η : ℝ} (hη : 0 ≤ η) :
    ∀ s, 0 ≤ liftPerturb_wt (f := f) W η s := by
  intro s
  induction s using Fin.addCases with
  | left j => rw [liftPerturb_wt, Fin.append_left]; exact hW j
  | right k => rw [liftPerturb_wt, Fin.append_right]; exact hη

theorem liftPerturb_wt_left (W : Fin e → ℝ) (η : ℝ) (j : Fin e) :
    liftPerturb_wt (f := f) W η (Fin.castAdd f j) = W j := by
  rw [liftPerturb_wt, Fin.append_left]

theorem liftPerturb_wt_right (W : Fin e → ℝ) (η : ℝ) (k : Fin f) :
    liftPerturb_wt (f := f) W η (Fin.natAdd e k) = η := by
  rw [liftPerturb_wt, Fin.append_right]

theorem liftPerturb_weight (W : Fin e → ℝ) (η : ℝ) (b : Fin (e + f) →₀ ℕ) :
    exponentWeight (liftPerturb_wt W η) b =
      ∑ j, (b (Fin.castAdd f j) : ℝ) * W j + η * ∑ k, (b (Fin.natAdd e k) : ℝ) := by
  rw [exponentWeight, Fin.sum_univ_add, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by rw [liftPerturb_wt_left]
  · exact Finset.sum_congr rfl fun k _ => by rw [liftPerturb_wt_right, mul_comm]

def liftPerturb_ext (b : Fin e →₀ ℕ) : Fin (e + f) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.append (⇑b) fun _ => 0)

theorem liftPerturb_ext_left (b : Fin e →₀ ℕ) (j : Fin e) :
    liftPerturb_ext (f := f) b (Fin.castAdd f j) = b j := by
  simp [liftPerturb_ext]

theorem liftPerturb_ext_right (b : Fin e →₀ ℕ) (k : Fin f) :
    liftPerturb_ext (f := f) b (Fin.natAdd e k) = 0 := by
  simp [liftPerturb_ext]

def liftPerturb_res (b : Fin (e + f) →₀ ℕ) : Fin e →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => b (Fin.castAdd f j)

theorem liftPerturb_res_apply (b : Fin (e + f) →₀ ℕ) (j : Fin e) :
    liftPerturb_res b j = b (Fin.castAdd f j) := by
  simp [liftPerturb_res]

end Append

section MapIdeal

variable {κ S : Type*} [Field κ] [CommRing S] {e f : ℕ}

theorem liftPerturb_map_familyMonomial (Φ : MvPowerSeries (Fin (e + f)) κ →+* S) (Y : Fin e → S)
    (u : Fin f → S) (hΦX : ∀ s, Φ (X s) = Fin.append Y u s) (b : Fin (e + f) →₀ ℕ) :
    Φ (familyMonomial X b) =
      (∏ j, Y j ^ b (Fin.castAdd f j)) * ∏ k, u k ^ b (Fin.natAdd e k) := by
  rw [familyMonomial, map_prod, Fin.prod_univ_add]
  congr 1
  · exact Finset.prod_congr rfl fun j _ => by rw [map_pow, hΦX, Fin.append_left]
  · exact Finset.prod_congr rfl fun k _ => by rw [map_pow, hΦX, Fin.append_right]

theorem liftPerturb_map_ideal (Φ : MvPowerSeries (Fin (e + f)) κ →+* S) (Y : Fin e → S)
    (u : Fin f → S) (hΦX : ∀ s, Φ (X s) = Fin.append Y u s) (W : Fin e → ℝ)
    (hW : ∀ j, 0 ≤ W j) (a : ℝ) :
    ((Centre.standard (k := κ) (liftPerturb_wt W 0) (liftPerturb_wt_nonneg hW le_rfl)).ideal
      a).map Φ = weightedMonomialIdeal Y W a := by
  refine le_antisymm ?_ ?_
  · rw [Centre.ideal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    change Φ (familyMonomial X b) ∈ _
    rw [liftPerturb_map_familyMonomial Φ Y u hΦX b]
    refine Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨liftPerturb_res b, ?_, ?_⟩)
    · have hb' : a ≤ exponentWeight (liftPerturb_wt W 0) b := hb
      rw [liftPerturb_weight, zero_mul, add_zero] at hb'
      simpa only [liftPerturb_res_apply] using hb'
    · exact Finset.prod_congr rfl fun j _ => by rw [liftPerturb_res_apply]
  · rw [weightedMonomialIdeal, Ideal.span_le]
    rintro _ ⟨b, hb, rfl⟩
    have hmem := Ideal.mem_map_of_mem Φ ((Centre.standard (k := κ) (liftPerturb_wt W 0)
      (liftPerturb_wt_nonneg hW le_rfl)).familyMonomial_mem_ideal
      (b := liftPerturb_ext (f := f) b) (a := a) ?_)
    · change Φ (familyMonomial X (liftPerturb_ext b)) ∈ _ at hmem
      rw [liftPerturb_map_familyMonomial Φ Y u hΦX] at hmem
      refine SetLike.mem_coe.2 ?_
      simpa only [liftPerturb_ext_left, liftPerturb_ext_right, pow_zero, Finset.prod_const_one,
        mul_one] using hmem
    · change a ≤ exponentWeight (liftPerturb_wt W 0) (liftPerturb_ext b)
      rw [liftPerturb_weight, zero_mul, add_zero]
      simpa only [liftPerturb_ext_left] using hb

theorem liftPerturb_limit (W : Fin e → ℝ) (hW : ∀ j, 0 ≤ W j) (a : ℝ)
    (h : MvPowerSeries (Fin (e + f)) κ)
    (hh : ∀ η : ℝ, ∀ hη : 0 < η, η ≤ 1 → h ∈ (Centre.standard (k := κ) (liftPerturb_wt W η)
      (liftPerturb_wt_nonneg hW hη.le)).ideal a) :
    h ∈ (Centre.standard (k := κ) (liftPerturb_wt W 0) (liftPerturb_wt_nonneg hW le_rfl)).ideal a := by
  classical
  have key : ∀ (η : ℝ) (hη : 0 ≤ η), (Centre.standard (k := κ) (liftPerturb_wt W η)
      (liftPerturb_wt_nonneg hW hη)).ideal a = Ideal.span ((fun b => (monomial b (1 : κ) :
        MvPowerSeries (Fin (e + f)) κ)) '' {b | a ≤ exponentWeight (liftPerturb_wt W η) b}) := by
    intro η hη
    rw [Centre.ideal]
    congr 1
    ext g
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b, hb, (centreIdeal_prod_X_pow b).symm⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b, hb, centreIdeal_prod_X_pow b⟩
  have hup : ∀ (η : ℝ), 0 ≤ η → ∀ b c : Fin (e + f) →₀ ℕ,
      b ∈ {b | a ≤ exponentWeight (liftPerturb_wt W η) b} → b ≤ c →
        c ∈ {b | a ≤ exponentWeight (liftPerturb_wt W η) b} := by
    intro η hη b c hb hbc
    show a ≤ exponentWeight _ c
    refine le_trans (show a ≤ exponentWeight _ b from hb) (Finset.sum_le_sum fun s _ => ?_)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hbc s) (liftPerturb_wt_nonneg hW hη s)
  rw [key 0 le_rfl, centreIdeal_mem_span_monomial_iff (hup 0 le_rfl)]
  intro b hb
  have hall : ∀ η : ℝ, 0 < η → η ≤ 1 → a ≤ exponentWeight (liftPerturb_wt W η) b := by
    intro η hη hη1
    have := hh η hη hη1
    rw [key η hη.le, centreIdeal_mem_span_monomial_iff (hup η hη.le)] at this
    exact this b hb
  show a ≤ exponentWeight (liftPerturb_wt W 0) b
  rw [liftPerturb_weight, zero_mul, add_zero]
  set B : ℝ := ∑ k, (b (Fin.natAdd e k) : ℝ) with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun k _ => Nat.cast_nonneg _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set η : ℝ := min 1 (ε / (B + 1)) with hη
  have hηpos : 0 < η := lt_min one_pos (div_pos hε (by linarith))
  have h1 := hall η hηpos (min_le_left _ _)
  rw [liftPerturb_weight] at h1
  have h2 : η * B ≤ ε := by
    have h3 : η ≤ ε / (B + 1) := min_le_right _ _
    have h4 : η * B ≤ ε / (B + 1) * B := mul_le_mul_of_nonneg_right h3 hB0
    have h5 : ε / (B + 1) * B ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  linarith

end MapIdeal

section Valuation

theorem liftPerturb_newton {Ω : Type*} [Field Ω] (ν : RealValuation Ω) {μ : ℕ} (θ : Ω)
    (a : ℕ → Ω) {ρ : ℝ} (ha : ∀ l, 1 ≤ l → l ≤ μ → (((l : ℝ) * ρ : ℝ) : WithTop ℝ) ≤ ν (a l))
    (hθ : θ ^ μ + ∑ l ∈ Finset.Icc 1 μ, a l * θ ^ (μ - l) = 0) : (ρ : WithTop ℝ) ≤ ν θ := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨γ, hγ⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
  rw [← hγ] at hlt
  have hγρ : γ < ρ := WithTop.coe_lt_coe.mp hlt
  have hpow : ∀ k : ℕ, ν (θ ^ k) = ((k * γ : ℝ) : WithTop ℝ) := fun k => by
    rw [AddValuation.map_pow, ← hγ, ← WithTop.coe_nsmul, nsmul_eq_mul]
  have hsum : ∑ l ∈ Finset.Icc 1 μ, a l * θ ^ (μ - l) = -θ ^ μ :=
    eq_neg_of_add_eq_zero_right hθ
  have key : ((μ * γ : ℝ) : WithTop ℝ) < ν (∑ l ∈ Finset.Icc 1 μ, a l * θ ^ (μ - l)) := by
    refine AddValuation.map_lt_sum _ WithTop.coe_ne_top fun l hl => ?_
    obtain ⟨hl1, hlμ⟩ := Finset.mem_Icc.mp hl
    rw [AddValuation.map_mul, hpow]
    have h1 : ((μ * γ : ℝ) : WithTop ℝ) < (((l : ℝ) * ρ + ((μ - l : ℕ) : ℝ) * γ : ℝ) : WithTop ℝ) := by
      refine WithTop.coe_lt_coe.mpr ?_
      rw [Nat.cast_sub hlμ]
      have : (1 : ℝ) ≤ l := by exact_mod_cast hl1
      nlinarith
    refine lt_of_lt_of_le h1 ?_
    rw [WithTop.coe_add]
    exact add_le_add_left (ha l hl1 hlμ) _
  rw [hsum, AddValuation.map_neg, hpow] at key
  exact lt_irrefl _ key

end Valuation

section Bootstrap

variable {D : Type*} [CommRing D] [IsLocalRing D] {m e : ℕ}

theorem liftPerturb_bootstrap (R : ℝ → Ideal D) (hRanti : Antitone R)
    (hRmul : ∀ a b, R a * R b ≤ R (a + b)) (hR0 : R 0 = ⊤) (μ : ℕ)
    (hNewton : ∀ ρ : ℝ, 0 ≤ ρ → ∀ (d : D) (c : ℕ → D),
      (∀ l, 1 ≤ l → l ≤ μ → c l ∈ R (l * ρ)) →
        d ^ μ + ∑ l ∈ Finset.Icc 1 μ, c l * d ^ (μ - l) = 0 → d ∈ R ρ)
    {κ : ℝ} (hκ : 0 < κ) (hmR : maximalIdeal D ≤ R κ)
    (x₀ x : Fin m → D) (Y₀ Y : Fin e → D) (W : Fin e → ℝ) (hWpos : ∀ j, 0 < W j)
    (hWle : ∀ j, W j ≤ 1) (hYR : ∀ j, Y j ∈ R (W j))
    (hmon₀ : ∀ i, ∃ c : ℕ → D, (∀ l, 1 ≤ l → l ≤ μ → c l ∈ weightedMonomialIdeal Y₀ W l) ∧
      x₀ i ^ μ + ∑ l ∈ Finset.Icc 1 μ, c l * x₀ i ^ (μ - l) = 0)
    (hxF : ∀ i, x i - x₀ i ∈ maximalIdeal D * liftPerturb_fil x₀ Y₀ W 1)
    (hYF : ∀ j, Y j - Y₀ j ∈ maximalIdeal D * liftPerturb_fil x₀ Y₀ W (W j)) :
    ∀ i, x i ∈ R 1 := by
  have hprod : ∀ (c : Fin e → ℝ) (v : Fin e → D), (∀ j, v j ∈ R (c j)) →
      ∀ b : Fin e →₀ ℕ, ∏ j, v j ^ b j ∈ R (∑ j, (b j : ℝ) * c j) := fun c v hv b =>
    (liftPerturb_close_prod hRmul hR0 (M := ⊤) (fun j => ⟨hv j, hv j, by
      rw [sub_self]; exact Ideal.zero_mem _⟩) b).1
  have hwmi : ∀ ρ : ℝ, 0 ≤ ρ → (∀ j, Y₀ j ∈ R (ρ * W j)) → ∀ a : ℝ,
      weightedMonomialIdeal Y₀ W a ≤ R (ρ * a) := by
    intro ρ hρ hY a
    rw [weightedMonomialIdeal, Ideal.span_le]
    rintro _ ⟨b, hb, rfl⟩
    refine hRanti ?_ (hprod _ _ hY b)
    have : ∑ j, (b j : ℝ) * (ρ * W j) = ρ * ∑ j, (b j : ℝ) * W j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hb hρ
  have hfil : ∀ ρ : ℝ, 0 ≤ ρ → (∀ i, x₀ i ∈ R ρ) → (∀ j, Y₀ j ∈ R (ρ * W j)) →
      ∀ a : ℝ, a ≤ 1 → liftPerturb_fil x₀ Y₀ W a ≤ R (ρ * a) := by
    intro ρ hρ hx hY a ha
    refine sup_le ?_ (hwmi ρ hρ hY a)
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hRanti (by nlinarith) (hx i)
  have step : ∀ n : ℕ, (∀ i, x₀ i ∈ R (min 1 (n * κ))) ∧ ∀ j, Y₀ j ∈ R (min 1 (n * κ) * W j) := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, min_eq_right zero_le_one, hR0]
      exact ⟨fun _ => Submodule.mem_top, fun _ => Submodule.mem_top⟩
    | succ n ih =>
      obtain ⟨hx, hY⟩ := ih
      set ρ := min 1 ((n : ℝ) * κ) with hρ
      set ρ' := min 1 (((n + 1 : ℕ) : ℝ) * κ) with hρ'
      have hρ0 : 0 ≤ ρ := le_min zero_le_one (by positivity)
      have hρ'0 : 0 ≤ ρ' := le_min zero_le_one (by positivity)
      have hρ'1 : ρ' ≤ 1 := min_le_left _ _
      have hρρ' : ρ' ≤ ρ + κ := by
        rcases le_total 1 ((n : ℝ) * κ) with h | h
        · rw [hρ, min_eq_left h]; linarith [min_le_left 1 (((n + 1 : ℕ) : ℝ) * κ)]
        · rw [hρ, min_eq_right h]
          refine (min_le_right _ _).trans (le_of_eq ?_)
          push_cast; ring
      have hY' : ∀ j, Y₀ j ∈ R (ρ' * W j) := by
        intro j
        have hd : Y j - Y₀ j ∈ R (ρ' * W j) := by
          have h1 := Ideal.mul_mono hmR (hfil ρ hρ0 hx hY (W j) (hWle j)) (hYF j)
          refine hRanti ?_ (hRmul _ _ h1)
          have : ρ' * W j ≤ (ρ + κ) * W j := mul_le_mul_of_nonneg_right hρρ' (hWpos j).le
          nlinarith [hWle j, hWpos j]
        have hYj : Y j ∈ R (ρ' * W j) :=
          hRanti (by nlinarith [hWpos j]) (hYR j)
        have : Y₀ j = Y j - (Y j - Y₀ j) := by ring
        rw [this]
        exact Ideal.sub_mem _ hYj hd
      refine ⟨fun i => ?_, hY'⟩
      obtain ⟨c, hc, heq⟩ := hmon₀ i
      refine hNewton ρ' hρ'0 (x₀ i) c (fun l hl1 hlμ => ?_) heq
      rw [mul_comm]
      exact hwmi ρ' hρ'0 hY' l (hc l hl1 hlμ)
  obtain ⟨hx1, hY1⟩ := step ⌈1 / κ⌉₊
  have hmin : min 1 ((⌈1 / κ⌉₊ : ℕ) * κ) = 1 := by
    refine min_eq_left ?_
    have := Nat.le_ceil (1 / κ)
    rw [div_le_iff₀ hκ] at this
    linarith
  rw [hmin] at hx1 hY1
  intro i
  have hd : x i - x₀ i ∈ R 1 := by
    have h1 := Ideal.mul_mono hmR (hfil 1 zero_le_one hx1 hY1 1 le_rfl) (hxF i)
    exact hRanti (by linarith) (hRmul _ _ h1)
  have : x i = (x i - x₀ i) + x₀ i := by ring
  rw [this]
  exact Ideal.add_mem _ hd (hx1 i)

end Bootstrap

section Main

open LocalInvariant

variable {D : Type*} [CommRing D] [IsLocalRing D]

theorem liftPerturb_rootIdeal_of_pow {σ : Type*} [Fintype σ]
    {φ : MvPowerSeries σ (ResidueField D) →+* D} (hφ : IsProjection D φ)
    (C : Centre σ (ResidueField D)) {d : D} {n : ℕ} (hn : 0 < n) {a : ℝ}
    (h : d ^ n ∈ rootIdeal hφ C a) : d ∈ rootIdeal hφ C (a / n) := by
  rw [rootIdeal_mem_iff]
  intro g hg
  have h1 := (rootIdeal_mem_iff hφ C a _).1 h g hg
  rw [map_pow, AddValuation.map_pow] at h1
  rcases eq_or_ne (rootIdealValuation C (g d)) ⊤ with h2 | h2
  · rw [h2]; exact le_top
  · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp h2
    rw [← hr] at h1 ⊢
    rw [← WithTop.coe_nsmul, nsmul_eq_mul, WithTop.coe_le_coe] at h1
    rw [WithTop.coe_le_coe, div_le_iff₀ (by exact_mod_cast hn)]
    linarith

theorem liftPerturb_rootIdeal_newton {σ : Type*} [Fintype σ]
    {φ : MvPowerSeries σ (ResidueField D) →+* D} (hφ : IsProjection D φ)
    (C : Centre σ (ResidueField D)) (μ : ℕ) (ρ : ℝ) (d : D) (c : ℕ → D)
    (hc : ∀ l, 1 ≤ l → l ≤ μ → c l ∈ rootIdeal hφ C (l * ρ))
    (heq : d ^ μ + ∑ l ∈ Finset.Icc 1 μ, c l * d ^ (μ - l) = 0) : d ∈ rootIdeal hφ C ρ := by
  rw [rootIdeal_mem_iff]
  intro g hg
  refine liftPerturb_newton (rootIdealValuation C) (g d) (fun l => g (c l))
    (fun l hl1 hlμ => (rootIdeal_mem_iff hφ C _ _).1 (hc l hl1 hlμ) g hg) ?_
  have h1 := congrArg g heq
  rw [map_add, map_sum, map_pow, map_zero] at h1
  simpa only [map_mul, map_pow] using h1

theorem liftPerturb_monic_main {p : ℕ} [Fact p.Prime] [CharP D p] [CharP (ResidueField D) p]
    (hD : IsClassDD D) {m e f : ℕ} (x₀ x : Fin m → D)
    (Y₀ Y : Fin e → D) (u₀ u : Fin f → D) (W : Fin e → ℝ) (hWpos : ∀ j, 0 < W j)
    (hWle : ∀ j, W j ≤ 1)
    (hspan₀ : Ideal.span (Set.range x₀ ∪ Set.range Y₀ ∪ Set.range u₀) = maximalIdeal D)
    (hspan : Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u) = maximalIdeal D)
    (hdimL : ringKrullDim D = ((e + f : ℕ) : WithBot ℕ∞))
    (hmon₀ : ∀ i, ∃ c : ℕ → D, (∀ l, 1 ≤ l → l ≤ ClassDD.mu D →
      c l ∈ weightedMonomialIdeal Y₀ W l) ∧
      x₀ i ^ ClassDD.mu D + ∑ l ∈ Finset.Icc 1 (ClassDD.mu D), c l * x₀ i ^ (ClassDD.mu D - l) = 0)
    (hxF : ∀ i, x i - x₀ i ∈ maximalIdeal D * liftPerturb_fil x₀ Y₀ W 1)
    (hYF : ∀ j, Y j - Y₀ j ∈ maximalIdeal D * liftPerturb_fil x₀ Y₀ W (W j))
    (hu : ∀ k, u k - u₀ k ∈ maximalIdeal D ^ 2) :
    ∀ i, ∃ c : ℕ → D, (∀ l, 1 ≤ l → l ≤ ClassDD.mu D → c l ∈ weightedMonomialIdeal Y W l) ∧
      x i ^ ClassDD.mu D + ∑ l ∈ Finset.Icc 1 (ClassDD.mu D), c l * x i ^ (ClassDD.mu D - l) = 0 := by
  have : IsNoetherianRing D := hD.isNoetherianRing
  have : IsAdicComplete (maximalIdeal D) D := hD.isAdicComplete
  obtain ⟨ι, hι⟩ := exists_coefficientField (p := p) (D := D)
  have hW0 : ∀ j, 0 ≤ W j := fun j => (hWpos j).le
  have hFm : ∀ a : ℝ, 0 < a → liftPerturb_fil x₀ Y₀ W a ≤ maximalIdeal D := fun a ha =>
    (liftPerturb_fil_le_span x₀ Y₀ W ha).trans (by
      rw [← hspan₀]; exact Ideal.span_mono Set.subset_union_left)

  have hsp₀ : Ideal.span (Set.range x₀ ∪ Set.range (Fin.append Y₀ u₀)) = maximalIdeal D := by
    rw [liftPerturb_range_append, ← Set.union_assoc]; exact hspan₀
  have hYt₀ : Ideal.span (Set.range Y₀) ≤ Ideal.span (Set.range (Fin.append Y₀ u₀)) := by
    rw [liftPerturb_range_append]; exact Ideal.span_mono Set.subset_union_left
  have hnil₀ : ∀ i, ∃ r : ℕ, x₀ i ^ r ∈ Ideal.span (Set.range (Fin.append Y₀ u₀)) := by
    intro i
    obtain ⟨c, hc, heq⟩ := hmon₀ i
    refine ⟨ClassDD.mu D, ?_⟩
    rw [eq_neg_of_add_eq_zero_left heq]
    refine neg_mem (Ideal.sum_mem _ fun l hl => ?_)
    obtain ⟨hl1, hlμ⟩ := Finset.mem_Icc.mp hl
    have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
    exact Ideal.mul_mem_right _ _ (hYt₀ (liftPerturb_wmi_le_span Y₀ W hl0 (hc l hl1 hlμ)))
  obtain ⟨Φ₀, -, hΦ₀X, hΦ₀, hsurj₀⟩ :=
    liftProjection_exists_projection ι hι hdimL (Fin.append Y₀ u₀) x₀ hsp₀ hnil₀
  obtain ⟨fs₀, hfs₀⟩ := exists_isCharacteristicSystem hΦ₀ x₀
  have hwt1 : ∀ η : ℝ, η ≤ 1 → ∀ s, liftPerturb_wt (f := f) W η s ≤ 1 := by
    intro η hη s
    induction s using Fin.addCases with
    | left j => rw [liftPerturb_wt_left]; exact hWle j
    | right k => rw [liftPerturb_wt_right]; exact hη
  have hadm₀ := liftProjection_admissible_of_monic hΦ₀ x₀ hfs₀
    (Centre.standard (liftPerturb_wt W 0) (liftPerturb_wt_nonneg hW0 le_rfl))
    (hwt1 0 zero_le_one) (ClassDD.mu D) (fun i => by
      obtain ⟨c, hc, heq⟩ := hmon₀ i
      refine ⟨c, fun l hl1 hlμ => ?_, heq⟩
      rw [liftPerturb_map_ideal Φ₀ Y₀ u₀ hΦ₀X W hW0]
      exact hc l hl1 hlμ)
  obtain ⟨N, hN⟩ :=
    (isReductionProjection_of_admissible hD hΦ₀ hsurj₀ hfs₀ hadm₀).exists_reduction
  have hpI : ∀ (Φ : MvPowerSeries (Fin (e + f)) (ResidueField D) →+* D) (t : Fin (e + f) → D),
      (∀ s, Φ (X s) = t s) → projectionIdeal D Φ = Ideal.span (Set.range t) := by
    intro Φ t h
    unfold projectionIdeal
    rw [show (fun s => Φ (X s)) = t from funext h]
  rw [hpI Φ₀ _ hΦ₀X] at hN

  have hT₀ : Ideal.span (Set.range (Fin.append Y₀ u₀)) ≤
      Ideal.span (Set.range (Fin.append Y u)) ⊔ maximalIdeal D ^ 2 := by
    rw [Ideal.span_le]
    rintro _ ⟨s, rfl⟩
    refine SetLike.mem_coe.2 ?_
    induction s using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      have hd : Y j - Y₀ j ∈ maximalIdeal D ^ 2 := by
        rw [pow_two]; exact Ideal.mul_mono_right (hFm _ (hWpos j)) (hYF j)
      have e1 : Y₀ j = Y j - (Y j - Y₀ j) := by ring
      rw [e1]
      exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.subset_span
        ⟨Fin.castAdd f j, Fin.append_left Y u j⟩)) (Ideal.mem_sup_right hd)
    | right k =>
      rw [Fin.append_right]
      have e1 : u₀ k = u k - (u k - u₀ k) := by ring
      rw [e1]
      exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.subset_span
        ⟨Fin.natAdd e k, Fin.append_right Y u k⟩)) (Ideal.mem_sup_right (hu k))
  have hNT : maximalIdeal D ^ (N + 1) ≤
      Ideal.span (Set.range (Fin.append Y u)) * maximalIdeal D ^ N := by
    refine liftPerturb_nakayama ?_
    calc maximalIdeal D ^ (N + 1)
        = Ideal.span (Set.range (Fin.append Y₀ u₀)) * maximalIdeal D ^ N := hN
      _ ≤ (Ideal.span (Set.range (Fin.append Y u)) ⊔ maximalIdeal D ^ 2) * maximalIdeal D ^ N :=
          Ideal.mul_mono_left hT₀
      _ = Ideal.span (Set.range (Fin.append Y u)) * maximalIdeal D ^ N ⊔
            maximalIdeal D * maximalIdeal D ^ (N + 1) := by
          rw [Ideal.sup_mul]
          congr 1
          ring
  have hsp : Ideal.span (Set.range x ∪ Set.range (Fin.append Y u)) = maximalIdeal D := by
    rw [liftPerturb_range_append, ← Set.union_assoc]; exact hspan
  have hTm : Ideal.span (Set.range (Fin.append Y u)) ≤ maximalIdeal D := by
    rw [← hsp]; exact Ideal.span_mono Set.subset_union_right
  have hxm : ∀ i, x i ∈ maximalIdeal D := fun i => by
    rw [← hsp]; exact Ideal.subset_span (Or.inl ⟨i, rfl⟩)
  have hnil : ∀ i, ∃ r : ℕ, x i ^ r ∈ Ideal.span (Set.range (Fin.append Y u)) := fun i =>
    ⟨N + 1, Ideal.mul_le_left (hNT (Ideal.pow_mem_pow (hxm i) _))⟩
  obtain ⟨Φ, -, hΦX, hΦ, hsurj⟩ :=
    liftProjection_exists_projection ι hι hdimL (Fin.append Y u) x hsp hnil
  have hred : IsReductionProjection D Φ := ⟨hΦ, N, by
    rw [hpI Φ _ hΦX]
    refine le_antisymm hNT ?_
    rw [pow_succ']
    exact Ideal.mul_mono_left hTm⟩
  obtain ⟨fs, hfs⟩ := exists_isCharacteristicSystem hΦ x
  have hdeg : fs.deg = ClassDD.mu D := hfs.deg_eq.trans (ClassDD.projectionRank_eq_mu hD hred)

  have hboot : ∀ η : ℝ, ∀ hη : 0 < η, η ≤ 1 → ∀ i, x i ∈ rootIdeal hΦ
      (Centre.standard (k := ResidueField D) (liftPerturb_wt W η)
        (liftPerturb_wt_nonneg hW0 hη.le)) 1 := by
    intro η hη hη1
    set C := Centre.standard (k := ResidueField D) (liftPerturb_wt (f := f) W η)
      (liftPerturb_wt_nonneg hW0 hη.le) with hC
    have hXR : ∀ s, Fin.append Y u s ∈ rootIdeal hΦ C (liftPerturb_wt W η s) := fun s => by
      rw [← hΦX s]
      exact rootIdeal_map_le hΦ C _ (Ideal.mem_map_of_mem Φ (Centre.standard_X_mem_ideal _ _ s))
    have hYR : ∀ j, Y j ∈ rootIdeal hΦ C (W j) := fun j => by
      have h1 := hXR (Fin.castAdd f j)
      rwa [Fin.append_left, liftPerturb_wt_left] at h1
    have huR : ∀ k, u k ∈ rootIdeal hΦ C η := fun k => by
      have h1 := hXR (Fin.natAdd e k)
      rwa [Fin.append_right, liftPerturb_wt_right] at h1
    have hP0 : 0 ≤ ∏ j, W j := Finset.prod_nonneg fun j _ => hW0 j
    have hP1 : ∏ j, W j ≤ 1 := Finset.prod_le_one₀ (fun j _ => hW0 j) fun j _ => hWle j
    have hκ₀ : 0 < η * ∏ j, W j := mul_pos hη (Finset.prod_pos fun j _ => hWpos j)
    have hκη : η * ∏ j, W j ≤ η := mul_le_of_le_one_right hη.le hP1
    have hκW : ∀ j, η * ∏ k, W k ≤ W j := fun j => by
      have h1 : ∏ k, W k ≤ W j := by
        rw [← Finset.mul_prod_erase Finset.univ W (Finset.mem_univ j)]
        exact mul_le_of_le_one_right (hW0 j)
          (Finset.prod_le_one₀ (fun k _ => hW0 k) fun k _ => hWle k)
      calc η * ∏ k, W k ≤ 1 * ∏ k, W k := mul_le_mul_of_nonneg_right hη1 hP0
        _ ≤ W j := by rw [one_mul]; exact h1
    have hTR : Ideal.span (Set.range (Fin.append Y u)) ≤ rootIdeal hΦ C (η * ∏ j, W j) := by
      rw [Ideal.span_le]
      rintro _ ⟨s, rfl⟩
      refine SetLike.mem_coe.2 ?_
      induction s using Fin.addCases with
      | left j => rw [Fin.append_left]; exact rootIdeal_antitone hΦ C (hκW j) (hYR j)
      | right k => rw [Fin.append_right]; exact rootIdeal_antitone hΦ C hκη (huR k)
    have hmR : maximalIdeal D ≤ rootIdeal hΦ C ((η * ∏ j, W j) / ((N + 1 : ℕ) : ℝ)) :=
      fun d hd => liftPerturb_rootIdeal_of_pow hΦ C (Nat.succ_pos N)
        (hTR (Ideal.mul_le_left (hNT (Ideal.pow_mem_pow hd _))))
    exact liftPerturb_bootstrap (rootIdeal hΦ C) (rootIdeal_antitone hΦ C) (rootIdeal_mul_le hΦ C)
      (rootIdeal_of_nonpos hΦ C le_rfl) (ClassDD.mu D)
      (fun ρ _ d c hc heq => liftPerturb_rootIdeal_newton hΦ C (ClassDD.mu D) ρ d c hc heq)
      (div_pos hκ₀ (by positivity)) hmR x₀ x Y₀ Y W hWpos hWle hYR hmon₀ hxF hYF

  intro i
  have hPdeg : (fs.f i).natDegree = ClassDD.mu D := (fs.natDegree_eq i).trans hdeg
  have hcoef : ∀ l, l ≤ ClassDD.mu D → (fs.f i).coeff (ClassDD.mu D - l) ∈
      (Centre.standard (k := ResidueField D) (liftPerturb_wt (f := f) W 0)
        (liftPerturb_wt_nonneg hW0 le_rfl)).ideal l := by
    intro l hl
    refine liftPerturb_limit W hW0 l _ fun η hη hη1 => ?_
    have h1 := (rootIdeal_mem_iff_coeff hΦ _ (fs.monic i) (hfs.map_eq i) 1).1 (hboot η hη hη1 i)
    have h2 := h1 l (by rw [hPdeg]; exact hl)
    rwa [mul_one, hPdeg] at h2
  have hCH : (fs.f i).eval₂ Φ (x i) = 0 :=
    admissibleParameters_eval₂_charpoly hD hΦ (x i) (hfs.map_eq i)
  refine ⟨fun l => Φ ((fs.f i).coeff (ClassDD.mu D - l)), fun l hl1 hlμ => ?_, ?_⟩
  · rw [← liftPerturb_map_ideal Φ Y u hΦX W hW0]
    exact Ideal.mem_map_of_mem Φ (hcoef l hlμ)
  · rw [Polynomial.eval₂_eq_sum_range, hPdeg, Finset.sum_range_succ] at hCH
    have hlead : (fs.f i).coeff (ClassDD.mu D) = 1 := by
      rw [← hPdeg]; exact (fs.monic i).coeff_natDegree
    rw [hlead, map_one, one_mul] at hCH
    have hsum : ∑ l ∈ Finset.Icc 1 (ClassDD.mu D),
        Φ ((fs.f i).coeff (ClassDD.mu D - l)) * x i ^ (ClassDD.mu D - l) =
          ∑ k ∈ Finset.range (ClassDD.mu D), Φ ((fs.f i).coeff k) * x i ^ k := by
      refine Finset.sum_nbij' (fun l => ClassDD.mu D - l) (fun k => ClassDD.mu D - k) ?_ ?_ ?_ ?_ ?_
      · intro l hl
        simp only [Finset.mem_Icc, Finset.mem_range] at hl ⊢
        omega
      · intro k hk
        simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
        omega
      · intro l hl
        simp only [Finset.mem_Icc] at hl ⊢
        omega
      · intro k hk
        simp only [Finset.mem_range] at hk ⊢
        omega
      · intro l _
        rfl
    show x i ^ ClassDD.mu D + ∑ l ∈ Finset.Icc 1 (ClassDD.mu D),
        Φ ((fs.f i).coeff (ClassDD.mu D - l)) * x i ^ (ClassDD.mu D - l) = 0
    rw [hsum, add_comm]
    exact hCH

end Main

section Lift

variable {D : Type*} [CommRing D] [IsLocalRing D] {N : ℕ}

private theorem liftPerturb_mem_of_sub {I : Ideal D} {a b : D} (h : a - b ∈ I) (hb : b ∈ I) :
    a ∈ I := by
  have : a = (a - b) + b := by ring
  rw [this]
  exact I.add_mem h hb

private theorem liftPerturb_mem_sup_of_sub {I J : Ideal D} {a b : D} (h : b - a ∈ J) (hb : b ∈ I) :
    a ∈ I ⊔ J := by
  have : a = b - (b - a) := by ring
  rw [this]
  exact Ideal.sub_mem _ (Ideal.mem_sup_left hb) (Ideal.mem_sup_right h)

private theorem liftPerturb_core [IsNoetherianRing D] (g : Gauge N) {m e f : ℕ}
    (x₀ x : Fin m → D) (Y₀ Y : Fin e → D) (u₀ u : Fin f → D) (W : Fin e → ℝ)
    (hWpos : ∀ j, 0 < W j) (hWle : ∀ j, W j ≤ 1)
    (hspan : Ideal.span (Set.range x₀ ∪ Set.range Y₀ ∪ Set.range u₀) = maximalIdeal D)
    (hdF : ∀ a : ℝ, 0 < a → a ≤ 1 → ClassDD.dIdeal D g a = liftPerturb_fil x₀ Y₀ W a)
    (hx : ∀ i, x i - x₀ i ∈ maximalIdeal D * ClassDD.dIdeal D g 1)
    (hY : ∀ j, Y j - Y₀ j ∈ maximalIdeal D * ClassDD.dIdeal D g (W j))
    (hu : ∀ i, u i - u₀ i ∈ maximalIdeal D ^ 2) :
    Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u) = maximalIdeal D ∧
      (∀ a : ℝ, 0 < a → a ≤ 1 →
        liftPerturb_fil x₀ Y₀ W a = Ideal.span (Set.range x) ⊔ weightedMonomialIdeal Y W a) ∧
      Ideal.span (Set.range x₀ ∪ Set.range Y₀) = Ideal.span (Set.range x ∪ Set.range Y) := by
  have hF : ∀ a b, liftPerturb_fil x₀ Y₀ W a * liftPerturb_fil x₀ Y₀ W b ≤
      liftPerturb_fil x₀ Y₀ W (a + b) := liftPerturb_fil_mul x₀ Y₀ W
  have hF0 : liftPerturb_fil x₀ Y₀ W 0 = ⊤ := liftPerturb_fil_of_nonpos x₀ Y₀ W le_rfl
  have hFP : ∀ a : ℝ, 0 < a → liftPerturb_fil x₀ Y₀ W a ≤ Ideal.span (Set.range x₀ ∪ Set.range Y₀) :=
    fun a ha => liftPerturb_fil_le_span x₀ Y₀ W ha
  have hPM : Ideal.span (Set.range x₀ ∪ Set.range Y₀) ≤ maximalIdeal D := by
    rw [← hspan]
    exact Ideal.span_mono Set.subset_union_left
  have hx' : ∀ i, x i - x₀ i ∈ maximalIdeal D * liftPerturb_fil x₀ Y₀ W 1 := fun i => by
    rw [← hdF 1 one_pos le_rfl]; exact hx i
  have hY' : ∀ j, Y j - Y₀ j ∈ maximalIdeal D * liftPerturb_fil x₀ Y₀ W (W j) := fun j => by
    rw [← hdF (W j) (hWpos j) (hWle j)]; exact hY j
  have hclose : ∀ j, liftPerturb_close (liftPerturb_fil x₀ Y₀ W) (maximalIdeal D) (W j) (Y j)
      (Y₀ j) := fun j =>
    ⟨liftPerturb_mem_of_sub (Ideal.mul_le_right (hY' j)) (liftPerturb_Y_mem_fil x₀ Y₀ W j),
      liftPerturb_Y_mem_fil x₀ Y₀ W j, hY' j⟩
  have hxF : ∀ i a, a ≤ 1 → x i ∈ liftPerturb_fil x₀ Y₀ W a := fun i a ha =>
    liftPerturb_fil_antitone x₀ Y₀ W ha
      (liftPerturb_mem_of_sub (Ideal.mul_le_right (hx' i)) (liftPerturb_x_mem_fil x₀ Y₀ W i 1))
  refine ⟨?_, ?_, ?_⟩
  ·
    refine le_antisymm ?_ (liftPerturb_nakayama ?_)
    · rw [Ideal.span_le]
      rintro _ ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩)
      · exact liftPerturb_mem_of_sub (Ideal.mul_le_left (hx' i))
          (hPM (Ideal.subset_span (Or.inl ⟨i, rfl⟩)))
      · exact liftPerturb_mem_of_sub (Ideal.mul_le_left (hY' j))
          (hPM (Ideal.subset_span (Or.inr ⟨j, rfl⟩)))
      · refine liftPerturb_mem_of_sub (Ideal.pow_le_self two_ne_zero (hu k)) ?_
        rw [← hspan]
        exact Ideal.subset_span (Or.inr ⟨k, rfl⟩)
    · conv_lhs => rw [← hspan]
      rw [Ideal.span_le]
      rintro _ ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩)
      · exact liftPerturb_mem_sup_of_sub (Ideal.mul_mono_right ((hFP 1 one_pos).trans hPM) (hx' i))
          (Ideal.subset_span (Or.inl (Or.inl ⟨i, rfl⟩)))
      · exact liftPerturb_mem_sup_of_sub
          (Ideal.mul_mono_right ((hFP (W j) (hWpos j)).trans hPM) (hY' j))
          (Ideal.subset_span (Or.inl (Or.inr ⟨j, rfl⟩)))
      · exact liftPerturb_mem_sup_of_sub (by rw [← pow_two]; exact hu k)
          (Ideal.subset_span (Or.inr ⟨k, rfl⟩))
  ·
    intro a ha ha1
    refine le_antisymm (liftPerturb_nakayama ?_) ?_
    · refine sup_le ?_ ?_
      · rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact liftPerturb_mem_sup_of_sub
          (Ideal.mul_mono_right (liftPerturb_fil_antitone x₀ Y₀ W ha1) (hx' i))
          (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))
      · rw [weightedMonomialIdeal, Ideal.span_le]
        rintro _ ⟨b, hb, rfl⟩
        have hc := liftPerturb_close_prod hF hF0 hclose b
        exact liftPerturb_mem_sup_of_sub
          (Ideal.mul_mono_right (liftPerturb_fil_antitone x₀ Y₀ W hb) hc.2.2)
          (Ideal.mem_sup_right (Ideal.subset_span ⟨b, hb, rfl⟩))
    · refine sup_le ?_ ?_
      · rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact hxF i a ha1
      · rw [weightedMonomialIdeal, Ideal.span_le]
        rintro _ ⟨b, hb, rfl⟩
        exact liftPerturb_fil_antitone x₀ Y₀ W hb (liftPerturb_close_prod hF hF0 hclose b).1
  ·
    refine le_antisymm (liftPerturb_nakayama ?_) ?_
    · rw [Ideal.span_le]
      rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact liftPerturb_mem_sup_of_sub (Ideal.mul_mono_right (hFP 1 one_pos) (hx' i))
          (Ideal.subset_span (Or.inl ⟨i, rfl⟩))
      · exact liftPerturb_mem_sup_of_sub (Ideal.mul_mono_right (hFP (W j) (hWpos j)) (hY' j))
          (Ideal.subset_span (Or.inr ⟨j, rfl⟩))
    · rw [Ideal.span_le]
      rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact hFP 1 one_pos (hxF i 1 le_rfl)
      · exact hFP (W j) (hWpos j) (hclose j).1

theorem liftPerturb_isInvariantLift {p : ℕ} [Fact p.Prime] [CharP D p] [CharP (ResidueField D) p]
    (hD : IsClassDD D) (g : Gauge N) {m e f : ℕ}
    (x₀ x : Fin m → D) (Y₀ Y : Fin e → D) (u₀ u : Fin f → D) (w : Fin e → ℚ)
    (hL : IsInvariantLift (ClassDD.mu D) (ClassDD.dIdeal D g) (ClassDD.pStar D g) x₀ Y₀ u₀ w)
    (hx : ∀ i, x i - x₀ i ∈ maximalIdeal D * ClassDD.dIdeal D g 1)
    (hY : ∀ j, Y j - Y₀ j ∈ maximalIdeal D * ClassDD.dIdeal D g (w j))
    (hu : ∀ i, u i - u₀ i ∈ maximalIdeal D ^ 2) :
    IsInvariantLift (ClassDD.mu D) (ClassDD.dIdeal D g) (ClassDD.pStar D g) x Y u w := by
  have : IsNoetherianRing D := hD.isNoetherianRing
  obtain ⟨hw, hspan, hrank, hdimL, hideal, hcentre, hmon₀⟩ := hL
  have hWpos : ∀ j, (0 : ℝ) < (w j : ℝ) := fun j => by exact_mod_cast (hw j).1
  have hWle : ∀ j, (w j : ℝ) ≤ 1 := fun j => by exact_mod_cast (hw j).2
  obtain ⟨h1, h2, h3⟩ := liftPerturb_core g x₀ x Y₀ Y u₀ u (fun j => (w j : ℝ)) hWpos hWle
    hspan hideal hx hY hu
  have hxF : ∀ i, x i - x₀ i ∈ maximalIdeal D * liftPerturb_fil x₀ Y₀ (fun j => (w j : ℝ)) 1 :=
    fun i => by have h := hx i; rw [hideal 1 one_pos le_rfl] at h; exact h
  have hYF : ∀ j, Y j - Y₀ j ∈
      maximalIdeal D * liftPerturb_fil x₀ Y₀ (fun j => (w j : ℝ)) (w j : ℝ) :=
    fun j => by have h := hY j; rw [hideal (w j) (hWpos j) (hWle j)] at h; exact h
  refine ⟨hw, h1, hrank, hdimL, fun a ha ha1 => (hideal a ha ha1).trans (h2 a ha ha1),
    hcentre.trans h3, ?_⟩
  exact liftPerturb_monic_main (p := p) hD x₀ x Y₀ Y u₀ u (fun j => (w j : ℝ)) hWpos hWle hspan h1
    hdimL hmon₀ hxF hYF hu

end Lift

end Descent

end LargeCharacteristic

end

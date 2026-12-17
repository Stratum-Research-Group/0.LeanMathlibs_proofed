import Foliation.AllRanks.Local.Statement.ConnectionMatrices

universe u

namespace Foliation.AllRanks.Local.SplittingOperator

open Curves.Local.Derivations Statement

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

def EntrywiseNormLE {m n : Type} (C : Matrix m n Ω) (r : ℝ) : Prop := ∀ i j, ‖C i j‖ ≤ r

section NLe
variable {m n : Type}

theorem EntrywiseNormLE.mono {C : Matrix m n Ω} {r r' : ℝ} (h : EntrywiseNormLE C r) (hr : r ≤ r') : EntrywiseNormLE C r' :=
  fun i j => (h i j).trans hr

theorem EntrywiseNormLE.add {C C' : Matrix m n Ω} {r r' : ℝ} (h : EntrywiseNormLE C r) (h' : EntrywiseNormLE C' r') :
    EntrywiseNormLE (C + C') (max r r') := fun i j => by
  simp only [Matrix.add_apply]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (h i j) (h' i j))

theorem EntrywiseNormLE.neg {C : Matrix m n Ω} {r : ℝ} (h : EntrywiseNormLE C r) : EntrywiseNormLE (-C) r := fun i j => by
  simpa using h i j

theorem EntrywiseNormLE.sub {C C' : Matrix m n Ω} {r r' : ℝ} (h : EntrywiseNormLE C r) (h' : EntrywiseNormLE C' r') :
    EntrywiseNormLE (C - C') (max r r') := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

theorem EntrywiseNormLE.zero (r : ℝ) (hr : 0 ≤ r) : EntrywiseNormLE (0 : Matrix m n Ω) r := fun i j => by simpa using hr

theorem EntrywiseNormLE.eq_zero {C : Matrix m n Ω} (h : ∀ ε : ℝ, 0 < ε → EntrywiseNormLE C ε) : C = 0 := by
  ext i j
  by_contra hne
  have hp : 0 < ‖C i j‖ := norm_pos_iff.2 hne
  have := h (‖C i j‖ / 2) (by positivity) i j
  linarith

theorem EntrywiseNormLE.smul {C : Matrix m n Ω} {r : ℝ} (h : EntrywiseNormLE C r) (c : Ω) : EntrywiseNormLE (c • C) (‖c‖ * r) :=
  fun i j => by
    simp only [Matrix.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (h i j) (norm_nonneg _)

theorem EntrywiseNormLE.mul {n' : Type} [Fintype n'] {A : Matrix m n' Ω} {B : Matrix n' n Ω} {a b : ℝ}
    (hA : EntrywiseNormLE A a) (hB : EntrywiseNormLE B b) (ha : 0 ≤ a) (hb : 0 ≤ b) : EntrywiseNormLE (A * B) (a * b) := fun i j => by
  simp only [Matrix.mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ha hb) fun l _ => by
    rw [norm_mul]; exact mul_le_mul (hA i l) (hB l j) (norm_nonneg _) ha

theorem isIntegralMatrix_iff_entrywiseNormLE_one {C : Matrix m n Ω} : IsIntegralMatrix C ↔ EntrywiseNormLE C 1 := Iff.rfl

variable [Fintype m] [Fintype n]

noncomputable def maxNorm (C : Matrix m n Ω) : ℝ :=
  ((Finset.univ : Finset (m × n)).sup fun p => ‖C p.1 p.2‖₊ : NNReal)

theorem maxNorm_nonneg (C : Matrix m n Ω) : 0 ≤ maxNorm C := NNReal.coe_nonneg _

theorem entrywiseNormLE_maxNorm (C : Matrix m n Ω) : EntrywiseNormLE C (maxNorm C) := fun i j => by
  have : ‖C i j‖₊ ≤ (Finset.univ : Finset (m × n)).sup fun p => ‖C p.1 p.2‖₊ :=
    Finset.le_sup (f := fun p : m × n => ‖C p.1 p.2‖₊) (Finset.mem_univ (i, j))
  exact_mod_cast this

theorem maxNorm_le {C : Matrix m n Ω} {r : ℝ} (hr : 0 ≤ r) (h : EntrywiseNormLE C r) : maxNorm C ≤ r := by
  have : ((Finset.univ : Finset (m × n)).sup fun p => ‖C p.1 p.2‖₊) ≤ r.toNNReal :=
    Finset.sup_le fun p _ => by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr]; exact h p.1 p.2
  have h2 := NNReal.coe_le_coe.2 this
  rw [Real.coe_toNNReal _ hr] at h2
  exact h2

theorem maxNorm_lt_one_of_isSmallMatrix {C : Matrix m n Ω} (h : IsSmallMatrix C) : maxNorm C < 1 := by
  have : ((Finset.univ : Finset (m × n)).sup fun p => ‖C p.1 p.2‖₊) < 1 := by
    rw [Finset.sup_lt_iff (by simp)]
    intro p _
    have := h p.1 p.2
    exact_mod_cast this
  exact_mod_cast this

theorem isSmallMatrix_of_entrywiseNormLE {C : Matrix m n Ω} {r : ℝ} (h : EntrywiseNormLE C r) (hr : r < 1) : IsSmallMatrix C :=
  fun i j => lt_of_le_of_lt (h i j) hr

end NLe

section Op
variable {d₁ d₂ : Type} [Fintype d₁] [Fintype d₂]

def twistedSylvesterOp (φ : Ω → Ω) (A₁ : Matrix d₁ d₁ Ω) (A₂ : Matrix d₂ d₂ Ω) (C : Matrix d₂ d₁ Ω) :
    Matrix d₂ d₁ Ω :=
  C.map φ + (C * A₁ - A₂ * C)

theorem twistedSylvesterOp_add {φ : Ω → Ω} (hφ : ∀ a b, φ (a + b) = φ a + φ b) (A₁ : Matrix d₁ d₁ Ω)
    (A₂ : Matrix d₂ d₂ Ω) (X Y : Matrix d₂ d₁ Ω) :
    twistedSylvesterOp φ A₁ A₂ (X + Y) = twistedSylvesterOp φ A₁ A₂ X + twistedSylvesterOp φ A₁ A₂ Y := by
  ext i j
  simp only [twistedSylvesterOp, Matrix.add_apply, Matrix.map_apply, Matrix.sub_apply, hφ, Matrix.add_mul,
    Matrix.mul_add]
  ring

theorem twistedSylvesterOp_sub {φ : Ω → Ω} (hφ : ∀ a b, φ (a + b) = φ a + φ b) (A₁ : Matrix d₁ d₁ Ω)
    (A₂ : Matrix d₂ d₂ Ω) (X Y : Matrix d₂ d₁ Ω) :
    twistedSylvesterOp φ A₁ A₂ (X - Y) = twistedSylvesterOp φ A₁ A₂ X - twistedSylvesterOp φ A₁ A₂ Y := by
  have h := twistedSylvesterOp_add hφ A₁ A₂ (X - Y) Y
  rw [sub_add_cancel] at h
  rw [h]; abel

theorem twistedSylvesterOp_lower_bound {φ : Ω → Ω} (hφ : ∀ h, h ≠ 0 → ‖φ h‖ < ‖h‖) (hφ0 : φ 0 = 0)
    {A₁ : Matrix d₁ d₁ Ω} {A₂ : Matrix d₂ d₂ Ω} (hS : ResidualSylvesterInjective A₁ A₂) (C : Matrix d₂ d₁ Ω) (r : ℝ)
    (h : EntrywiseNormLE (twistedSylvesterOp φ A₁ A₂ C) r) : EntrywiseNormLE C r := by
  by_contra hc
  simp only [EntrywiseNormLE, not_forall, not_le] at hc
  obtain ⟨i, j, hij⟩ := hc
  obtain ⟨p₀, -, hp₀⟩ := Finset.exists_max_image (Finset.univ : Finset (d₂ × d₁))
    (fun p => ‖C p.1 p.2‖) ⟨(i, j), Finset.mem_univ _⟩
  set c := C p₀.1 p₀.2 with hcdef
  have hM : r < ‖c‖ := lt_of_lt_of_le hij (hp₀ (i, j) (Finset.mem_univ _))
  have hc0 : c ≠ 0 := by
    intro h0
    have h1 := h p₀.1 p₀.2
    rw [h0, norm_zero] at hM
    linarith [norm_nonneg (twistedSylvesterOp φ A₁ A₂ C p₀.1 p₀.2)]
  have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc0
  set C' := c⁻¹ • C with hC'
  have hInt : IsIntegralMatrix C' := fun a b => by
    simp only [hC', Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv]
    rw [inv_mul_le_iff₀ hcpos, mul_one]
    exact hp₀ (a, b) (Finset.mem_univ _)
  have hnot : ¬ IsSmallMatrix C' := by
    intro hs
    have := hs p₀.1 p₀.2
    simp only [hC', Matrix.smul_apply, smul_eq_mul, ← hcdef, inv_mul_cancel₀ hc0, norm_one] at this
    exact lt_irrefl _ this
  have hnot2 : ¬ IsSmallMatrix (C' * A₁ - A₂ * C') := fun hs => hnot (hS C' hInt hs)
  simp only [IsSmallMatrix, not_forall, not_lt] at hnot2
  obtain ⟨a, b, hab⟩ := hnot2
  have heq : C' * A₁ - A₂ * C' = c⁻¹ • (C * A₁ - A₂ * C) := by
    rw [hC', Matrix.smul_mul, Matrix.mul_smul, smul_sub]
  rw [heq] at hab
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv] at hab
  have hX : ‖c‖ ≤ ‖(C * A₁ - A₂ * C) a b‖ := by
    rw [inv_mul_eq_div, le_div_iff₀ hcpos, one_mul] at hab; exact hab
  have hφab : ‖φ (C a b)‖ < ‖c‖ := by
    by_cases h0 : C a b = 0
    · rw [h0, hφ0, norm_zero]; exact hcpos
    · exact lt_of_lt_of_le (hφ _ h0) (hp₀ (a, b) (Finset.mem_univ _))
  have hne : ‖φ (C a b)‖ ≠ ‖(C * A₁ - A₂ * C) a b‖ := ne_of_lt (lt_of_lt_of_le hφab hX)
  have hval : ‖twistedSylvesterOp φ A₁ A₂ C a b‖ = ‖(C * A₁ - A₂ * C) a b‖ := by
    simp only [twistedSylvesterOp, Matrix.add_apply, Matrix.map_apply]
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne,
      max_eq_right (lt_of_lt_of_le hφab hX).le]
  have := h a b
  rw [hval] at this
  linarith

theorem twistedSylvesterOp_upper_bound {φ : Ω → Ω} (hφ : ∀ h, ‖φ h‖ ≤ ‖h‖) {A₁ : Matrix d₁ d₁ Ω} {A₂ : Matrix d₂ d₂ Ω}
    (h₁ : IsIntegralMatrix A₁) (h₂ : IsIntegralMatrix A₂) (C : Matrix d₂ d₁ Ω) (r : ℝ) (h : EntrywiseNormLE C r) :
    EntrywiseNormLE (twistedSylvesterOp φ A₁ A₂ C) r := fun a b => by
  have hr : 0 ≤ r := (norm_nonneg _).trans (h a b)
  have e1 : EntrywiseNormLE (C * A₁) (r * 1) := EntrywiseNormLE.mul h h₁ hr zero_le_one
  have e2 : EntrywiseNormLE (A₂ * C) (1 * r) := EntrywiseNormLE.mul h₂ h zero_le_one hr
  rw [mul_one] at e1; rw [one_mul] at e2
  have e3 := (e1.sub e2) a b
  rw [max_self] at e3
  simp only [twistedSylvesterOp, Matrix.add_apply, Matrix.map_apply]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hφ _).trans (h a b)) e3)

end Op

section Compl
variable {m n : Type} [Fintype m] [Fintype n]

theorem exists_sum_of_geometric_bound [CompleteSpace Ω] (Cs : ℕ → Matrix m n Ω) {a q : ℝ} (_ha : 0 ≤ a) (hq0 : 0 ≤ q)
    (hq1 : q < 1) (hC : ∀ N, EntrywiseNormLE (Cs N) (a * q ^ N)) :
    ∃ S : Matrix m n Ω, ∀ N, EntrywiseNormLE (S - ∑ n ∈ Finset.range N, Cs n) (a * q ^ N / (1 - q)) := by
  have hsum : ∀ i j, Summable fun N => Cs N i j := fun i j =>
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hq0 hq1).mul_left a) fun N => hC N i j
  refine ⟨Matrix.of fun i j => ∑' N, Cs N i j, fun N i j => ?_⟩
  have e : (Matrix.of (fun i j => ∑' N, Cs N i j) - ∑ n ∈ Finset.range N, Cs n) i j =
      (∑' N, Cs N i j) - ∑ n ∈ Finset.range N, Cs n i j := by
    simp [Matrix.sub_apply, Matrix.sum_apply]
  rw [e]
  have hs : HasSum (fun n => Cs (n + N) i j) ((∑' N, Cs N i j) - ∑ n ∈ Finset.range N, Cs n i j) :=
    (hasSum_nat_add_iff' N).2 (hsum i j).hasSum
  have hg : HasSum (fun n : ℕ => a * q ^ N * q ^ n) (a * q ^ N * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0 hq1).mul_left (a * q ^ N)
  rw [← hs.tsum_eq, div_eq_mul_inv]
  refine tsum_of_norm_bounded hg fun n => ?_
  have := hC (n + N) i j
  rw [pow_add] at this
  calc ‖Cs (n + N) i j‖ ≤ a * (q ^ n * q ^ N) := this
    _ = a * q ^ N * q ^ n := by ring

theorem surjective_of_isometry_approx [CompleteSpace Ω] (L : Matrix m n Ω → Matrix m n Ω)
    (hadd : ∀ X Y, L (X + Y) = L X + L Y) (hlow : ∀ X r, EntrywiseNormLE (L X) r → EntrywiseNormLE X r)
    (hup : ∀ X r, EntrywiseNormLE X r → EntrywiseNormLE (L X) r) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (happ : ∀ (B : Matrix m n Ω) (N : ℕ), EntrywiseNormLE B (q ^ N) → ∃ C, EntrywiseNormLE (L C - B) (q ^ (N + 1)))
    (B : Matrix m n Ω) (hB : EntrywiseNormLE B 1) : ∃ C, EntrywiseNormLE C 1 ∧ L C = B := by
  classical
  have hL0 : L 0 = 0 := by
    have h := hadd 0 0; rw [add_zero] at h
    have := congrArg (fun M => M - L 0) h; simpa using this.symm
  let step : Matrix m n Ω → ℕ → Matrix m n Ω := fun B N =>
    if h : ∃ C, EntrywiseNormLE (L C - B) (q ^ (N + 1)) then h.choose else 0
  let Bs : ℕ → Matrix m n Ω := fun N => Nat.rec B (fun N BN => BN - L (step BN N)) N
  have hBs0 : Bs 0 = B := rfl
  have hBsS : ∀ N, Bs (N + 1) = Bs N - L (step (Bs N) N) := fun N => rfl
  have hq1' : q ≤ 1 := hq1.le
  have hBs : ∀ N, EntrywiseNormLE (Bs N) (q ^ N) := by
    intro N
    induction N with
    | zero => rw [hBs0, pow_zero]; exact hB
    | succ N ih =>
      obtain hex := happ (Bs N) N ih
      have hspec : EntrywiseNormLE (L (step (Bs N) N) - Bs N) (q ^ (N + 1)) := by
        simp only [step, dif_pos hex]; exact hex.choose_spec
      rw [hBsS]
      have := hspec.neg
      rwa [neg_sub] at this
  let Cs : ℕ → Matrix m n Ω := fun N => step (Bs N) N
  have hCs : ∀ N, EntrywiseNormLE (Cs N) (1 * q ^ N) := by
    intro N
    apply hlow
    have e : L (Cs N) = Bs N - Bs (N + 1) := by rw [hBsS]; abel
    rw [e, one_mul]
    refine ((hBs N).sub (hBs (N + 1))).mono (max_le le_rfl ?_)
    rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hq0 N) hq1'
  have hpart : ∀ N, L (∑ n ∈ Finset.range N, Cs n) = B - Bs N := by
    intro N
    induction N with
    | zero => simp [hL0, hBs0]
    | succ N ih =>
      rw [Finset.sum_range_succ, hadd, ih, hBsS]; abel
  obtain ⟨S, hS⟩ := exists_sum_of_geometric_bound Cs zero_le_one hq0 hq1 hCs
  have hLS : L S = B := by
    rw [← sub_eq_zero]
    apply EntrywiseNormLE.eq_zero
    intro ε hε
    have h1q : 0 < 1 - q := by linarith
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (mul_pos hε h1q) hq1
    have e : L S - B = L (S - ∑ n ∈ Finset.range N, Cs n) - Bs N := by
      have := hadd (S - ∑ n ∈ Finset.range N, Cs n) (∑ n ∈ Finset.range N, Cs n)
      rw [sub_add_cancel, hpart] at this
      rw [this]; abel
    rw [e]
    have hb1 : EntrywiseNormLE (L (S - ∑ n ∈ Finset.range N, Cs n)) (1 * q ^ N / (1 - q)) := hup _ _ (hS N)
    have hqN : 0 ≤ q ^ N := pow_nonneg hq0 N
    refine (hb1.sub (hBs N)).mono (max_le ?_ ?_)
    · rw [one_mul, div_le_iff₀ h1q]; linarith
    · nlinarith
  exact ⟨S, hlow S 1 (hLS ▸ hB), hLS⟩

theorem riccati_existsUnique_of_isometry [CompleteSpace Ω] {d₁ d₂ : Type} [Fintype d₁] [Fintype d₂]
    (L : Matrix d₂ d₁ Ω → Matrix d₂ d₁ Ω)
    (hadd : ∀ X Y, L (X + Y) = L X + L Y) (hlow : ∀ X r, EntrywiseNormLE (L X) r → EntrywiseNormLE X r)
    (hup : ∀ X r, EntrywiseNormLE X r → EntrywiseNormLE (L X) r) (honto : ∀ B, EntrywiseNormLE B 1 → ∃ C, L C = B)
    (A₁₂ : Matrix d₁ d₂ Ω) (A₂₁ : Matrix d₂ d₁ Ω) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (h12 : EntrywiseNormLE A₁₂ ρ) (h21 : EntrywiseNormLE A₂₁ ρ) :
    ∃! C : Matrix d₂ d₁ Ω, IsSmallMatrix C ∧ L C = -A₂₁ + C * A₁₂ * C := by
  classical
  have hsub : ∀ X Y, L (X - Y) = L X - L Y := by
    intro X Y; have := hadd (X - Y) Y; rw [sub_add_cancel] at this; rw [this]; abel
  have hid : ∀ X Y : Matrix d₂ d₁ Ω,
      X * A₁₂ * X - Y * A₁₂ * Y = (X - Y) * A₁₂ * X + Y * A₁₂ * (X - Y) := by
    intro X Y
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
  have hq : ∀ (X Y : Matrix d₂ d₁ Ω) (δ b : ℝ), 0 ≤ δ → 0 ≤ b → EntrywiseNormLE (X - Y) δ → EntrywiseNormLE X b →
      EntrywiseNormLE Y b → EntrywiseNormLE (X * A₁₂ * X - Y * A₁₂ * Y) (δ * ρ * b) := by
    intro X Y δ b hδ hb hXY hX hY
    rw [hid]
    have t1 : EntrywiseNormLE ((X - Y) * A₁₂ * X) (δ * ρ * b) :=
      (hXY.mul h12 hδ hρ0).mul hX (mul_nonneg hδ hρ0) hb
    have t2 : EntrywiseNormLE (Y * A₁₂ * (X - Y)) (b * ρ * δ) :=
      (hY.mul h12 hb hρ0).mul hXY (mul_nonneg hb hρ0) hδ
    exact (t1.add t2).mono (max_le le_rfl (le_of_eq (by ring)))
  have huniq : ∀ C C' : Matrix d₂ d₁ Ω, IsSmallMatrix C → IsSmallMatrix C' → L C = -A₂₁ + C * A₁₂ * C →
      L C' = -A₂₁ + C' * A₁₂ * C' → C = C' := by
    intro C C' hC hC' eC eC'
    set b := max (maxNorm C) (maxNorm C')
    have hb0 : 0 ≤ b := le_max_of_le_left (maxNorm_nonneg C)
    have hb1 : b < 1 := max_lt (maxNorm_lt_one_of_isSmallMatrix hC) (maxNorm_lt_one_of_isSmallMatrix hC')
    have hX : EntrywiseNormLE C b := (entrywiseNormLE_maxNorm C).mono (le_max_left _ _)
    have hY : EntrywiseNormLE C' b := (entrywiseNormLE_maxNorm C').mono (le_max_right _ _)
    set δ := maxNorm (C - C')
    have hδ0' : 0 ≤ δ := maxNorm_nonneg _
    have hd := hq C C' δ b hδ0' hb0 (entrywiseNormLE_maxNorm _) hX hY
    have e : L (C - C') = C * A₁₂ * C - C' * A₁₂ * C' := by rw [hsub, eC, eC']; abel
    rw [← e] at hd
    have h2 := maxNorm_le (by positivity) (hlow _ _ hd)
    have hδ0 : δ = 0 := by
      by_contra hne
      have hpos : 0 < δ := lt_of_le_of_ne hδ0' (Ne.symm hne)
      have h3 : ρ * b < 1 := by nlinarith
      have : δ * ρ * b < δ := by nlinarith
      linarith
    have : EntrywiseNormLE (C - C') 0 := hδ0 ▸ entrywiseNormLE_maxNorm (C - C')
    exact sub_eq_zero.1 (EntrywiseNormLE.eq_zero fun ε hε => this.mono hε.le)
  let Ph : Matrix d₂ d₁ Ω → Matrix d₂ d₁ Ω := fun C =>
    if h : ∃ X, L X = -A₂₁ + C * A₁₂ * C then h.choose else 0
  have hrhs : ∀ C : Matrix d₂ d₁ Ω, EntrywiseNormLE C ρ → EntrywiseNormLE (-A₂₁ + C * A₁₂ * C) ρ := by
    intro C hC
    have t : EntrywiseNormLE (C * A₁₂ * C) (ρ * ρ * ρ) :=
      (hC.mul h12 hρ0 hρ0).mul hC (mul_nonneg hρ0 hρ0) hρ0
    refine (h21.neg.add t).mono (max_le le_rfl ?_)
    have : ρ * ρ ≤ 1 := by nlinarith
    nlinarith [mul_nonneg hρ0 hρ0]
  have hPh : ∀ C : Matrix d₂ d₁ Ω, EntrywiseNormLE C ρ → L (Ph C) = -A₂₁ + C * A₁₂ * C ∧ EntrywiseNormLE (Ph C) ρ := by
    intro C hC
    have hex : ∃ X, L X = -A₂₁ + C * A₁₂ * C := honto _ ((hrhs C hC).mono hρ1.le)
    have e : L (Ph C) = -A₂₁ + C * A₁₂ * C := by simp only [Ph, dif_pos hex]; exact hex.choose_spec
    exact ⟨e, hlow _ _ (e ▸ hrhs C hC)⟩
  let Cs : ℕ → Matrix d₂ d₁ Ω := fun N => Nat.rec 0 (fun _ C => Ph C) N
  have hCs0 : Cs 0 = 0 := rfl
  have hCsS : ∀ N, Cs (N + 1) = Ph (Cs N) := fun N => rfl
  have hCsρ : ∀ N, EntrywiseNormLE (Cs N) ρ := by
    intro N; induction N with
    | zero => exact EntrywiseNormLE.zero ρ hρ0
    | succ N ih => rw [hCsS]; exact (hPh _ ih).2
  set θ := ρ * ρ with hθ
  have hθ0 : 0 ≤ θ := mul_nonneg hρ0 hρ0
  have hθ1 : θ < 1 := by nlinarith
  let Ds : ℕ → Matrix d₂ d₁ Ω := fun N => Cs (N + 1) - Cs N
  have hDs : ∀ N, EntrywiseNormLE (Ds N) (ρ * θ ^ N) := by
    intro N; induction N with
    | zero =>
      simp only [Ds, hCs0, sub_zero, pow_zero, mul_one]; exact hCsρ 1
    | succ N ih =>
      apply hlow
      have e1 : L (Cs (N + 1 + 1)) = -A₂₁ + Cs (N + 1) * A₁₂ * Cs (N + 1) :=
        (hPh _ (hCsρ (N + 1))).1
      have e2 : L (Cs (N + 1)) = -A₂₁ + Cs N * A₁₂ * Cs N := (hPh _ (hCsρ N)).1
      have e : L (Ds (N + 1)) = Cs (N + 1) * A₁₂ * Cs (N + 1) - Cs N * A₁₂ * Cs N := by
        show L (Cs (N + 1 + 1) - Cs (N + 1)) = _
        rw [hsub, e1, e2]; abel
      rw [e]
      refine (hq (Cs (N + 1)) (Cs N) _ ρ (mul_nonneg hρ0 (pow_nonneg hθ0 N)) hρ0 ih (hCsρ (N + 1))
        (hCsρ N)).mono (le_of_eq ?_)
      rw [pow_succ, hθ]; ring
  have htel : ∀ N, ∑ n ∈ Finset.range N, Ds n = Cs N := by
    intro N; induction N with
    | zero => simp [hCs0]
    | succ N ih => rw [Finset.sum_range_succ, ih]; simp only [Ds]; abel
  obtain ⟨S, hS⟩ := exists_sum_of_geometric_bound Ds hρ0 hθ0 hθ1 hDs
  simp only [htel] at hS
  have h1θ : 0 < 1 - θ := by linarith
  obtain ⟨N0, hN0⟩ := exists_pow_lt_of_lt_one h1θ hθ1
  have hSρ : EntrywiseNormLE S ρ := by
    have e : S = Cs N0 + (S - Cs N0) := by abel
    rw [e]
    refine ((hCsρ N0).add (hS N0)).mono (max_le le_rfl ?_)
    rw [div_le_iff₀ h1θ]; nlinarith
  have hsol : L S = -A₂₁ + S * A₁₂ * S := by
    rw [← sub_eq_zero]
    apply EntrywiseNormLE.eq_zero
    intro ε hε
    have key : ∀ N, EntrywiseNormLE (L S - (-A₂₁ + S * A₁₂ * S)) (ρ * θ ^ N / (1 - θ) * (1 + ρ * ρ)) := by
      intro N
      have e : L S - (-A₂₁ + S * A₁₂ * S) =
          L (S - Cs (N + 1)) + (Cs N * A₁₂ * Cs N - S * A₁₂ * S) := by
        have h1 := hsub S (Cs (N + 1))
        rw [hCsS, (hPh _ (hCsρ N)).1] at h1
        rw [h1]; abel
      rw [e]
      have b1 : EntrywiseNormLE (L (S - Cs (N + 1))) (ρ * θ ^ (N + 1) / (1 - θ)) := hup _ _ (hS (N + 1))
      have hpos : 0 ≤ ρ * θ ^ N / (1 - θ) :=
        div_nonneg (mul_nonneg hρ0 (pow_nonneg hθ0 N)) h1θ.le
      have b2 : EntrywiseNormLE (Cs N * A₁₂ * Cs N - S * A₁₂ * S) (ρ * θ ^ N / (1 - θ) * ρ * ρ) := by
        have hd : EntrywiseNormLE (Cs N - S) (ρ * θ ^ N / (1 - θ)) := by
          have := (hS N).neg; rwa [neg_sub] at this
        exact hq _ _ _ ρ hpos hρ0 hd (hCsρ N) hSρ
      have hle : ρ * θ ^ (N + 1) / (1 - θ) ≤ ρ * θ ^ N / (1 - θ) := by
        apply div_le_div_of_nonneg_right _ h1θ.le
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (pow_nonneg hθ0 N) hθ1.le) hρ0
      refine (b1.add b2).mono (max_le ?_ ?_)
      · nlinarith [mul_nonneg hρ0 hρ0]
      · nlinarith [mul_nonneg hρ0 hρ0]
    have h1 : 0 < 1 + ρ * ρ := by nlinarith
    have hc : 0 < (1 - θ) * ε / (1 + ρ * ρ) := by positivity
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hc hθ1
    refine (key N).mono ?_
    rw [lt_div_iff₀ h1] at hN
    rw [div_mul_eq_mul_div, div_le_iff₀ h1θ]
    have h4 : ρ * (θ ^ N * (1 + ρ * ρ)) ≤ 1 * (θ ^ N * (1 + ρ * ρ)) :=
      mul_le_mul_of_nonneg_right hρ1.le (by positivity)
    calc ρ * θ ^ N * (1 + ρ * ρ) = ρ * (θ ^ N * (1 + ρ * ρ)) := by ring
      _ ≤ 1 * (θ ^ N * (1 + ρ * ρ)) := h4
      _ ≤ ε * (1 - θ) := by linarith
  exact ⟨S, ⟨isSmallMatrix_of_entrywiseNormLE hSρ hρ1, hsol⟩,
    fun C' hC' => huniq _ _ hC'.1 (isSmallMatrix_of_entrywiseNormLE hSρ hρ1) hC'.2 hsol⟩

end Compl

end Foliation.AllRanks.Local.SplittingOperator

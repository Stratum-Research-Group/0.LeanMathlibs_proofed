import Mathlib
namespace Desingularization.FunctorialResolution.BigCellCharts

open MvPowerSeries

section

variable {k σ : Type*} [CommRing k]

def OrderAtLeast (m : ℕ) (f : MvPowerSeries σ k) : Prop := ∀ d : σ →₀ ℕ, d.degree < m → coeff d f = 0

lemma orderAtLeast_iff_le_order {m : ℕ} {f : MvPowerSeries σ k} : OrderAtLeast m f ↔ (m : ℕ∞) ≤ f.order := by
  constructor
  · intro h; exact nat_le_order h
  · intro h d hd; exact coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hd) h)

lemma orderAtLeast_order_zero (f : MvPowerSeries σ k) : OrderAtLeast 0 f := fun _ hd => absurd hd (Nat.not_lt_zero _)

lemma orderAtLeast_zero (m : ℕ) : OrderAtLeast m (0 : MvPowerSeries σ k) := fun _ _ => by simp

lemma OrderAtLeast.add {m : ℕ} {f g : MvPowerSeries σ k} (hf : OrderAtLeast m f) (hg : OrderAtLeast m g) : OrderAtLeast m (f + g) :=
  fun d hd => by simp [hf d hd, hg d hd]

lemma OrderAtLeast.neg {m : ℕ} {f : MvPowerSeries σ k} (hf : OrderAtLeast m f) : OrderAtLeast m (-f) :=
  fun d hd => by simp [hf d hd]

lemma OrderAtLeast.mono {m m' : ℕ} {f : MvPowerSeries σ k} (h : m' ≤ m) (hf : OrderAtLeast m f) : OrderAtLeast m' f :=
  fun d hd => hf d (lt_of_lt_of_le hd h)

lemma OrderAtLeast.mul {a b : ℕ} {f g : MvPowerSeries σ k} (hf : OrderAtLeast a f) (hg : OrderAtLeast b g) :
    OrderAtLeast (a + b) (f * g) := by
  rw [orderAtLeast_iff_le_order] at *
  calc ((a + b : ℕ) : ℕ∞) = (a : ℕ∞) + b := by push_cast; rfl
    _ ≤ f.order + g.order := add_le_add hf hg
    _ ≤ (f * g).order := le_order_mul

lemma OrderAtLeast.sum {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries σ k)
    (h : ∀ i ∈ s, OrderAtLeast m (f i)) : OrderAtLeast m (∑ i ∈ s, f i) := fun d hd => by
  rw [map_sum]; exact Finset.sum_eq_zero fun i hi => h i hi d hd

lemma eq_zero_of_orderAtLeast {f : MvPowerSeries σ k} (h : ∀ m, OrderAtLeast m f) : f = 0 := by
  ext d; simpa using h (d.degree + 1) d (Nat.lt_succ_self _)

lemma orderAtLeast_one_iff {f : MvPowerSeries σ k} : OrderAtLeast 1 f ↔ constantCoeff f = 0 := by
  constructor
  · intro h; rw [← coeff_zero_eq_constantCoeff_apply]; exact h 0 (by simp)
  · intro h d hd
    have : d = 0 := by
      have : d.degree = 0 := by omega
      exact (Finsupp.degree_eq_zero_iff d).mp this
    subst this; rw [coeff_zero_eq_constantCoeff_apply]; exact h

end

section

variable {k σ : Type*} [CommRing k] {n : Type*} [Fintype n] [DecidableEq n]

def EntriesOrderAtLeast (m : ℕ) (A : Matrix n n (MvPowerSeries σ k)) : Prop := ∀ i j, OrderAtLeast m (A i j)

lemma entriesOrderAtLeast_zero (m : ℕ) : EntriesOrderAtLeast m (0 : Matrix n n (MvPowerSeries σ k)) := fun _ _ => orderAtLeast_zero m

lemma entriesOrderAtLeast_order_zero (A : Matrix n n (MvPowerSeries σ k)) : EntriesOrderAtLeast 0 A := fun _ _ => orderAtLeast_order_zero _

lemma EntriesOrderAtLeast.add {m : ℕ} {A B : Matrix n n (MvPowerSeries σ k)} (hA : EntriesOrderAtLeast m A) (hB : EntriesOrderAtLeast m B) :
    EntriesOrderAtLeast m (A + B) := fun i j => (hA i j).add (hB i j)

lemma EntriesOrderAtLeast.neg {m : ℕ} {A : Matrix n n (MvPowerSeries σ k)} (hA : EntriesOrderAtLeast m A) : EntriesOrderAtLeast m (-A) :=
  fun i j => (hA i j).neg

lemma EntriesOrderAtLeast.mono {m m' : ℕ} {A : Matrix n n (MvPowerSeries σ k)} (h : m' ≤ m) (hA : EntriesOrderAtLeast m A) :
    EntriesOrderAtLeast m' A := fun i j => (hA i j).mono h

lemma EntriesOrderAtLeast.mul {a b : ℕ} {A B : Matrix n n (MvPowerSeries σ k)} (hA : EntriesOrderAtLeast a A) (hB : EntriesOrderAtLeast b B) :
    EntriesOrderAtLeast (a + b) (A * B) := fun i j => by
  rw [Matrix.mul_apply]; exact OrderAtLeast.sum _ _ fun l _ => (hA i l).mul (hB l j)

lemma EntriesOrderAtLeast.eq_zero {A : Matrix n n (MvPowerSeries σ k)} (h : ∀ m, EntriesOrderAtLeast m A) : A = 0 := by
  exact Matrix.ext fun i j => eq_zero_of_orderAtLeast fun m => h m i j

theorem existsUnique_fixedPoint_of_contracting (Φ : Matrix n n (MvPowerSeries σ k) → Matrix n n (MvPowerSeries σ k))
    (h0 : EntriesOrderAtLeast 1 (Φ 0))
    (hΦ : ∀ m x y, EntriesOrderAtLeast 1 x → EntriesOrderAtLeast 1 y → EntriesOrderAtLeast m (x - y) → EntriesOrderAtLeast (m + 1) (Φ x - Φ y)) :
    ∃! b, EntriesOrderAtLeast 1 b ∧ Φ b = b := by
  let b : ℕ → Matrix n n (MvPowerSeries σ k) := fun N => Φ^[N] 0
  have hb : ∀ N, b (N + 1) = Φ (b N) := fun N => Function.iterate_succ_apply' Φ N 0
  have h1 : ∀ N, EntriesOrderAtLeast 1 (b N) ∧ EntriesOrderAtLeast (N + 1) (b (N + 1) - b N) := by
    intro N
    induction N with
    | zero =>
      refine ⟨entriesOrderAtLeast_zero 1, ?_⟩
      rw [hb]; simpa [b] using h0
    | succ N ih =>
      have hN1 : EntriesOrderAtLeast 1 (b (N + 1)) := by
        rw [hb]
        have := hΦ 0 (b N) 0 ih.1 (entriesOrderAtLeast_zero 1) (entriesOrderAtLeast_order_zero _)
        simpa using this.add h0
      refine ⟨hN1, ?_⟩
      rw [hb (N + 1), hb N]
      rw [hb N] at hN1 ih
      exact hΦ (N + 1) _ _ hN1 ih.1 ih.2
  have h2 : ∀ N M, N ≤ M → EntriesOrderAtLeast (N + 1) (b M - b N) := by
    intro N M hNM
    induction M, hNM using Nat.le_induction with
    | base => simpa using entriesOrderAtLeast_zero (N + 1)
    | succ M hNM ih =>
      have e : b (M + 1) - b N = (b (M + 1) - b M) + (b M - b N) := by abel
      rw [e]; exact ((h1 M).2.mono (by omega)).add ih
  let B : Matrix n n (MvPowerSeries σ k) :=
    Matrix.of fun i j => (fun d => coeff d (b d.degree i j) : MvPowerSeries σ k)
  have hB : ∀ N, EntriesOrderAtLeast (N + 1) (B - b N) := by
    intro N i j d hd
    have hd' : d.degree ≤ N := by omega
    have := h2 _ _ hd' i j d (Nat.lt_succ_self _)
    simp only [Matrix.sub_apply, map_sub] at this ⊢
    rw [sub_eq_zero] at this ⊢
    exact this.symm
  have hB1 : EntriesOrderAtLeast 1 B := by simpa [b] using hB 0
  have hB' : Φ B = B := by
    rw [← sub_eq_zero]
    refine EntriesOrderAtLeast.eq_zero fun m => ?_
    have e : Φ B - B = (Φ B - Φ (b m)) + -(B - b (m + 1)) := by rw [hb]; abel
    rw [e]
    exact ((hΦ (m + 1) B (b m) hB1 (h1 m).1 (hB m)).mono (by omega)).add
      ((hB (m + 1)).neg.mono (by omega))
  refine ⟨B, ⟨hB1, hB'⟩, ?_⟩
  rintro y ⟨hy1, hy⟩
  have : ∀ m, EntriesOrderAtLeast m (y - B) := by
    intro m
    induction m with
    | zero => exact entriesOrderAtLeast_order_zero _
    | succ m ih =>
      have := hΦ m y B hy1 hB1 ih
      rwa [hy, hB'] at this
  exact sub_eq_zero.mp (EntriesOrderAtLeast.eq_zero this)

end

section

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

def mask (S : Finset (n × n)) (b : Matrix n n R) : Matrix n n R :=
  Matrix.of fun i j => if (i, j) ∈ S then b i j else 0

def cellChart (L : List (Finset (n × n))) (b : Matrix n n R) : Matrix n n R :=
  (L.map fun S => 1 + mask S b).prod

def linearPart (L : List (Finset (n × n))) (b : Matrix n n R) : Matrix n n R :=
  (L.map fun S => mask S b).sum

def support (L : List (Finset (n × n))) : Finset (n × n) :=
  Finset.univ.filter fun p => L.countP (fun S => decide (p ∈ S)) = 1

structure IsClosedDisjointFamily (L : List (Finset (n × n))) : Prop where
  count_le_one : ∀ p : n × n, L.countP (fun S => decide (p ∈ S)) ≤ 1
  support_trans : ∀ i l j : n, (i, l) ∈ support L → (l, j) ∈ support L → (i, j) ∈ support L

def SupportedIn (U : Finset (n × n)) (b : Matrix n n R) : Prop := mask U b = b

lemma supportedIn_iff {U : Finset (n × n)} {b : Matrix n n R} : SupportedIn U b ↔ ∀ i j, (i, j) ∉ U → b i j = 0 := by
  constructor
  · intro h i j hij; rw [← h]; simp [mask, hij]
  · intro h; ext i j; simp only [mask, Matrix.of_apply]; split_ifs with hij
    · rfl
    · exact (h i j hij).symm

lemma mem_support_of_mem {L : List (Finset (n × n))} (hP : IsClosedDisjointFamily L) {S : Finset (n × n)} (hS : S ∈ L)
    {p : n × n} (hp : p ∈ S) : p ∈ support L := by
  simp only [support, Finset.mem_filter, Finset.mem_univ, true_and]
  have h1 : 0 < L.countP (fun S => decide (p ∈ S)) := List.countP_pos_iff.mpr ⟨S, hS, by simpa using hp⟩
  have h2 := hP.count_le_one p
  omega

lemma mask_sub (S : Finset (n × n)) (x y : Matrix n n R) : mask S (x - y) = mask S x - mask S y := by
  ext i j; simp only [mask, Matrix.of_apply, Matrix.sub_apply]; split_ifs <;> simp

lemma mask_add (S : Finset (n × n)) (x y : Matrix n n R) : mask S (x + y) = mask S x + mask S y := by
  ext i j; simp only [mask, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp

lemma mask_zero (S : Finset (n × n)) : mask S (0 : Matrix n n R) = 0 := by
  ext i j; simp [mask]

lemma mask_mask (S : Finset (n × n)) (x : Matrix n n R) : mask S (mask S x) = mask S x := by
  ext i j; simp only [mask, Matrix.of_apply]; split_ifs <;> rfl

lemma SupportedIn.add {U : Finset (n × n)} {x y : Matrix n n R} (hx : SupportedIn U x) (hy : SupportedIn U y) : SupportedIn U (x + y) := by
  rw [SupportedIn, mask_add, hx, hy]

lemma SupportedIn.sub {U : Finset (n × n)} {x y : Matrix n n R} (hx : SupportedIn U x) (hy : SupportedIn U y) : SupportedIn U (x - y) := by
  rw [SupportedIn, mask_sub, hx, hy]

lemma supportedIn_zero (U : Finset (n × n)) : SupportedIn U (0 : Matrix n n R) := mask_zero U

lemma supportedIn_mask {U S : Finset (n × n)} (h : S ⊆ U) (x : Matrix n n R) : SupportedIn U (mask S x) := by
  rw [supportedIn_iff]; intro i j hij; simp only [mask, Matrix.of_apply]
  split_ifs with h'
  · exact absurd (h h') hij
  · rfl

lemma supportedIn_mul {U : Finset (n × n)} (hU : ∀ i l j : n, (i, l) ∈ U → (l, j) ∈ U → (i, j) ∈ U)
    {x y : Matrix n n R} (hx : SupportedIn U x) (hy : SupportedIn U y) : SupportedIn U (x * y) := by
  rw [supportedIn_iff] at *
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases h1 : (i, l) ∈ U
  · by_cases h2 : (l, j) ∈ U
    · exact absurd (hU i l j h1 h2) hij
    · rw [hy l j h2, mul_zero]
  · rw [hx i l h1, zero_mul]

lemma cellChart_nil (b : Matrix n n R) : cellChart [] b = 1 := by simp [cellChart]

lemma cellChart_cons (S : Finset (n × n)) (L : List (Finset (n × n))) (b : Matrix n n R) :
    cellChart (S :: L) b = (1 + mask S b) * cellChart L b := by simp [cellChart]

lemma cellChart_append (L L' : List (Finset (n × n))) (b : Matrix n n R) :
    cellChart (L ++ L') b = cellChart L b * cellChart L' b := by simp [cellChart]

lemma cellChart_zero (L : List (Finset (n × n))) : cellChart L (0 : Matrix n n R) = 1 := by
  simp [cellChart, mask_zero]

lemma cellChart_sub_one_supportedIn_of_trans {U : Finset (n × n)} (hU : ∀ i l j : n, (i, l) ∈ U → (l, j) ∈ U → (i, j) ∈ U)
    (b : Matrix n n R) : ∀ L : List (Finset (n × n)), (∀ S ∈ L, S ⊆ U) → SupportedIn U (cellChart L b - 1)
  | [], _ => by rw [cellChart_nil, sub_self]; exact supportedIn_zero U
  | S :: L, h => by
    have ih := cellChart_sub_one_supportedIn_of_trans hU b L fun S' hS' => h S' (List.mem_cons_of_mem _ hS')
    have hS := supportedIn_mask (h S List.mem_cons_self) b
    have e : cellChart (S :: L) b - 1 = (cellChart L b - 1) + mask S b + mask S b * (cellChart L b - 1) := by
      rw [cellChart_cons]; noncomm_ring
    rw [e]; exact (ih.add hS).add (supportedIn_mul hU hS ih)

lemma cellChart_sub_one_supportedIn {L : List (Finset (n × n))} (hP : IsClosedDisjointFamily L) (b : Matrix n n R) :
    SupportedIn (support L) (cellChart L b - 1) :=
  cellChart_sub_one_supportedIn_of_trans hP.support_trans b L fun _ hS _ hp => mem_support_of_mem hP hS hp

lemma linearPart_cons (S : Finset (n × n)) (L : List (Finset (n × n))) (b : Matrix n n R) :
    linearPart (S :: L) b = mask S b + linearPart L b := by simp [linearPart]

lemma linearPart_apply (L : List (Finset (n × n))) (b : Matrix n n R) (i j : n) :
    linearPart L b i j = (L.countP (fun S => decide ((i, j) ∈ S)) : R) * b i j := by
  induction L with
  | nil => simp [linearPart]
  | cons S L ih =>
    rw [linearPart_cons, Matrix.add_apply, ih, List.countP_cons]
    simp only [mask, Matrix.of_apply]
    by_cases h : (i, j) ∈ S <;> simp [h]; ring

lemma linearPart_eq_mask_support {L : List (Finset (n × n))} (hP : IsClosedDisjointFamily L) (b : Matrix n n R) : linearPart L b = mask (support L) b := by
  ext i j
  rw [linearPart_apply]
  simp only [mask, support, Matrix.of_apply, Finset.mem_filter, Finset.mem_univ, true_and]
  have h := hP.count_le_one (i, j)
  split_ifs with h1
  · rw [h1]; simp
  · have : L.countP (fun S => decide ((i, j) ∈ S)) = 0 := by omega
    rw [this]; simp

lemma mask_map {R' : Type*} [CommRing R'] (φ : R →+* R') (S : Finset (n × n)) (b : Matrix n n R) :
    (mask S b).map φ = mask S (b.map φ) := by
  ext i j; simp only [Matrix.map_apply, mask, Matrix.of_apply]; split_ifs <;> simp

lemma cellChart_map {R' : Type*} [CommRing R'] (φ : R →+* R') (L : List (Finset (n × n)))
    (b : Matrix n n R) : (cellChart L b).map φ = cellChart L (b.map φ) := by
  have hm : ∀ S : Finset (n × n), φ.mapMatrix (1 + mask S b) = 1 + mask S (b.map φ) := by
    intro S
    rw [map_add, map_one]; congr 1
    exact mask_map φ S b
  change φ.mapMatrix (cellChart L b) = _
  simp only [cellChart, map_list_prod, List.map_map]
  congr 1
  exact List.map_congr_left fun S _ => hm S

end

section

variable {k σ : Type*} [CommRing k] {n : Type*} [Fintype n] [DecidableEq n]

lemma EntriesOrderAtLeast.mask {m : ℕ} {b : Matrix n n (MvPowerSeries σ k)} (h : EntriesOrderAtLeast m b) (S : Finset (n × n)) :
    EntriesOrderAtLeast m (mask S b) := fun i j => by
  simp only [_root_.Desingularization.FunctorialResolution.BigCellCharts.mask, Matrix.of_apply]; split_ifs
  · exact h i j
  · exact orderAtLeast_zero m

lemma entriesOrderAtLeast_cellChart_sub_one (L : List (Finset (n × n))) {x : Matrix n n (MvPowerSeries σ k)} (hx : EntriesOrderAtLeast 1 x) :
    EntriesOrderAtLeast 1 (cellChart L x - 1) := by
  induction L with
  | nil => simpa [cellChart_nil] using entriesOrderAtLeast_zero 1
  | cons S L ih =>
    have e : cellChart (S :: L) x - 1 = (cellChart L x - 1) + mask S x + mask S x * (cellChart L x - 1) := by
      rw [cellChart_cons]; noncomm_ring
    rw [e]; exact (ih.add (hx.mask S)).add (((hx.mask S).mul ih).mono (by omega))

lemma entriesOrderAtLeast_cellChart_sub (L : List (Finset (n × n))) {m : ℕ} {x y : Matrix n n (MvPowerSeries σ k)}
    (hx : EntriesOrderAtLeast 1 x) (hy : EntriesOrderAtLeast 1 y) (hxy : EntriesOrderAtLeast m (x - y)) : EntriesOrderAtLeast m (cellChart L x - cellChart L y) := by
  induction L with
  | nil => simpa [cellChart_nil] using entriesOrderAtLeast_zero m
  | cons S L ih =>
    have e : cellChart (S :: L) x - cellChart (S :: L) y = (cellChart L x - cellChart L y) + mask S (x - y)
        + mask S (x - y) * (cellChart L x - 1) + mask S y * (cellChart L x - cellChart L y) := by
      rw [cellChart_cons, cellChart_cons, mask_sub]; noncomm_ring
    rw [e]
    refine ((ih.add (hxy.mask S)).add ?_).add ?_
    · exact ((hxy.mask S).mul (entriesOrderAtLeast_cellChart_sub_one L hx)).mono (by omega)
    · exact ((hy.mask S).mul ih).mono (by omega)

lemma cellChart_sub_sub_linearPart (L : List (Finset (n × n))) {m : ℕ} {x y : Matrix n n (MvPowerSeries σ k)}
    (hx : EntriesOrderAtLeast 1 x) (hy : EntriesOrderAtLeast 1 y) (hxy : EntriesOrderAtLeast m (x - y)) :
    EntriesOrderAtLeast (m + 1) (cellChart L x - cellChart L y - linearPart L (x - y)) := by
  induction L with
  | nil => simpa [cellChart_nil, linearPart] using entriesOrderAtLeast_zero (m + 1)
  | cons S L ih =>
    have e : cellChart (S :: L) x - cellChart (S :: L) y - linearPart (S :: L) (x - y)
        = (cellChart L x - cellChart L y - linearPart L (x - y)) + mask S (x - y) * (cellChart L x - 1)
          + mask S y * (cellChart L x - cellChart L y) := by
      rw [cellChart_cons, cellChart_cons, linearPart_cons, mask_sub]; noncomm_ring
    rw [e]
    refine (ih.add ((hxy.mask S).mul (entriesOrderAtLeast_cellChart_sub_one L hx))).add ?_
    have := (hy.mask S).mul (entriesOrderAtLeast_cellChart_sub L hx hy hxy)
    rwa [Nat.add_comm] at this

theorem existsUnique_cellChart_eq (L : List (Finset (n × n))) (hP : IsClosedDisjointFamily L)
    (M : Matrix n n (MvPowerSeries σ k)) (hM : EntriesOrderAtLeast 1 (M - 1)) (hMs : SupportedIn (support L) (M - 1)) :
    ∃! b, (EntriesOrderAtLeast 1 b ∧ SupportedIn (support L) b) ∧ cellChart L b = M := by
  let U := support L
  let Φ : Matrix n n (MvPowerSeries σ k) → Matrix n n (MvPowerSeries σ k) :=
    fun b => mask U ((M - 1) - (cellChart L b - 1 - b))
  have hΦs : ∀ b, SupportedIn U (Φ b) := fun b => mask_mask U _
  have hfix1 : ∀ b, Φ b = b → cellChart L b = M := by
    intro b hb
    have hbs : SupportedIn U b := hb ▸ hΦs b
    have e : b - Φ b = -mask U (M - cellChart L b) := by
      simp only [Φ]
      rw [show M - 1 - (cellChart L b - 1 - b) = (M - cellChart L b) + b by abel, mask_add, hbs]; abel
    have hs : SupportedIn U (M - cellChart L b) := by
      have := hMs.sub (cellChart_sub_one_supportedIn hP b)
      rwa [show M - 1 - (cellChart L b - 1) = M - cellChart L b by abel] at this
    rw [hb, sub_self, hs, eq_comm, neg_eq_zero, sub_eq_zero] at e
    exact e.symm
  have hfix2 : ∀ b, SupportedIn U b → cellChart L b = M → Φ b = b := by
    intro b hbs hb
    simp only [Φ]
    rw [hb, show M - 1 - (M - 1 - b) = b by abel, hbs]
  have h0 : EntriesOrderAtLeast 1 (Φ 0) := by simpa [Φ, cellChart_zero] using hM.mask U
  have hΦ : ∀ m x y, EntriesOrderAtLeast 1 x → EntriesOrderAtLeast 1 y → EntriesOrderAtLeast m (x - y) → EntriesOrderAtLeast (m + 1) (Φ x - Φ y) := by
    intro m x y hx hy hxy
    have e : Φ x - Φ y = -mask U (cellChart L x - cellChart L y - linearPart L (x - y)) := by
      simp only [Φ]
      rw [linearPart_eq_mask_support hP, ← mask_sub, mask_sub U (cellChart L x - cellChart L y), mask_mask,
        show M - 1 - (cellChart L x - 1 - x) - (M - 1 - (cellChart L y - 1 - y)) = (x - y) - (cellChart L x - cellChart L y) by abel,
        mask_sub]
      abel
    rw [e]; exact ((cellChart_sub_sub_linearPart L hx hy hxy).mask U).neg
  obtain ⟨B, ⟨hB1, hB⟩, hu⟩ := existsUnique_fixedPoint_of_contracting Φ h0 hΦ
  exact ⟨B, ⟨⟨hB1, hB ▸ hΦs B⟩, hfix1 B hB⟩,
    fun y ⟨⟨hy1, hys⟩, hy⟩ => hu y ⟨hy1, hfix2 y hys hy⟩⟩

lemma cellChart_injOn (L : List (Finset (n × n))) (hP : IsClosedDisjointFamily L) {x y : Matrix n n (MvPowerSeries σ k)}
    (hx : EntriesOrderAtLeast 1 x) (hy : EntriesOrderAtLeast 1 y) (hxs : SupportedIn (support L) x) (hys : SupportedIn (support L) y)
    (h : cellChart L x = cellChart L y) : x = y :=
  (existsUnique_cellChart_eq L hP (cellChart L y) (entriesOrderAtLeast_cellChart_sub_one L hy) (cellChart_sub_one_supportedIn hP y)).unique
    ⟨⟨hx, hxs⟩, h⟩ ⟨⟨hy, hys⟩, rfl⟩

lemma entriesOrderAtLeast_cellChart_mul_sub_one (L : List (Finset (n × n))) {x y : Matrix n n (MvPowerSeries σ k)}
    (hx : EntriesOrderAtLeast 1 x) (hy : EntriesOrderAtLeast 1 y) : EntriesOrderAtLeast 1 (cellChart L x * cellChart L y - 1) := by
  have e : cellChart L x * cellChart L y - 1 = (cellChart L x - 1) + (cellChart L y - 1)
      + (cellChart L x - 1) * (cellChart L y - 1) := by noncomm_ring
  rw [e]
  exact ((entriesOrderAtLeast_cellChart_sub_one L hx).add (entriesOrderAtLeast_cellChart_sub_one L hy)).add
    (((entriesOrderAtLeast_cellChart_sub_one L hx).mul (entriesOrderAtLeast_cellChart_sub_one L hy)).mono (by omega))

lemma cellChart_mul_sub_one_supportedIn {L : List (Finset (n × n))} (hP : IsClosedDisjointFamily L) (x y : Matrix n n (MvPowerSeries σ k)) :
    SupportedIn (support L) (cellChart L x * cellChart L y - 1) := by
  have e : cellChart L x * cellChart L y - 1 = (cellChart L x - 1) + (cellChart L y - 1)
      + (cellChart L x - 1) * (cellChart L y - 1) := by noncomm_ring
  rw [e]
  exact ((cellChart_sub_one_supportedIn hP x).add (cellChart_sub_one_supportedIn hP y)).add
    (supportedIn_mul hP.support_trans (cellChart_sub_one_supportedIn hP x) (cellChart_sub_one_supportedIn hP y))

noncomputable def chartProduct (L : List (Finset (n × n))) (x y : Matrix n n (MvPowerSeries σ k)) :
    Matrix n n (MvPowerSeries σ k) :=
  Classical.epsilon fun b => (EntriesOrderAtLeast 1 b ∧ SupportedIn (support L) b) ∧ cellChart L b = cellChart L x * cellChart L y

lemma chartProduct_spec (L : List (Finset (n × n))) (hP : IsClosedDisjointFamily L) {x y : Matrix n n (MvPowerSeries σ k)}
    (hx : EntriesOrderAtLeast 1 x) (hy : EntriesOrderAtLeast 1 y) :
    (EntriesOrderAtLeast 1 (chartProduct L x y) ∧ SupportedIn (support L) (chartProduct L x y)) ∧ cellChart L (chartProduct L x y) = cellChart L x * cellChart L y :=
  Classical.epsilon_spec
    (existsUnique_cellChart_eq L hP _ (entriesOrderAtLeast_cellChart_mul_sub_one L hx hy) (cellChart_mul_sub_one_supportedIn hP x y)).exists

lemma chartProduct_eq (L : List (Finset (n × n))) (hP : IsClosedDisjointFamily L) {x y b : Matrix n n (MvPowerSeries σ k)}
    (hx : EntriesOrderAtLeast 1 x) (hy : EntriesOrderAtLeast 1 y) (hb : EntriesOrderAtLeast 1 b) (hbs : SupportedIn (support L) b)
    (h : cellChart L b = cellChart L x * cellChart L y) : chartProduct L x y = b :=
  cellChart_injOn L hP (chartProduct_spec L hP hx hy).1.1 hb (chartProduct_spec L hP hx hy).1.2 hbs
    ((chartProduct_spec L hP hx hy).2.trans h.symm)

lemma chartProduct_zero_right (L : List (Finset (n × n))) (hP : IsClosedDisjointFamily L) {x : Matrix n n (MvPowerSeries σ k)}
    (hx : EntriesOrderAtLeast 1 x) (hxs : SupportedIn (support L) x) : chartProduct L x 0 = x :=
  chartProduct_eq L hP hx (entriesOrderAtLeast_zero 1) hx hxs (by rw [cellChart_zero, mul_one])

lemma chartProduct_zero_left (L : List (Finset (n × n))) (hP : IsClosedDisjointFamily L) {y : Matrix n n (MvPowerSeries σ k)}
    (hy : EntriesOrderAtLeast 1 y) (hys : SupportedIn (support L) y) : chartProduct L 0 y = y :=
  chartProduct_eq L hP (entriesOrderAtLeast_zero 1) hy hy hys (by rw [cellChart_zero, one_mul])

lemma chartProduct_assoc (L : List (Finset (n × n))) (hP : IsClosedDisjointFamily L) {x y z : Matrix n n (MvPowerSeries σ k)}
    (hx : EntriesOrderAtLeast 1 x) (hy : EntriesOrderAtLeast 1 y) (hz : EntriesOrderAtLeast 1 z) : chartProduct L (chartProduct L x y) z = chartProduct L x (chartProduct L y z) := by
  have h1 := chartProduct_spec L hP hx hy
  have h2 := chartProduct_spec L hP hy hz
  have h3 := chartProduct_spec L hP hx h2.1.1
  refine chartProduct_eq L hP h1.1.1 hz h3.1.1 h3.1.2 ?_
  rw [h3.2, h2.2, h1.2, mul_assoc]

lemma map_chartProduct {τ k' : Type*} [CommRing k'] (L : List (Finset (n × n))) (hP : IsClosedDisjointFamily L)
    (φ : MvPowerSeries σ k →+* MvPowerSeries τ k') (hφ : ∀ f, OrderAtLeast 1 f → OrderAtLeast 1 (φ f))
    {x y : Matrix n n (MvPowerSeries σ k)} (hx : EntriesOrderAtLeast 1 x) (hy : EntriesOrderAtLeast 1 y) :
    (chartProduct L x y).map φ = chartProduct L (x.map φ) (y.map φ) := by
  have hm : ∀ {b : Matrix n n (MvPowerSeries σ k)}, EntriesOrderAtLeast 1 b → EntriesOrderAtLeast 1 (b.map φ) :=
    fun hb i j => hφ _ (hb i j)
  have hs := chartProduct_spec L hP hx hy
  refine (chartProduct_eq L hP (hm hx) (hm hy) (hm hs.1.1) ?_ ?_).symm
  · show mask _ _ = _
    rw [← mask_map, hs.1.2]
  · rw [← cellChart_map, ← cellChart_map, ← cellChart_map, hs.2, Matrix.map_mul]

end

section

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

lemma support_perm {L L' : List (Finset (n × n))} (h : L.Perm L') : support L = support L' := by
  ext p; simp [support, h.countP_eq]

lemma IsClosedDisjointFamily.of_perm {L L' : List (Finset (n × n))} (h : L.Perm L') (hP : IsClosedDisjointFamily L') : IsClosedDisjointFamily L :=
  ⟨fun p => (h.countP_eq _).trans_le (hP.count_le_one p), by rw [support_perm h]; exact hP.support_trans⟩

lemma cellChart_of_mask_eq_zero (L : List (Finset (n × n))) (z : Matrix n n R)
    (h : ∀ S ∈ L, mask S z = 0) : cellChart L z = 1 := by
  induction L with
  | nil => rfl
  | cons S L ih =>
    rw [cellChart_cons, h S (by simp), ih fun S' hS' => h S' (by simp [hS'])]; simp

lemma cellChart_of_mask_eq (L : List (Finset (n × n))) (hP : IsClosedDisjointFamily L) {S : Finset (n × n)} (hS : S ∈ L)
    (z : Matrix n n R) (hz : mask S z = z) : cellChart L z = 1 + z := by
  obtain ⟨L1, L2, rfl⟩ := List.append_of_mem hS
  have hout : ∀ S' ∈ L1 ++ L2, mask S' z = 0 := by
    intro S' hS'
    ext i j
    simp only [mask, Matrix.of_apply, Matrix.zero_apply]
    split_ifs with h1
    · rw [← hz]
      simp only [mask, Matrix.of_apply]
      split_ifs with h2
      · exfalso
        have hc := hP.count_le_one (i, j)
        rw [List.countP_append, List.countP_cons] at hc
        simp only [h2, decide_true, ite_true] at hc
        have hpos : 0 < (L1 ++ L2).countP (fun S => decide ((i, j) ∈ S)) :=
          List.countP_pos_iff.mpr ⟨S', hS', by simpa using h1⟩
        rw [List.countP_append] at hpos
        omega
      · rfl
    · rfl
  rw [cellChart_append, cellChart_cons, hz,
    cellChart_of_mask_eq_zero L1 z fun S' h => hout S' (List.mem_append_left _ h),
    cellChart_of_mask_eq_zero L2 z fun S' h => hout S' (List.mem_append_right _ h)]
  simp

end

section

variable {k σ : Type*} [CommRing k] {n : Type*} [Fintype n] [DecidableEq n]

theorem chartProduct_mask_of_mem (L : List (Finset (n × n))) (hP : IsClosedDisjointFamily L) {S : Finset (n × n)} (hS : S ∈ L)
    {x y : Matrix n n (MvPowerSeries σ k)} (hx : EntriesOrderAtLeast 1 x) (hy : EntriesOrderAtLeast 1 y)
    (hxy : mask S (mask S x * mask S y) = mask S x * mask S y) :
    chartProduct L (mask S x) (mask S y) = mask S x + mask S y + mask S x * mask S y := by
  have hSU : S ⊆ support L := fun _ hp => mem_support_of_mem hP hS hp
  refine chartProduct_eq L hP (hx.mask S) (hy.mask S)
    (((hx.mask S).add (hy.mask S)).add (((hx.mask S).mul (hy.mask S)).mono (by omega)))
    (((supportedIn_mask hSU x).add (supportedIn_mask hSU y)).add (supportedIn_mul hP.support_trans (supportedIn_mask hSU x) (supportedIn_mask hSU y))) ?_
  rw [cellChart_of_mask_eq L hP hS _ (by rw [mask_add, mask_add, mask_mask, mask_mask, hxy]),
    cellChart_of_mask_eq L hP hS _ (mask_mask S x), cellChart_of_mask_eq L hP hS _ (mask_mask S y)]
  noncomm_ring

end

section

variable {N : ℕ}

def diagonalPositions (N : ℕ) : Finset (Fin N × Fin N) := Finset.univ.filter fun p => p.1 = p.2

def rowBelowDiagonal (m : Fin N) : Finset (Fin N × Fin N) := Finset.univ.filter fun p => p.1 = m ∧ p.2 < m

def columnAboveDiagonal (m : Fin N) : Finset (Fin N × Fin N) := Finset.univ.filter fun p => p.2 = m ∧ p.1 < m

def blockLetters (r : ℕ) : List (Finset (Fin (r + 2) × Fin (r + 2))) :=
  diagonalPositions (r + 2) :: (((List.finRange (r + 2)).filter fun m => m.val < r).map rowBelowDiagonal ++
    ((List.finRange (r + 2)).filter fun m => m.val < r).map columnAboveDiagonal)

lemma countP_finRange_eq_one (q : Fin N → Prop) [DecidablePred q] (i : Fin N) (hq : ∀ m, q m ↔ m = i) :
    (List.finRange N).countP (fun m => decide (q m)) = 1 := by
  have : (fun m => decide (q m)) = (fun m => m == i) := by
    funext m; rw [Bool.eq_iff_iff]; simp [hq]
  rw [this]
  exact List.count_eq_one_of_mem (List.nodup_finRange N) (List.mem_finRange i)

lemma countP_finRange_eq_zero (q : Fin N → Prop) [DecidablePred q] (hq : ∀ m, ¬ q m) :
    (List.finRange N).countP (fun m => decide (q m)) = 0 :=
  List.countP_eq_zero.mpr fun m _ => by simpa using hq m

lemma countP_standardLetters (c : Fin N → Prop) [DecidablePred c] (i j : Fin N) :
    (diagonalPositions N :: (((List.finRange N).filter fun m => decide (c m)).map rowBelowDiagonal ++
      ((List.finRange N).filter fun m => decide (c m)).map columnAboveDiagonal)).countP (fun S => decide ((i, j) ∈ S)) =
    (if i = j then 1 else 0) + ((if j < i ∧ c i then 1 else 0) + (if i < j ∧ c j then 1 else 0)) := by
  simp only [List.countP_cons, List.countP_append, List.countP_map, List.countP_filter]
  have hl : (List.finRange N).countP (fun m => ((fun S => decide ((i, j) ∈ S)) ∘ rowBelowDiagonal) m && decide (c m)) =
      if j < i ∧ c i then 1 else 0 := by
    split_ifs with h
    · convert countP_finRange_eq_one (fun m => (i, j) ∈ rowBelowDiagonal m ∧ c m) i (fun m => by
        simp only [rowBelowDiagonal, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h' => h'.1.1.symm, fun h' => ⟨⟨h'.symm, h' ▸ h.1⟩, h' ▸ h.2⟩⟩) using 2
      simp
    · convert countP_finRange_eq_zero (fun m => (i, j) ∈ rowBelowDiagonal m ∧ c m) (fun _m => by
        simp only [rowBelowDiagonal, Finset.mem_filter, Finset.mem_univ, true_and]
        rintro ⟨⟨rfl, h'⟩, hc⟩; exact h ⟨h', hc⟩) using 2
      simp
  have hu : (List.finRange N).countP (fun m => ((fun S => decide ((i, j) ∈ S)) ∘ columnAboveDiagonal) m && decide (c m)) =
      if i < j ∧ c j then 1 else 0 := by
    split_ifs with h
    · convert countP_finRange_eq_one (fun m => (i, j) ∈ columnAboveDiagonal m ∧ c m) j (fun m => by
        simp only [columnAboveDiagonal, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h' => h'.1.1.symm, fun h' => ⟨⟨h'.symm, h' ▸ h.1⟩, h' ▸ h.2⟩⟩) using 2
      simp
    · convert countP_finRange_eq_zero (fun m => (i, j) ∈ columnAboveDiagonal m ∧ c m) (fun _m => by
        simp only [columnAboveDiagonal, Finset.mem_filter, Finset.mem_univ, true_and]
        rintro ⟨⟨rfl, h'⟩, hc⟩; exact h ⟨h', hc⟩) using 2
      simp
  rw [hl, hu]
  simp only [diagonalPositions, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : i = j <;> simp [h]

lemma countP_blockLetters (r : ℕ) (i j : Fin (r + 2)) : (blockLetters r).countP (fun S => decide ((i, j) ∈ S)) =
    (if i = j then 1 else 0) + ((if j < i ∧ i.val < r then 1 else 0) + (if i < j ∧ j.val < r then 1 else 0)) := by
  unfold blockLetters; exact countP_standardLetters (fun m : Fin (r + 2) => m.val < r) i j

lemma mem_support_blockLetters (r : ℕ) (i j : Fin (r + 2)) :
    (i, j) ∈ support (blockLetters r) ↔ i = j ∨ (i.val < r ∧ j.val < r) := by
  rw [support, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  rw [countP_blockLetters]
  rcases lt_trichotomy i j with h | h | h
  · have h' : i.val < j.val := h
    simp only [h, h.ne, not_lt.mpr h.le, if_false, true_and, false_and]
    constructor
    · intro hc; split_ifs at hc with h2 <;> first | exact Or.inr ⟨by omega, h2⟩ | simp at hc
    · rintro (h1 | ⟨_, h2⟩)
      · exact h1.elim
      · simp [h2]
  · subst h; simp
  · have h' : j.val < i.val := h
    simp only [h, h.ne', not_lt.mpr h.le, if_false, true_and, false_and]
    constructor
    · intro hc; split_ifs at hc with h2 <;> first | exact Or.inr ⟨h2, by omega⟩ | simp at hc
    · rintro (h1 | ⟨h2, _⟩)
      · exact h1.elim
      · simp [h2]

theorem isClosedDisjointFamily_blockLetters (r : ℕ) : IsClosedDisjointFamily (blockLetters r) where
  count_le_one := by
    rintro ⟨i, j⟩
    rw [countP_blockLetters]
    rcases lt_trichotomy i j with h | h | h
    · simp only [h, h.ne, not_lt.mpr h.le, if_false, true_and, false_and]; split_ifs <;> simp
    · subst h; simp
    · simp only [h, h.ne', not_lt.mpr h.le, if_false, true_and, false_and]; split_ifs <;> simp
  support_trans := by
    intro i l j h1 h2
    rw [mem_support_blockLetters] at *
    rcases h1 with rfl | ⟨h1, h1'⟩
    · exact h2
    · rcases h2 with rfl | ⟨h2, h2'⟩
      · exact Or.inr ⟨h1, h1'⟩
      · exact Or.inr ⟨h1, h2'⟩

variable {R : Type*} [CommRing R]

lemma mask_rowBelowDiagonal_mul (m : Fin N) (x y : Matrix (Fin N) (Fin N) R) :
    mask (rowBelowDiagonal m) x * mask (rowBelowDiagonal m) y = 0 := by
  ext i j
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  simp only [mask, rowBelowDiagonal, Matrix.of_apply, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h1 h2
  · exact absurd (h2.1 ▸ h1.2) (lt_irrefl _)
  all_goals simp

lemma mask_columnAboveDiagonal_mul (m : Fin N) (x y : Matrix (Fin N) (Fin N) R) :
    mask (columnAboveDiagonal m) x * mask (columnAboveDiagonal m) y = 0 := by
  ext i j
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  simp only [mask, columnAboveDiagonal, Matrix.of_apply, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h1 h2
  · exact absurd (h1.1 ▸ h2.2) (lt_irrefl _)
  all_goals simp

lemma mask_diagonalPositions_mul_apply (x y : Matrix (Fin N) (Fin N) R) (i j : Fin N) :
    (mask (diagonalPositions N) x * mask (diagonalPositions N) y) i j = if i = j then x i i * y i i else 0 := by
  rw [Matrix.mul_apply]
  simp only [mask, diagonalPositions, Matrix.of_apply, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with hij
  · subst hij; rw [Finset.sum_eq_single i] <;> intros <;> simp_all
  · refine Finset.sum_eq_zero fun l _ => ?_
    split_ifs with h1 h2 <;> simp_all

lemma mask_diagonalPositions_mul (x y : Matrix (Fin N) (Fin N) R) :
    mask (diagonalPositions N) (mask (diagonalPositions N) x * mask (diagonalPositions N) y) = mask (diagonalPositions N) x * mask (diagonalPositions N) y := by
  ext i j
  show (if (i, j) ∈ diagonalPositions N then _ else 0) = _
  split_ifs with h
  · rfl
  · rw [mask_diagonalPositions_mul_apply]
    simp only [diagonalPositions, Finset.mem_filter, Finset.mem_univ, true_and] at h
    simp [h]

end

section

variable {k σ : Type*} [CommRing k] {N : ℕ}

theorem chartProduct_rowBelowDiagonal (L : List (Finset (Fin N × Fin N))) (hP : IsClosedDisjointFamily L) {m : Fin N} (hm : rowBelowDiagonal m ∈ L)
    {x y : Matrix (Fin N) (Fin N) (MvPowerSeries σ k)} (hx : EntriesOrderAtLeast 1 x) (hy : EntriesOrderAtLeast 1 y) :
    chartProduct L (mask (rowBelowDiagonal m) x) (mask (rowBelowDiagonal m) y) = mask (rowBelowDiagonal m) (x + y) := by
  rw [chartProduct_mask_of_mem L hP hm hx hy (by rw [mask_rowBelowDiagonal_mul, mask_zero]), mask_rowBelowDiagonal_mul, add_zero, mask_add]

theorem chartProduct_columnAboveDiagonal (L : List (Finset (Fin N × Fin N))) (hP : IsClosedDisjointFamily L) {m : Fin N} (hm : columnAboveDiagonal m ∈ L)
    {x y : Matrix (Fin N) (Fin N) (MvPowerSeries σ k)} (hx : EntriesOrderAtLeast 1 x) (hy : EntriesOrderAtLeast 1 y) :
    chartProduct L (mask (columnAboveDiagonal m) x) (mask (columnAboveDiagonal m) y) = mask (columnAboveDiagonal m) (x + y) := by
  rw [chartProduct_mask_of_mem L hP hm hx hy (by rw [mask_columnAboveDiagonal_mul, mask_zero]), mask_columnAboveDiagonal_mul, add_zero, mask_add]

theorem chartProduct_diagonalPositions (L : List (Finset (Fin N × Fin N))) (hP : IsClosedDisjointFamily L) (hd : diagonalPositions N ∈ L)
    {x y : Matrix (Fin N) (Fin N) (MvPowerSeries σ k)} (hx : EntriesOrderAtLeast 1 x) (hy : EntriesOrderAtLeast 1 y) (i j : Fin N) :
    chartProduct L (mask (diagonalPositions N) x) (mask (diagonalPositions N) y) i j = if i = j then x i i + y i i + x i i * y i i else 0 := by
  rw [chartProduct_mask_of_mem L hP hd hx hy (mask_diagonalPositions_mul x y), Matrix.add_apply, Matrix.add_apply, mask_diagonalPositions_mul_apply]
  simp only [mask, diagonalPositions, Matrix.of_apply, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h
  · subst h; rfl
  · simp

end

section

variable (k : Type*) [CommRing k] {n : Type*} [Fintype n] [DecidableEq n]

abbrev Position (L : List (Finset (n × n))) : Type _ := {p : n × n // p ∈ support L}

noncomputable def genericMatrix (U : Finset (n × n)) {τ : Type*} (e : {p : n × n // p ∈ U} → τ) :
    Matrix n n (MvPowerSeries τ k) :=
  Matrix.of fun i j => if h : (i, j) ∈ U then X (e ⟨(i, j), h⟩) else 0

variable {k}

lemma entriesOrderAtLeast_one_genericMatrix (U : Finset (n × n)) {τ : Type*} (e : {p : n × n // p ∈ U} → τ) : EntriesOrderAtLeast 1 (genericMatrix k U e) :=
  fun i j => orderAtLeast_one_iff.mpr (by simp only [genericMatrix, Matrix.of_apply]; split_ifs <;> simp)

lemma supportedIn_genericMatrix (U : Finset (n × n)) {τ : Type*} (e : {p : n × n // p ∈ U} → τ) :
    SupportedIn U (genericMatrix k U e) := by
  rw [supportedIn_iff]; intro i j h; simp [genericMatrix, h]

end

section

variable {k : Type*} [CommRing k] {n : Type*} [Fintype n] [DecidableEq n]

lemma subst_zero_of_hasSubst {τ τ' : Type*} {a : τ → MvPowerSeries τ' k} (ha : HasSubst a) :
    subst a (0 : MvPowerSeries τ k) = 0 := by
  rw [← substAlgHom_apply (R := k) ha, map_zero]

lemma map_subst_chartProduct {τ τ' : Type*} [Finite τ] (L : List (Finset (n × n))) (hP : IsClosedDisjointFamily L)
    (a : τ → MvPowerSeries τ' k) (ha : ∀ s, constantCoeff (a s) = 0)
    {x y : Matrix n n (MvPowerSeries τ k)} (hx : EntriesOrderAtLeast 1 x) (hy : EntriesOrderAtLeast 1 y) :
    (chartProduct L x y).map (subst a) = chartProduct L (x.map (subst a)) (y.map (subst a)) := by
  have hs : HasSubst a := hasSubst_of_constantCoeff_zero ha
  have := map_chartProduct L hP (substAlgHom (R := k) hs).toRingHom
    (fun f hf => orderAtLeast_one_iff.mpr (by
      show constantCoeff (substAlgHom (R := k) hs f) = 0
      rw [substAlgHom_apply]; exact constantCoeff_subst_eq_zero hs ha (orderAtLeast_one_iff.mp hf))) hx hy
  have e : ⇑(substAlgHom (R := k) hs).toRingHom = subst a := by
    funext f; exact substAlgHom_apply hs f
  rwa [e] at this

lemma genericMatrix_subst {τ τ' : Type*} [Finite τ] (U : Finset (n × n)) (a : τ → MvPowerSeries τ' k)
    (ha : ∀ s, constantCoeff (a s) = 0) (e : {p : n × n // p ∈ U} → τ) :
    (genericMatrix k U e).map (subst a) = Matrix.of fun i j => if h : (i, j) ∈ U then a (e ⟨(i, j), h⟩) else 0 := by
  have hs := hasSubst_of_constantCoeff_zero ha
  ext1 i j
  simp only [genericMatrix, Matrix.map_apply, Matrix.of_apply]
  split_ifs
  · exact subst_X hs _
  · exact subst_zero_of_hasSubst hs

lemma of_dite_eq_map_of_supportedIn {R R' : Type*} [CommRing R] [CommRing R'] {U : Finset (n × n)} {M : Matrix n n R}
    (hM : SupportedIn U M) (F : R → R') (hF : F 0 = 0) :
    (Matrix.of fun i j => if _h : (i, j) ∈ U then F (M i j) else 0) = M.map F := by
  ext1 i j
  by_cases h : (i, j) ∈ U
  · simp [h]
  · rw [supportedIn_iff] at hM; simp [h, hM i j h, hF]

noncomputable def formalLaw (L : List (Finset (n × n))) : Position L → MvPowerSeries (Position L ⊕ Position L) k :=
  fun p => chartProduct L (genericMatrix k (support L) Sum.inr) (genericMatrix k (support L) Sum.inl) p.1.1 p.1.2

lemma constantCoeff_formalLaw (L : List (Finset (n × n))) (hP : IsClosedDisjointFamily L) (p : Position L) :
    constantCoeff (formalLaw (k := k) L p) = 0 :=
  orderAtLeast_one_iff.mp ((chartProduct_spec (k := k) L hP (entriesOrderAtLeast_one_genericMatrix (support L) (Sum.inr : Position L → Position L ⊕ Position L))
    (entriesOrderAtLeast_one_genericMatrix _ Sum.inl)).1.1 p.1.1 p.1.2)

lemma genericMatrix_id_apply (L : List (Finset (n × n))) (p : Position L) :
    genericMatrix k (support L) (id : Position L → Position L) p.1.1 p.1.2 = X p := by
  simp [genericMatrix, p.2]

lemma formalLaw_unit_right (L : List (Finset (n × n))) (hP : IsClosedDisjointFamily L) (p : Position L) :
    subst (Sum.elim (fun j => X j) (fun _ => 0) : Position L ⊕ Position L → MvPowerSeries (Position L) k)
      (formalLaw (k := k) L p) = X p := by
  have ha : ∀ s, constantCoeff ((Sum.elim (fun j => X j) (fun _ => 0) :
      Position L ⊕ Position L → MvPowerSeries (Position L) k) s) = 0 := by
    rintro (s | s) <;> simp
  have h := congrFun (congrFun (map_subst_chartProduct L hP _ ha (entriesOrderAtLeast_one_genericMatrix (k := k) (support L)
    (Sum.inr : Position L → Position L ⊕ Position L)) (entriesOrderAtLeast_one_genericMatrix _ Sum.inl)) p.1.1) p.1.2
  simp only [Matrix.map_apply] at h
  rw [formalLaw, h, genericMatrix_subst _ _ ha, genericMatrix_subst _ _ ha]
  have e1 : (Matrix.of fun i j => if h : (i, j) ∈ support L then (Sum.elim (fun j => X j) (fun _ => 0) :
      Position L ⊕ Position L → MvPowerSeries (Position L) k) (Sum.inr ⟨(i, j), h⟩) else 0) = 0 := by
    ext1 i j; simp
  have e2 : (Matrix.of fun i j => if h : (i, j) ∈ support L then (Sum.elim (fun j => X j) (fun _ => 0) :
      Position L ⊕ Position L → MvPowerSeries (Position L) k) (Sum.inl ⟨(i, j), h⟩) else 0) = genericMatrix k (support L) id := by
    ext1 i j; simp [genericMatrix]
  rw [e1, e2, chartProduct_zero_left L hP (entriesOrderAtLeast_one_genericMatrix _ _) (supportedIn_genericMatrix _ _), genericMatrix_id_apply]

lemma formalLaw_unit_left (L : List (Finset (n × n))) (hP : IsClosedDisjointFamily L) (p : Position L) :
    subst (Sum.elim (fun _ => 0) (fun j => X j) : Position L ⊕ Position L → MvPowerSeries (Position L) k)
      (formalLaw (k := k) L p) = X p := by
  have ha : ∀ s, constantCoeff ((Sum.elim (fun _ => 0) (fun j => X j) :
      Position L ⊕ Position L → MvPowerSeries (Position L) k) s) = 0 := by
    rintro (s | s) <;> simp
  have h := congrFun (congrFun (map_subst_chartProduct L hP _ ha (entriesOrderAtLeast_one_genericMatrix (k := k) (support L)
    (Sum.inr : Position L → Position L ⊕ Position L)) (entriesOrderAtLeast_one_genericMatrix _ Sum.inl)) p.1.1) p.1.2
  simp only [Matrix.map_apply] at h
  rw [formalLaw, h, genericMatrix_subst _ _ ha, genericMatrix_subst _ _ ha]
  have e1 : (Matrix.of fun i j => if h : (i, j) ∈ support L then (Sum.elim (fun _ => 0) (fun j => X j) :
      Position L ⊕ Position L → MvPowerSeries (Position L) k) (Sum.inl ⟨(i, j), h⟩) else 0) = 0 := by
    ext1 i j; simp
  have e2 : (Matrix.of fun i j => if h : (i, j) ∈ support L then (Sum.elim (fun _ => 0) (fun j => X j) :
      Position L ⊕ Position L → MvPowerSeries (Position L) k) (Sum.inr ⟨(i, j), h⟩) else 0) = genericMatrix k (support L) id := by
    ext1 i j; simp [genericMatrix]
  rw [e1, e2, chartProduct_zero_right L hP (entriesOrderAtLeast_one_genericMatrix _ _) (supportedIn_genericMatrix _ _), genericMatrix_id_apply]

end

section

variable {k : Type*} [CommRing k] {n : Type*} [Fintype n] [DecidableEq n]

lemma formalLaw_assoc (L : List (Finset (n × n))) (hP : IsClosedDisjointFamily L) (p : Position L) :
    subst (Sum.elim
        (fun j => subst (Sum.elim (fun l => X (Sum.inl l)) (fun l => X (Sum.inr (Sum.inl l))) :
          Position L ⊕ Position L → MvPowerSeries (Position L ⊕ (Position L ⊕ Position L)) k) (formalLaw (k := k) L j))
        (fun j => X (Sum.inr (Sum.inr j)))) (formalLaw (k := k) L p) =
    subst (Sum.elim (fun j => X (Sum.inl j))
        (fun j => subst (Sum.elim (fun l => X (Sum.inr (Sum.inl l))) (fun l => X (Sum.inr (Sum.inr l))) :
          Position L ⊕ Position L → MvPowerSeries (Position L ⊕ (Position L ⊕ Position L)) k) (formalLaw (k := k) L j)))
        (formalLaw (k := k) L p) := by
  let a1 : Position L ⊕ Position L → MvPowerSeries (Position L ⊕ (Position L ⊕ Position L)) k :=
    Sum.elim (fun l => X (Sum.inl l)) (fun l => X (Sum.inr (Sum.inl l)))
  let a2 : Position L ⊕ Position L → MvPowerSeries (Position L ⊕ (Position L ⊕ Position L)) k :=
    Sum.elim (fun l => X (Sum.inr (Sum.inl l))) (fun l => X (Sum.inr (Sum.inr l)))
  have ha1 : ∀ s, constantCoeff (a1 s) = 0 := by rintro (s | s) <;> simp [a1]
  have ha2 : ∀ s, constantCoeff (a2 s) = 0 := by rintro (s | s) <;> simp [a2]
  let b1 : Position L ⊕ Position L → MvPowerSeries (Position L ⊕ (Position L ⊕ Position L)) k :=
    Sum.elim (fun j => subst a1 (formalLaw (k := k) L j)) (fun j => X (Sum.inr (Sum.inr j)))
  let b2 : Position L ⊕ Position L → MvPowerSeries (Position L ⊕ (Position L ⊕ Position L)) k :=
    Sum.elim (fun j => X (Sum.inl j)) (fun j => subst a2 (formalLaw (k := k) L j))
  have hb1 : ∀ s, constantCoeff (b1 s) = 0 := by
    rintro (s | s)
    · exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero ha1) ha1 (constantCoeff_formalLaw L hP s)
    · simp [b1]
  have hb2 : ∀ s, constantCoeff (b2 s) = 0 := by
    rintro (s | s)
    · simp [b2]
    · exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero ha2) ha2 (constantCoeff_formalLaw L hP s)
  let M := chartProduct L (genericMatrix k (support L) (Sum.inr : Position L → Position L ⊕ Position L)) (genericMatrix k (support L) Sum.inl)
  have hX := entriesOrderAtLeast_one_genericMatrix (k := k) (support L) (Sum.inr : Position L → Position L ⊕ Position L)
  have hX' := entriesOrderAtLeast_one_genericMatrix (k := k) (support L) (Sum.inl : Position L → Position L ⊕ Position L)
  have hM := (chartProduct_spec L hP hX hX').1.2
  let A := genericMatrix k (support L) (fun q : Position L => (Sum.inl q : Position L ⊕ (Position L ⊕ Position L)))
  let B := genericMatrix k (support L) (fun q : Position L => (Sum.inr (Sum.inl q) : Position L ⊕ (Position L ⊕ Position L)))
  let C := genericMatrix k (support L) (fun q : Position L => (Sum.inr (Sum.inr q) : Position L ⊕ (Position L ⊕ Position L)))
  have e1 : M.map (subst a1) = chartProduct L B A := by
    rw [map_subst_chartProduct L hP a1 ha1 hX hX', genericMatrix_subst _ _ ha1, genericMatrix_subst _ _ ha1]
    rfl
  have e2 : M.map (subst a2) = chartProduct L C B := by
    rw [map_subst_chartProduct L hP a2 ha2 hX hX', genericMatrix_subst _ _ ha2, genericMatrix_subst _ _ ha2]
    rfl
  have f1 : M.map (subst b1) = chartProduct L C (chartProduct L B A) := by
    rw [map_subst_chartProduct L hP b1 hb1 hX hX', genericMatrix_subst _ _ hb1, genericMatrix_subst _ _ hb1, ← e1]
    congr 1
    exact of_dite_eq_map_of_supportedIn hM (subst a1) (subst_zero_of_hasSubst (hasSubst_of_constantCoeff_zero ha1))
  have f2 : M.map (subst b2) = chartProduct L (chartProduct L C B) A := by
    rw [map_subst_chartProduct L hP b2 hb2 hX hX', genericMatrix_subst _ _ hb2, genericMatrix_subst _ _ hb2, ← e2]
    congr 1
    exact of_dite_eq_map_of_supportedIn hM (subst a2) (subst_zero_of_hasSubst (hasSubst_of_constantCoeff_zero ha2))
  have key : M.map (subst b1) = M.map (subst b2) := by
    rw [f1, f2, chartProduct_assoc L hP (entriesOrderAtLeast_one_genericMatrix _ _) (entriesOrderAtLeast_one_genericMatrix _ _) (entriesOrderAtLeast_one_genericMatrix _ _)]
  exact congrFun (congrFun key p.1.1) p.1.2

end

section

variable {k σ : Type*} [CommRing k] {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def iteratedProduct (L : List (Finset (n × n))) (b : Matrix n n (MvPowerSeries σ k)) :
    List (Finset (n × n)) → Matrix n n (MvPowerSeries σ k)
  | [] => 0
  | S :: w => chartProduct L (iteratedProduct L b w) (mask S b)

lemma entriesOrderAtLeast_iteratedProduct (L : List (Finset (n × n))) (hP : IsClosedDisjointFamily L) {b : Matrix n n (MvPowerSeries σ k)}
    (hb : EntriesOrderAtLeast 1 b) : ∀ w : List (Finset (n × n)), EntriesOrderAtLeast 1 (iteratedProduct L b w)
  | [] => entriesOrderAtLeast_zero 1
  | S :: w => (chartProduct_spec L hP (entriesOrderAtLeast_iteratedProduct L hP hb w) (hb.mask S)).1.1

lemma supportedIn_iteratedProduct (L : List (Finset (n × n))) (hP : IsClosedDisjointFamily L) {b : Matrix n n (MvPowerSeries σ k)}
    (hb : EntriesOrderAtLeast 1 b) : ∀ w : List (Finset (n × n)), SupportedIn (support L) (iteratedProduct L b w)
  | [] => supportedIn_zero _
  | S :: w => (chartProduct_spec L hP (entriesOrderAtLeast_iteratedProduct L hP hb w) (hb.mask S)).1.2

lemma iteratedProduct_spec (L : List (Finset (n × n))) (hP : IsClosedDisjointFamily L) {b : Matrix n n (MvPowerSeries σ k)}
    (hb : EntriesOrderAtLeast 1 b) (w : List (Finset (n × n))) (hw : ∀ S ∈ w, S ∈ L) :
    (EntriesOrderAtLeast 1 (iteratedProduct L b w) ∧ SupportedIn (support L) (iteratedProduct L b w)) ∧
      cellChart L (iteratedProduct L b w) = (w.reverse.map fun S => 1 + mask S b).prod := by
  induction w with
  | nil => exact ⟨⟨entriesOrderAtLeast_zero 1, supportedIn_zero _⟩, by simp [iteratedProduct, cellChart_zero]⟩
  | cons S w ih =>
    obtain ⟨h1, h2⟩ := ih fun S' h => hw S' (List.mem_cons_of_mem _ h)
    have hs := chartProduct_spec L hP h1.1 (hb.mask S)
    refine ⟨hs.1, ?_⟩
    rw [iteratedProduct, hs.2, h2, cellChart_of_mask_eq L hP (hw S List.mem_cons_self) _ (mask_mask S b)]
    simp [List.reverse_cons, List.map_append, List.prod_append]

theorem iteratedProduct_eq (L : List (Finset (n × n))) (hP : IsClosedDisjointFamily L) {b : Matrix n n (MvPowerSeries σ k)}
    (hb : EntriesOrderAtLeast 1 b) (hbs : SupportedIn (support L) b) (w : List (Finset (n × n))) (hw : w.reverse = L) :
    iteratedProduct L b w = b := by
  have hmem : ∀ S ∈ w, S ∈ L := by intro S h; rw [← hw]; exact List.mem_reverse.mpr h
  obtain ⟨h1, h2⟩ := iteratedProduct_spec L hP hb w hmem
  exact cellChart_injOn L hP h1.1 hb h1.2 hbs (by rw [h2, hw]; rfl)

end

end Desingularization.FunctorialResolution.BigCellCharts

import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.TruncatedBoxRepresentation
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.WeightedBoxes
open MvPowerSeries

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {v : Valuation K ℝ≥0} {n : ℕ} {Θ : K →ₐ[k] MvPowerSeries (Fin n) P} {p : ℕ}

lemma Representation.sum {N : ℕ} {c : ℝ} {ι : Type*} (s : Finset ι) {f : ι → MvPowerSeries (Fin n) P}
    (h : ∀ i ∈ s, Representation v Θ p N c (f i)) : Representation v Θ p N c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Representation.zero (v := v) (Θ := Θ) (p := p) N c
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

def XRepresentation (v : Valuation K ℝ≥0) (Θ : K →ₐ[k] MvPowerSeries (Fin n) P) : Prop :=
  ∀ i, ∃ (g : K) (a b : P), X i = a • Θ g + b • (1 : MvPowerSeries (Fin n) P) ∧ ‖a‖ * v g ≤ 1 ∧ ‖b‖ ≤ 1

variable (hX : XRepresentation v Θ)
include hX

lemma represents_X (N : ℕ) (i : Fin n) : Representation v Θ p N 1 (X i) := by
  obtain ⟨g, a, b, he, ha, hb⟩ := hX i
  rw [he]
  have h1 := (Representation.single (v := v) (Θ := Θ) (p := p) N a g).mono ha
  have h2 := (Representation.single (v := v) (Θ := Θ) (p := p) N b 1).mono (by simpa using hb)
  rw [map_one] at h2
  exact h1.add h2

lemma represents_prod_X (N : ℕ) (I : Fin n →₀ ℕ) : Representation v Θ p N 1 (∏ i, X i ^ I i) := by
  classical
  have hone : Representation v Θ p N 1 (1 : MvPowerSeries (Fin n) P) := by
    have := Representation.single (v := v) (Θ := Θ) (p := p) N 1 1
    simpa using this
  have hpow : ∀ i (e : ℕ), Representation v Θ p N 1 ((X i : MvPowerSeries (Fin n) P) ^ e) := by
    intro i e
    induction e with
    | zero => simpa using hone
    | succ e ih => rw [pow_succ]; simpa using ih.mul zero_le_one zero_le_one (represents_X hX N i)
  have : ∀ s : Finset (Fin n), Representation v Θ p N 1 (∏ i ∈ s, X i ^ I i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hone
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]; simpa using (hpow a (I a)).mul zero_le_one zero_le_one ih
  exact this _

lemma represents_monomial (N : ℕ) (I : Fin n →₀ ℕ) (c : P) : Representation v Θ p N ‖c‖ (monomial I c) := by
  have : (monomial I c : MvPowerSeries (Fin n) P) = c • ∏ i, X i ^ I i := by
    rw [← monomial_eq_prod, ← map_smul, smul_eq_mul, mul_one]
  rw [this]; simpa using (represents_prod_X hX N I).smul c

noncomputable def bound (p N : ℕ) (f : MvPowerSeries (Fin n) P) : ℝ := ∑ I ∈ boxFamily p N n, ‖coeff I f‖

lemma represents_any (N : ℕ) (f : MvPowerSeries (Fin n) P) : Representation v Θ p N (bound p N f) f := by
  refine Representation.congr ?_ (equiv_truncate p N f).symm
  refine Representation.sum _ fun I hI => (represents_monomial hX N I _).mono ?_
  exact Finset.single_le_sum (f := fun I => ‖coeff I f‖) (fun _ _ => norm_nonneg _) hI

omit hX in
lemma bound_nonneg (N : ℕ) (f : MvPowerSeries (Fin n) P) : 0 ≤ bound p N f :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

omit hX in
lemma boxBoundOne_single (hp : 2 ≤ p) (l : Fin n) : box p 1 (Finsupp.single l 1) := by
  intro i
  by_cases h : i = l
  · subst h; simp; omega
  · simp [Finsupp.single_apply, Ne.symm h]; omega

omit hX in
lemma boxBound_zero (hp : 1 ≤ p) (N : ℕ) : box p N (0 : Fin n →₀ ℕ) := fun i => by
  simp; exact Nat.pow_pos (by omega)

variable (v Θ p) in
noncomputable def nu (N : ℕ) (f : MvPowerSeries (Fin n) P) : ℝ :=
  sInf {c | 0 ≤ c ∧ Representation v Θ p N c f}

lemma order_ne (N : ℕ) (f : MvPowerSeries (Fin n) P) : {c | 0 ≤ c ∧ Representation v Θ p N c f}.Nonempty :=
  ⟨_, bound_nonneg N f, represents_any hX N f⟩

omit hX in
lemma order_bounded (N : ℕ) (f : MvPowerSeries (Fin n) P) : BddBelow {c | 0 ≤ c ∧ Representation v Θ p N c f} :=
  ⟨0, fun _ hc => hc.1⟩

omit hX in
lemma order_le {N : ℕ} {c : ℝ} {f : MvPowerSeries (Fin n) P} (hc : 0 ≤ c) (h : Representation v Θ p N c f) :
    nu v Θ p N f ≤ c := csInf_le (order_bounded N f) ⟨hc, h⟩

lemma order_nonneg (N : ℕ) (f : MvPowerSeries (Fin n) P) : 0 ≤ nu v Θ p N f :=
  le_csInf (order_ne hX N f) fun _ hc => hc.1

lemma represents_of_order_lt {N : ℕ} {c : ℝ} {f : MvPowerSeries (Fin n) P} (h : nu v Θ p N f < c) :
    Representation v Θ p N c f := by
  obtain ⟨c', ⟨_, hc'⟩, hlt⟩ := exists_lt_of_csInf_lt (order_ne hX N f) h
  exact hc'.mono hlt.le

lemma order_le_of_forall {N : ℕ} {a : ℝ} {f : MvPowerSeries (Fin n) P} (ha : 0 ≤ a)
    (h : ∀ c, a < c → Representation v Θ p N c f) : nu v Θ p N f ≤ a :=
  le_of_forall_gt_imp_ge_of_dense fun c hc => order_le (ha.trans hc.le) (h c hc)

lemma order_congr {N : ℕ} {f g : MvPowerSeries (Fin n) P} (h : BoxEquiv p N f g) :
    nu v Θ p N f = nu v Θ p N g := by
  unfold nu; congr 1; ext c
  exact ⟨fun ⟨h0, h1⟩ => ⟨h0, h1.congr h.symm⟩, fun ⟨h0, h1⟩ => ⟨h0, h1.congr h⟩⟩

lemma order_smul_le (N : ℕ) (b : P) (f : MvPowerSeries (Fin n) P) :
    nu v Θ p N (b • f) ≤ ‖b‖ * nu v Θ p N f := by
  refine order_le_of_forall hX (by have := order_nonneg (p := p) hX N f; positivity) fun c hc => ?_
  rcases eq_or_ne b 0 with rfl | hb
  · simpa using Representation.zero (v := v) (Θ := Θ) (p := p) N c
  have hb' : 0 < ‖b‖ := norm_pos_iff.2 hb
  have := (represents_of_order_lt hX (c := c / ‖b‖) (f := f) (by rwa [lt_div_iff₀ hb', mul_comm])).smul b
  rwa [mul_div_cancel₀ _ hb'.ne'] at this

lemma order_of_isUnit (N : ℕ) : UltrametricNorm (P := P) (nu v Θ p N) where
  add f g := order_le_of_forall hX (le_max_of_le_left (order_nonneg hX N f)) fun c hc =>
    (represents_of_order_lt hX (lt_of_le_of_lt (le_max_left _ _) hc)).add
      (represents_of_order_lt hX (lt_of_le_of_lt (le_max_right _ _) hc))
  smul b f := by
    refine le_antisymm (order_smul_le hX N b f) ?_
    rcases eq_or_ne b 0 with rfl | hb
    · simp only [norm_zero, zero_mul]; exact order_nonneg hX N _
    have := order_smul_le (p := p) hX N b⁻¹ (b • f)
    rw [smul_smul, inv_mul_cancel₀ hb, one_smul, norm_inv] at this
    rwa [le_inv_mul_iff₀ (norm_pos_iff.2 hb)] at this

lemma order_mono {N N' : ℕ} (hp : 1 ≤ p) (hN : N ≤ N') (f : MvPowerSeries (Fin n) P) :
    nu v Θ p N f ≤ nu v Θ p N' f :=
  csInf_le_csInf (order_bounded N f) (order_ne hX N' f) fun _ ⟨h0, h1⟩ => ⟨h0, h1.lower_level hp hN⟩

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.WeightedBoxes

import Desingularization.LogResolution.FFiniteResolution.GroundChange.RelationIdeal
open MvPowerSeries Filter

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

namespace WeightedNullSubring.CoeffNormBounded

universe u

section
variable {σ τ : Type} [DecidableEq σ] [DecidableEq τ] {H : Type u} [NormedField H] [IsUltrametricDist H]

noncomputable def monomialWeight (w : σ → ℝ) (I : σ →₀ ℕ) : ℝ := I.prod fun i n => w i ^ n

noncomputable def monomialPow (z : σ → MvPowerSeries τ H) (I : σ →₀ ℕ) : MvPowerSeries τ H := I.prod fun i n => z i ^ n

def CoeffNormBounded (f : MvPowerSeries τ H) (a : ℝ) : Prop := ∀ J, ‖coeff J f‖ ≤ a

def WeightedCoeffTendstoZero (w : σ → ℝ) (A : MvPowerSeries σ H) : Prop :=
  ∀ δ : ℝ, 0 < δ → {I | δ ≤ ‖coeff I A‖ * monomialWeight w I}.Finite

def TotalDegreeLE (f : MvPowerSeries τ H) (n : ℕ) : Prop := ∀ J, coeff J f ≠ 0 → J.degree ≤ n

lemma monomialWeight_add (w : σ → ℝ) (x y : σ →₀ ℕ) : monomialWeight w (x + y) = monomialWeight w x * monomialWeight w y := by
  unfold monomialWeight; exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

lemma monomialWeight_nonneg {w : σ → ℝ} (hw : ∀ i, 0 ≤ w i) (I : σ →₀ ℕ) : 0 ≤ monomialWeight w I :=
  Finset.prod_nonneg fun i _ => pow_nonneg (hw i) _

lemma monomialPow_add (z : σ → MvPowerSeries τ H) (x y : σ →₀ ℕ) : monomialPow z (x + y) = monomialPow z x * monomialPow z y := by
  unfold monomialPow; exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

lemma monomialPow_zero (z : σ → MvPowerSeries τ H) : monomialPow z 0 = 1 := by simp [monomialPow]

lemma monomialPow_single (z : σ → MvPowerSeries τ H) (i : σ) : monomialPow z (Finsupp.single i 1) = z i := by
  simp [monomialPow]

lemma CoeffNormBounded.nonneg {f : MvPowerSeries τ H} {a : ℝ} (h : CoeffNormBounded f a) : 0 ≤ a := (norm_nonneg _).trans (h 0)

lemma CoeffNormBounded.mono {f : MvPowerSeries τ H} {a b : ℝ} (h : CoeffNormBounded f a) (hab : a ≤ b) : CoeffNormBounded f b := fun J => (h J).trans hab

lemma coeffNormBounded_mul {f g : MvPowerSeries τ H} {a b : ℝ} (hf : CoeffNormBounded f a) (hg : CoeffNormBounded g b) : CoeffNormBounded (f * g) (a * b) := by
  intro J
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hf.nonneg hg.nonneg) ?_
  intro q _
  rw [norm_mul]
  exact mul_le_mul (hf _) (hg _) (norm_nonneg _) hf.nonneg

lemma coeffNormBounded_one : CoeffNormBounded (1 : MvPowerSeries τ H) 1 := by
  intro J; rw [coeff_one]; split_ifs <;> simp

lemma coeffNormBounded_pow {f : MvPowerSeries τ H} {a : ℝ} (hf : CoeffNormBounded f a) (n : ℕ) : CoeffNormBounded (f ^ n) (a ^ n) := by
  induction n with
  | zero => simpa using coeffNormBounded_one
  | succ n ih => rw [pow_succ, pow_succ]; exact coeffNormBounded_mul ih hf

lemma coeffNormBounded_prod {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries τ H) (a : ι → ℝ)
    (h : ∀ i ∈ s, CoeffNormBounded (f i) (a i)) : CoeffNormBounded (∏ i ∈ s, f i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffNormBounded_one
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    exact coeffNormBounded_mul (h j (by simp)) (ih fun i hi => h i (by simp [hi]))

lemma coeffNormBounded_monomialPow {z : σ → MvPowerSeries τ H} {w : σ → ℝ} (hz : ∀ i, CoeffNormBounded (z i) (w i)) (I : σ →₀ ℕ) :
    CoeffNormBounded (monomialPow z I) (monomialWeight w I) :=
  coeffNormBounded_prod _ _ _ fun i _ => coeffNormBounded_pow (hz i) _

lemma coeffNormBounded_add {f g : MvPowerSeries τ H} {a : ℝ} (hf : CoeffNormBounded f a) (hg : CoeffNormBounded g a) : CoeffNormBounded (f + g) a := fun J => by
  rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf J) (hg J))

lemma coeffNormBounded_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries τ H) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i ∈ s, CoeffNormBounded (f i) a) : CoeffNormBounded (∑ i ∈ s, f i) a := fun J => by
  rw [map_sum]; exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ha fun i hi => h i hi J

lemma coeffNormBounded_C (c : H) : CoeffNormBounded (C c : MvPowerSeries τ H) ‖c‖ := fun J => by
  rw [coeff_C]; split_ifs <;> simp

lemma totalDegreeLE_add {f g : MvPowerSeries τ H} {a : ℕ} (hf : TotalDegreeLE f a) (hg : TotalDegreeLE g a) : TotalDegreeLE (f + g) a := by
  intro J hJ
  rw [map_add] at hJ
  by_cases h1 : coeff J f = 0
  · rw [h1, zero_add] at hJ; exact hg J hJ
  · exact hf J h1

lemma totalDegreeLE_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries τ H) {a : ℕ}
    (h : ∀ i ∈ s, TotalDegreeLE (f i) a) : TotalDegreeLE (∑ i ∈ s, f i) a := by
  intro J hJ
  rw [map_sum] at hJ
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hJ
  exact h i hi J hne

lemma totalDegreeLE_mul {f g : MvPowerSeries τ H} {a b : ℕ} (hf : TotalDegreeLE f a) (hg : TotalDegreeLE g b) : TotalDegreeLE (f * g) (a + b) := by
  intro J hJ
  rw [coeff_mul] at hJ
  obtain ⟨q, hq, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hJ
  have h1 : coeff q.1 f ≠ 0 := left_ne_zero_of_mul hne
  have h2 : coeff q.2 g ≠ 0 := right_ne_zero_of_mul hne
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hq, map_add]
  exact Nat.add_le_add (hf _ h1) (hg _ h2)

lemma totalDegreeLE_C (c : H) (n : ℕ) : TotalDegreeLE (C c : MvPowerSeries τ H) n := by
  intro J hJ
  rw [coeff_C] at hJ
  split_ifs at hJ with h
  · subst h; simp
  · exact absurd rfl hJ

lemma totalDegreeLE_one (n : ℕ) : TotalDegreeLE (1 : MvPowerSeries τ H) n := by
  simpa using totalDegreeLE_C (τ := τ) (1 : H) n

lemma totalDegreeLE_X (l : τ) : TotalDegreeLE (X l : MvPowerSeries τ H) 1 := by
  intro J hJ
  rw [coeff_X] at hJ
  split_ifs at hJ with h
  · subst h; simp
  · exact absurd rfl hJ

lemma totalDegreeLE_pow {f : MvPowerSeries τ H} {a : ℕ} (hf : TotalDegreeLE f a) (n : ℕ) : TotalDegreeLE (f ^ n) (n * a) := by
  induction n with
  | zero => simpa using totalDegreeLE_one 0
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact totalDegreeLE_mul ih hf

lemma totalDegreeLE_prod {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries τ H) (a : ι → ℕ)
    (h : ∀ i ∈ s, TotalDegreeLE (f i) (a i)) : TotalDegreeLE (∏ i ∈ s, f i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using totalDegreeLE_one 0
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact totalDegreeLE_mul (h j (by simp)) (ih fun i hi => h i (by simp [hi]))

lemma totalDegreeLE_monomialPow {z : σ → MvPowerSeries τ H} (hz : ∀ i, TotalDegreeLE (z i) 1) (I : σ →₀ ℕ) : TotalDegreeLE (monomialPow z I) I.degree := by
  have := totalDegreeLE_prod I.support (fun i => z i ^ I i) (fun i => I i * 1) fun i _ => totalDegreeLE_pow (hz i) _
  rw [Finsupp.degree_apply]; simp only [mul_one] at this; exact this

lemma exists_bound_of_weightedCoeffTendstoZero {w : σ → ℝ} (hw : ∀ i, 0 ≤ w i) {A : MvPowerSeries σ H} (hA : WeightedCoeffTendstoZero w A) :
    ∃ B : ℝ, 0 < B ∧ ∀ I, ‖coeff I A‖ * monomialWeight w I ≤ B := by
  classical
  have hfin := hA 1 one_pos
  have hnn : ∀ I, 0 ≤ ‖coeff I A‖ * monomialWeight w I := fun I => mul_nonneg (norm_nonneg _) (monomialWeight_nonneg hw I)
  have hs : 0 ≤ ∑ I ∈ hfin.toFinset, ‖coeff I A‖ * monomialWeight w I := Finset.sum_nonneg fun I _ => hnn I
  refine ⟨1 + ∑ I ∈ hfin.toFinset, ‖coeff I A‖ * monomialWeight w I, by linarith, fun I => ?_⟩
  by_cases hI : I ∈ hfin.toFinset
  · have := Finset.single_le_sum (fun J _ => hnn J) hI
    linarith
  · rw [Set.Finite.mem_toFinset] at hI
    simp only [Set.mem_setOf_eq, not_le] at hI
    linarith

lemma finite_setOf_le_mul_weighted_norm_coeff {w : σ → ℝ} (hw : ∀ i, 0 ≤ w i) {A B : MvPowerSeries σ H} (hA : WeightedCoeffTendstoZero w A) (hB : WeightedCoeffTendstoZero w B)
    (δ : ℝ) (hδ : 0 < δ) :
    {xy : (σ →₀ ℕ) × (σ →₀ ℕ) | δ ≤ (‖coeff xy.1 A‖ * monomialWeight w xy.1) * (‖coeff xy.2 B‖ * monomialWeight w xy.2)}.Finite := by
  obtain ⟨MA, hMA, hMA'⟩ := exists_bound_of_weightedCoeffTendstoZero hw hA
  obtain ⟨MB, hMB, hMB'⟩ := exists_bound_of_weightedCoeffTendstoZero hw hB
  refine ((hA (δ / MB) (div_pos hδ hMB)).prod (hB (δ / MA) (div_pos hδ hMA))).subset ?_
  rintro ⟨x, y⟩ h
  simp only [Set.mem_setOf_eq, Set.mem_prod] at h ⊢
  have ha := mul_nonneg (norm_nonneg (coeff x A)) (monomialWeight_nonneg hw x)
  have hb := mul_nonneg (norm_nonneg (coeff y B)) (monomialWeight_nonneg hw y)
  constructor
  · rw [div_le_iff₀ hMB]; exact h.trans (mul_le_mul_of_nonneg_left (hMB' y) ha)
  · rw [div_le_iff₀ hMA]; exact h.trans ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left (hMA' x) hb))

lemma weightedCoeffTendstoZero_mul {w : σ → ℝ} (hw : ∀ i, 0 ≤ w i) {A B : MvPowerSeries σ H} (hA : WeightedCoeffTendstoZero w A) (hB : WeightedCoeffTendstoZero w B) :
    WeightedCoeffTendstoZero w (A * B) := by
  classical
  intro δ hδ
  refine ((finite_setOf_le_mul_weighted_norm_coeff hw hA hB δ hδ).image (fun q => q.1 + q.2)).subset ?_
  intro I hI
  simp only [Set.mem_setOf_eq] at hI
  rw [coeff_mul] at hI
  obtain ⟨q, hq, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le (Finset.HasAntidiagonal.antidiagonal I)
    (fun q => coeff q.1 A * coeff q.2 B)
  have hq' : q ∈ Finset.HasAntidiagonal.antidiagonal I := hq ⟨(0, I), by simp⟩
  have hqI : q.1 + q.2 = I := Finset.HasAntidiagonal.mem_antidiagonal.mp hq'
  refine ⟨q, ?_, hqI⟩
  simp only [Set.mem_setOf_eq]
  calc δ ≤ _ := hI
    _ ≤ ‖coeff q.1 A * coeff q.2 B‖ * monomialWeight w I := mul_le_mul_of_nonneg_right hle (monomialWeight_nonneg hw I)
    _ = _ := by rw [← hqI, monomialWeight_add, norm_mul]; ring

lemma weightedCoeffTendstoZero_add {w : σ → ℝ} (hw : ∀ i, 0 ≤ w i) {A B : MvPowerSeries σ H} (hA : WeightedCoeffTendstoZero w A) (hB : WeightedCoeffTendstoZero w B) :
    WeightedCoeffTendstoZero w (A + B) := by
  intro δ hδ
  refine ((hA δ hδ).union (hB δ hδ)).subset ?_
  intro I hI
  simp only [Set.mem_setOf_eq, Set.mem_union] at hI ⊢
  rw [map_add] at hI
  have h1 := mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max (coeff I A) (coeff I B))
    (monomialWeight_nonneg hw I)
  rw [max_mul_of_nonneg _ _ (monomialWeight_nonneg hw I)] at h1
  rcases le_max_iff.mp (hI.trans h1) with h | h
  · exact Or.inl h
  · exact Or.inr h

lemma weightedCoeffTendstoZero_neg {w : σ → ℝ} {A : MvPowerSeries σ H} (hA : WeightedCoeffTendstoZero w A) : WeightedCoeffTendstoZero w (-A) := by
  intro δ hδ
  refine (hA δ hδ).subset ?_
  intro I hI
  simpa [map_neg, norm_neg] using hI

lemma weightedCoeffTendstoZero_C {w : σ → ℝ} (c : H) : WeightedCoeffTendstoZero w (C c : MvPowerSeries σ H) := by
  intro δ hδ
  refine (Set.finite_singleton (0 : σ →₀ ℕ)).subset ?_
  intro I hI
  by_contra h
  rw [Set.mem_singleton_iff] at h
  rw [Set.mem_setOf_eq, coeff_C, if_neg h, norm_zero, zero_mul] at hI
  linarith

lemma weightedCoeffTendstoZero_X {w : σ → ℝ} (i : σ) : WeightedCoeffTendstoZero w (X i : MvPowerSeries σ H) := by
  intro δ hδ
  refine (Set.finite_singleton (Finsupp.single i 1)).subset ?_
  intro I hI
  by_contra h
  rw [Set.mem_singleton_iff] at h
  rw [Set.mem_setOf_eq, coeff_X, if_neg h, norm_zero, zero_mul] at hI
  linarith

def weightedNullSubring {w : σ → ℝ} (hw : ∀ i, 0 ≤ w i) : Subring (MvPowerSeries σ H) where
  carrier := {A | WeightedCoeffTendstoZero w A}
  mul_mem' := weightedCoeffTendstoZero_mul hw
  one_mem' := by simpa using weightedCoeffTendstoZero_C (w := w) (σ := σ) (1 : H)
  add_mem' := weightedCoeffTendstoZero_add hw
  zero_mem' := by simpa using weightedCoeffTendstoZero_C (w := w) (σ := σ) (0 : H)
  neg_mem' := weightedCoeffTendstoZero_neg

end


section
variable {σ τ : Type} [DecidableEq σ] [DecidableEq τ] {H : Type u} [NormedField H] [IsUltrametricDist H]
  [CompleteSpace H]

lemma summable_of_finite_setOf_le_norm {ι : Type*} {f : ι → H} (h : ∀ δ : ℝ, 0 < δ → {i | δ ≤ ‖f i‖}.Finite) :
    Summable f := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Metric.tendsto_nhds]
  intro δ hδ
  rw [Filter.eventually_cofinite]
  refine (h δ hδ).subset ?_
  intro i hi
  simp only [Set.mem_setOf_eq, dist_zero_right, not_lt] at hi ⊢
  exact hi

lemma coeff_evalSubst (G : MvPowerSeries σ H) (z : σ → MvPowerSeries τ H) (J : τ →₀ ℕ) :
    coeff J (evalSubst G z) = ∑' I, coeff I G * coeff J (monomialPow z I) := rfl

variable {w : σ → ℝ} {z : σ → MvPowerSeries τ H}

lemma norm_coeff_mul_coeff_monomialPow_le (hz : ∀ i, CoeffNormBounded (z i) (w i)) (A : MvPowerSeries σ H) (J : τ →₀ ℕ) (I : σ →₀ ℕ) :
    ‖coeff I A * coeff J (monomialPow z I)‖ ≤ ‖coeff I A‖ * monomialWeight w I := by
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (coeffNormBounded_monomialPow hz I J) (norm_nonneg _)

lemma summable_coeff_mul_coeff_monomialPow (hz : ∀ i, CoeffNormBounded (z i) (w i)) {A : MvPowerSeries σ H} (hA : WeightedCoeffTendstoZero w A) (J : τ →₀ ℕ) :
    Summable (fun I => coeff I A * coeff J (monomialPow z I)) :=
  summable_of_finite_setOf_le_norm fun δ hδ => (hA δ hδ).subset fun I hI => le_trans hI (norm_coeff_mul_coeff_monomialPow_le hz A J I)

lemma summable_of_norm_le_weighted_coeff_mul (hw : ∀ i, 0 ≤ w i) {A B : MvPowerSeries σ H} (hA : WeightedCoeffTendstoZero w A) (hB : WeightedCoeffTendstoZero w B)
    {P : (σ →₀ ℕ) × (σ →₀ ℕ) → H}
    (hP : ∀ xy, ‖P xy‖ ≤ (‖coeff xy.1 A‖ * monomialWeight w xy.1) * (‖coeff xy.2 B‖ * monomialWeight w xy.2)) : Summable P :=
  summable_of_finite_setOf_le_norm fun δ hδ => (finite_setOf_le_mul_weighted_norm_coeff hw hA hB δ hδ).subset fun xy h => le_trans h (hP xy)

lemma coeffNormBounded_evalSubst (hz : ∀ i, CoeffNormBounded (z i) (w i)) {A : MvPowerSeries σ H} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ I, ‖coeff I A‖ * monomialWeight w I ≤ r) : CoeffNormBounded (evalSubst A z) r := fun J => by
  rw [coeff_evalSubst]
  exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hr fun I => (norm_coeff_mul_coeff_monomialPow_le hz A J I).trans (h I)

lemma tsum_sum_antidiagonal_eq_tsum {g : (σ →₀ ℕ) × (σ →₀ ℕ) → H} (hg : Summable g) :
    ∑' n, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, g kl = ∑' xy, g xy := by
  conv_lhs => congr; ext; rw [← Finset.sum_finset_coe, ← tsum_fintype (L := .unconditional _)]
  rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq g]
  exact ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mpr hg).tsum_sigma'
    (fun n => (hasSum_fintype _).summable)).symm

lemma evalSubst_add (hz : ∀ i, CoeffNormBounded (z i) (w i)) {A B : MvPowerSeries σ H} (hA : WeightedCoeffTendstoZero w A) (hB : WeightedCoeffTendstoZero w B) :
    evalSubst (A + B) z = evalSubst A z + evalSubst B z := by
  ext J
  rw [map_add, coeff_evalSubst, coeff_evalSubst, coeff_evalSubst, ← (summable_coeff_mul_coeff_monomialPow hz hA J).tsum_add (summable_coeff_mul_coeff_monomialPow hz hB J)]
  congr 1; funext I; rw [map_add, add_mul]

lemma evalSubst_C (c : H) : evalSubst (C c : MvPowerSeries σ H) z = C c := by
  ext J
  rw [coeff_evalSubst, tsum_eq_single 0]
  · rw [monomialPow_zero, coeff_C, if_pos rfl, coeff_C, coeff_one]; split_ifs <;> simp
  · intro I hI; rw [coeff_C, if_neg hI, zero_mul]

lemma evalSubst_X (i : σ) : evalSubst (X i : MvPowerSeries σ H) z = z i := by
  ext J
  rw [coeff_evalSubst, tsum_eq_single (Finsupp.single i 1)]
  · rw [coeff_X, if_pos rfl, one_mul, monomialPow_single]
  · intro I hI; rw [coeff_X, if_neg hI, zero_mul]

lemma evalSubst_mul (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, CoeffNormBounded (z i) (w i)) {A B : MvPowerSeries σ H}
    (hA : WeightedCoeffTendstoZero w A) (hB : WeightedCoeffTendstoZero w B) : evalSubst (A * B) z = evalSubst A z * evalSubst B z := by
  ext J
  have hbd : ∀ (x y : σ →₀ ℕ) (J1 J2 : τ →₀ ℕ),
      ‖(coeff x A * coeff J1 (monomialPow z x)) * (coeff y B * coeff J2 (monomialPow z y))‖ ≤
        (‖coeff x A‖ * monomialWeight w x) * (‖coeff y B‖ * monomialWeight w y) := fun x y J1 J2 => by
    rw [norm_mul]
    exact mul_le_mul (norm_coeff_mul_coeff_monomialPow_le hz A J1 x) (norm_coeff_mul_coeff_monomialPow_le hz B J2 y) (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (monomialWeight_nonneg hw x))
  have hg : Summable (fun xy : (σ →₀ ℕ) × (σ →₀ ℕ) =>
      coeff xy.1 A * coeff xy.2 B * coeff J (monomialPow z (xy.1 + xy.2))) := by
    refine summable_of_norm_le_weighted_coeff_mul hw hA hB fun xy => ?_
    rw [norm_mul, norm_mul, monomialPow_add]
    calc ‖coeff xy.1 A‖ * ‖coeff xy.2 B‖ * ‖coeff J (monomialPow z xy.1 * monomialPow z xy.2)‖
        ≤ ‖coeff xy.1 A‖ * ‖coeff xy.2 B‖ * (monomialWeight w xy.1 * monomialWeight w xy.2) :=
          mul_le_mul_of_nonneg_left (coeffNormBounded_mul (coeffNormBounded_monomialPow hz _) (coeffNormBounded_monomialPow hz _) J) (by positivity)
      _ = _ := by ring
  have eL : coeff J (evalSubst (A * B) z) =
      ∑' xy : (σ →₀ ℕ) × (σ →₀ ℕ), coeff xy.1 A * coeff xy.2 B * coeff J (monomialPow z (xy.1 + xy.2)) := by
    rw [coeff_evalSubst, ← tsum_sum_antidiagonal_eq_tsum hg]
    congr 1; funext I
    rw [coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal.mp hq]
  have eR : coeff J (evalSubst A z * evalSubst B z) =
      ∑' xy : (σ →₀ ℕ) × (σ →₀ ℕ), coeff xy.1 A * coeff xy.2 B * coeff J (monomialPow z (xy.1 + xy.2)) := by
    rw [coeff_mul]
    have e1 : ∀ q ∈ Finset.HasAntidiagonal.antidiagonal J,
        coeff q.1 (evalSubst A z) * coeff q.2 (evalSubst B z) =
          ∑' xy : (σ →₀ ℕ) × (σ →₀ ℕ),
            (coeff xy.1 A * coeff q.1 (monomialPow z xy.1)) * (coeff xy.2 B * coeff q.2 (monomialPow z xy.2)) := by
      intro q _
      rw [coeff_evalSubst, coeff_evalSubst]
      exact (summable_coeff_mul_coeff_monomialPow hz hA q.1).tsum_mul_tsum (summable_coeff_mul_coeff_monomialPow hz hB q.2)
        (summable_of_norm_le_weighted_coeff_mul hw hA hB fun xy => hbd _ _ _ _)
    rw [Finset.sum_congr rfl e1,
      ← Summable.tsum_finsetSum (fun q _ => summable_of_norm_le_weighted_coeff_mul hw hA hB fun xy => hbd _ _ _ _)]
    congr 1; funext xy
    rw [monomialPow_add, coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by ring
  exact eL.trans eR.symm

noncomputable def evalRingHom (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, CoeffNormBounded (z i) (w i)) :
    weightedNullSubring (H := H) hw →+* MvPowerSeries τ H where
  toFun A := evalSubst A.1 z
  map_one' := by simpa using evalSubst_C (σ := σ) (z := z) (1 : H)
  map_mul' A B := evalSubst_mul hw hz A.2 B.2
  map_zero' := by simpa using evalSubst_C (σ := σ) (z := z) (0 : H)
  map_add' A B := evalSubst_add hz A.2 B.2

lemma evalRingHom_apply (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, CoeffNormBounded (z i) (w i)) (A : weightedNullSubring (H := H) hw) :
    evalRingHom hw hz A = evalSubst A.1 z := rfl

lemma isRestricted_evalSubst [Finite τ] (hz : ∀ i, CoeffNormBounded (z i) (w i)) (hzd : ∀ i, TotalDegreeLE (z i) 1)
    {A : MvPowerSeries σ H} (hA : WeightedCoeffTendstoZero w A) : Desingularization.NonarchimedeanAnalysis.IsRestricted (evalSubst A z) := by
  intro δ hδ
  have hfin := hA (δ / 2) (half_pos hδ)
  obtain ⟨D, hD⟩ := (hfin.image Finsupp.degree).bddAbove
  refine (Finsupp.finite_of_degree_le D).subset ?_
  intro J hJ
  simp only [Set.mem_setOf_eq] at hJ ⊢
  by_contra hlt
  rw [not_le] at hlt
  have hle : ‖coeff J (evalSubst A z)‖ ≤ δ / 2 := by
    rw [coeff_evalSubst]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun I => ?_
    by_cases hI : δ / 2 ≤ ‖coeff I A‖ * monomialWeight w I
    · have hID : I.degree ≤ D := hD ⟨I, hI, rfl⟩
      have h0 : coeff J (monomialPow z I) = 0 := by
        by_contra hne
        have := totalDegreeLE_monomialPow hzd I J hne
        omega
      rw [h0, mul_zero, norm_zero]; positivity
    · exact (norm_coeff_mul_coeff_monomialPow_le hz A J I).trans (le_of_lt (not_le.mp hI))
  linarith

end

section
variable {τ : Type} [DecidableEq τ] {H : Type u} [NormedField H] [IsUltrametricDist H]

lemma ringHom_eq_of_isPBasis_of_coeffNormBounded_sub {κ : Type u} [Field κ] {p : ℕ} (hp : p.Prime) [CharP H p] {ι : Type} [Fintype ι]
    [DecidableEq ι] {t : ι → κ} (ht : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) (Φ Ψ : κ →+* MvPowerSeries τ H)
    (hag : ∀ i, Φ (t i) = Ψ (t i)) (hΨ : ∀ c, CoeffNormBounded (Ψ c) 1) {r0 : ℝ} (hr0 : r0 < 1)
    (hcl : ∀ c, CoeffNormBounded (Φ c - Ψ c) r0) : Φ = Ψ := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (MvPowerSeries τ H) p :=
    charP_of_injective_ringHom (f := (C : H →+* MvPowerSeries τ H)) C_injective p
  have hr0' : 0 ≤ r0 := (hcl 0).nonneg
  have key : ∀ n : ℕ, ∀ c, CoeffNormBounded (Φ c - Ψ c) (r0 ^ (p ^ n)) := by
    intro n
    induction n with
    | zero => intro c; simpa using hcl c
    | succ n ih =>
      intro c
      obtain ⟨a, ha, -⟩ := ht c
      rw [ha, map_sum, map_sum, ← Finset.sum_sub_distrib]
      refine coeffNormBounded_sum _ _ (by positivity) fun I _ => ?_
      have hm : Φ (∏ i, t i ^ (I i : ℕ)) = Ψ (∏ i, t i ^ (I i : ℕ)) := by
        simp only [map_prod, map_pow, hag]
      rw [map_mul, map_mul, hm, map_pow, map_pow, ← mul_sub, ← sub_pow_char]
      have := coeffNormBounded_mul (hΨ (∏ i, t i ^ (I i : ℕ))) (coeffNormBounded_pow (ih (a I)) p)
      refine this.mono (le_of_eq ?_)
      rw [one_mul, ← pow_mul, ← pow_succ]
  ext c J
  have hlim : Tendsto (fun n : ℕ => r0 ^ (p ^ n)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0' hr0).comp
      (tendsto_pow_atTop_atTop_of_one_lt hp.one_lt)
  have h0 : ‖coeff J (Φ c - Ψ c)‖ ≤ 0 := ge_of_tendsto' hlim fun n => key n c J
  rw [map_sub] at h0
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

end

section
variable {p : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E] {κ : Type u} [Field κ] (F : FrobeniusFiniteFrame p E κ)

def zeroIndex : Fin F.m := ⟨0, F.m_pos⟩

lemma val_ne_zero_of_ne_zeroIndex {l : Fin F.m} (h : l ≠ zeroIndex F) : (l : ℕ) ≠ 0 := fun h' => h (Fin.ext h')

lemma matrix_zeroIndex_apply (k : Fin F.m) : F.M (zeroIndex F) k = if k = zeroIndex F then 1 else 0 := by
  split_ifs with h
  · subst h; exact F.M00
  · exact F.tri _ _ (by rw [Fin.lt_def]; exact Nat.pos_of_ne_zero (val_ne_zero_of_ne_zeroIndex F h))

lemma det_matrix_ne_zero : F.M.det ≠ 0 := by
  rw [Matrix.det_of_isLowerTriangular F.M (fun i j h => F.tri i j (OrderDual.toDual_lt_toDual.mp h))]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => (F.diag i).2

lemma isUnit_det_matrix : IsUnit F.M.det := isUnit_iff_ne_zero.mpr (det_matrix_ne_zero F)

lemma matrix_map_inv {H : Type u} [NormedField H] (T : E →+* H) : (F.M.map T)⁻¹ = F.M⁻¹.map T := by
  apply Matrix.inv_eq_left_inv
  rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ (isUnit_det_matrix F), Matrix.map_one _ (map_zero T) (map_one T)]

lemma inv_matrix_zeroIndex_apply (l : Fin F.m) : F.M⁻¹ (zeroIndex F) l = if l = zeroIndex F then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mul_nonsing_inv F.M (isUnit_det_matrix F)) (zeroIndex F)) l
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simp only [matrix_zeroIndex_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  rw [h]; simp only [eq_comm]

variable {H : Type u} [NormedField H] [IsUltrametricDist H]

lemma mul_inv_map_matrix_zeroIndex_apply (T₁ T₂ : E →+* H) (l : Fin F.m) :
    ((F.M.map T₁) * (F.M.map T₂)⁻¹) (zeroIndex F) l = if l = zeroIndex F then 1 else 0 := by
  rw [matrix_map_inv, Matrix.mul_apply]
  simp only [Matrix.map_apply, matrix_zeroIndex_apply, inv_matrix_zeroIndex_apply, apply_ite T₁, apply_ite T₂, map_one, map_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma frameCoord_zeroIndex : (frameCoord (zeroIndex F) : MvPowerSeries (Fin F.m) H) = 1 := by simp [frameCoord, zeroIndex]

lemma frameCoordInl_zeroIndex : (frameCoordInl (zeroIndex F) : MvPowerSeries (Fin F.m ⊕ Fin F.M1) H) = 1 := by simp [frameCoordInl, zeroIndex]

lemma frameCoordInl_of_ne {l : Fin F.m} (h : l ≠ zeroIndex F) : (frameCoordInl l : MvPowerSeries (Fin F.m ⊕ Fin F.M1) H) = X (Sum.inl l) := by
  simp [frameCoordInl, val_ne_zero_of_ne_zeroIndex F h]

lemma map_frameCoord (T : E →+* H) (l : Fin F.m) : MvPowerSeries.map T (frameCoord l) = frameCoord l := by
  unfold frameCoord; split_ifs <;> simp

lemma map_frameCoordInl (T : E →+* H) (l : Fin F.m) :
    MvPowerSeries.map T (frameCoordInl l : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E) = frameCoordInl l := by
  unfold frameCoordInl; split_ifs <;> simp

lemma coeffNormBounded_X (l : Fin F.m) : CoeffNormBounded (X l : MvPowerSeries (Fin F.m) H) 1 := fun J => by
  rw [coeff_X]; split_ifs <;> simp

lemma coeffNormBounded_frameCoord (l : Fin F.m) : CoeffNormBounded (frameCoord l : MvPowerSeries (Fin F.m) H) 1 := by
  unfold frameCoord; split_ifs
  · exact coeffNormBounded_one
  · exact coeffNormBounded_X F l

lemma totalDegreeLE_frameCoord (l : Fin F.m) : TotalDegreeLE (frameCoord l : MvPowerSeries (Fin F.m) H) 1 := by
  unfold frameCoord; split_ifs
  · exact totalDegreeLE_one 1
  · exact totalDegreeLE_X l

noncomputable def frameChangeX (T₁ T₂ : E →+* H) : Fin F.m → MvPowerSeries (Fin F.m) H :=
  fun l => ∑ l', C (((F.M.map T₁) * (F.M.map T₂)⁻¹) l l') * frameCoord l'

noncomputable def inverseFrameLinearForms (T₂ : E →+* H) : Fin F.m → MvPowerSeries (Fin F.m) H :=
  fun l => ∑ l', C ((F.M.map T₂)⁻¹ l l') * frameCoord l'

noncomputable def frameChangeY (T₁ T₂ : E →+* H) : Fin F.M1 → MvPowerSeries (Fin F.m) H :=
  fun r => ∑ l, C (T₂ (F.a r l) - T₁ (F.a r l)) * inverseFrameLinearForms F T₂ l

lemma frameChangeX_zeroIndex (T₁ T₂ : E →+* H) : frameChangeX F T₁ T₂ (zeroIndex F) = 1 := by
  unfold frameChangeX
  rw [Finset.sum_eq_single (zeroIndex F)]
  · rw [mul_inv_map_matrix_zeroIndex_apply, if_pos rfl, map_one, one_mul, frameCoord_zeroIndex]
  · intro l _ hl; rw [mul_inv_map_matrix_zeroIndex_apply, if_neg hl, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma frameChangeY_eq (T₁ T₂ : E →+* H) (r : Fin F.M1) : frameChangeY F T₁ T₂ r =
    ∑ l', C (∑ l, (T₂ (F.a r l) - T₁ (F.a r l)) * (F.M.map T₂)⁻¹ l l') * frameCoord l' := by
  simp only [frameChangeY, inverseFrameLinearForms, Finset.mul_sum, map_sum, Finset.sum_mul, ← mul_assoc, ← map_mul]
  exact Finset.sum_comm

lemma coeffNormBounded_sum_C_mul_frameCoord {c : Fin F.m → H} {a : ℝ} (ha : 0 ≤ a) (hc : ∀ l, ‖c l‖ ≤ a) :
    CoeffNormBounded (∑ l, C (c l) * frameCoord l : MvPowerSeries (Fin F.m) H) a :=
  coeffNormBounded_sum _ _ ha fun l _ => (coeffNormBounded_mul (coeffNormBounded_C (c l)) (coeffNormBounded_frameCoord F l)).mono (by rw [mul_one]; exact hc l)

lemma totalDegreeLE_sum_C_mul_frameCoord (c : Fin F.m → H) : TotalDegreeLE (∑ l, C (c l) * frameCoord l : MvPowerSeries (Fin F.m) H) 1 :=
  totalDegreeLE_sum _ _ fun l _ => by simpa using totalDegreeLE_mul (totalDegreeLE_C (c l) 0) (totalDegreeLE_frameCoord F l)

noncomputable def setYZeroRingHom : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E →+* MvPowerSeries (Fin F.m) E :=
  (killCompl (R := E) (⟨Sum.inl, Sum.inl_injective⟩ : Fin F.m ↪ Fin F.m ⊕ Fin F.M1)).toRingHom

lemma coeff_setYZeroRingHom (f : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E) (J : Fin F.m →₀ ℕ) :
    coeff J (setYZeroRingHom F f) = coeff (Finsupp.mapDomain Sum.inl J) f := by
  simp [setYZeroRingHom, coeff_killCompl, Finsupp.embDomain_eq_mapDomain]

lemma restrictYZero_eq_setYZeroRingHom (f : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E) : restrictYZero f = setYZeroRingHom F f := by
  ext J; rw [coeff_setYZeroRingHom]; rfl

lemma setYZeroRingHom_frameCoordInl (l : Fin F.m) : setYZeroRingHom F (frameCoordInl l) = frameCoord l := by
  unfold frameCoordInl frameCoord; split_ifs
  · exact map_one _
  · exact killCompl_X (R := E) (e := (⟨Sum.inl, Sum.inl_injective⟩ : Fin F.m ↪ Fin F.m ⊕ Fin F.M1)) l

lemma setYZeroRingHom_X_inr (r : Fin F.M1) : setYZeroRingHom F (X (Sum.inr r)) = 0 :=
  killCompl_X_eq_zero (R := E) (e := (⟨Sum.inl, Sum.inl_injective⟩ : Fin F.m ↪ Fin F.m ⊕ Fin F.M1))
    (by rintro ⟨l, hl⟩; cases hl)

lemma setYZeroRingHom_C (c : E) : setYZeroRingHom F (C c) = C c := killCompl_C (R := E) c

lemma mapDomain_inl_sum_elim_eq_zero (J : Fin F.m →₀ ℕ) :
    ((Finsupp.mapDomain Sum.inl J : Fin F.m ⊕ Fin F.M1 →₀ ℕ).sum fun i n => Sum.elim (fun _ => 0) (fun _ => n) i) = 0 := by
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun b m1 m2 => by cases b <;> simp)]
  simp

lemma monomialWeight_sumElim (a b : ℝ) (I : Fin F.m ⊕ Fin F.M1 →₀ ℕ) :
    monomialWeight (Sum.elim (fun _ : Fin F.m => a) (fun _ : Fin F.M1 => b)) I =
      a ^ (I.sum fun i n => Sum.elim (fun _ => n) (fun _ => 0) i) *
        b ^ (I.sum fun i n => Sum.elim (fun _ => 0) (fun _ => n) i) := by
  unfold monomialWeight Finsupp.prod Finsupp.sum
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases i <;> simp

lemma weightedCoeffTendstoZero_of_isWeightedRestricted {a b : ℝ} {f : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E} (h : IsWeightedRestricted a b f) :
    WeightedCoeffTendstoZero (Sum.elim (fun _ : Fin F.m => a) (fun _ : Fin F.M1 => b)) f := by
  intro δ hδ
  refine (h δ hδ).subset fun I hI => ?_
  rw [Set.mem_setOf_eq, monomialWeight_sumElim, ← mul_assoc] at hI
  exact hI

lemma weightedCoeffTendstoZero_map {w : Fin F.m ⊕ Fin F.M1 → ℝ} (T : E →+* H) (hT : ∀ y, ‖T y‖ = ‖y‖)
    {f : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E} (h : WeightedCoeffTendstoZero w f) : WeightedCoeffTendstoZero w (MvPowerSeries.map T f) := by
  intro δ hδ
  refine (h δ hδ).subset fun I hI => ?_
  rw [Set.mem_setOf_eq, coeff_map, hT] at hI
  exact hI

end

lemma not_isPBasis_zero {κ : Type u} [Field κ] {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → κ) :
    ¬ Desingularization.LogResolution.ThickLocalUniformization.IsPBasis 0 t := by
  intro h
  obtain ⟨a, ha, huniq⟩ := h 1
  by_cases hι : IsEmpty ι
  · have h1 := huniq (fun _ => 0) (by simpa using ha)
    have h2 := huniq (fun _ => 1) (by simpa using ha)
    have := congrFun (h1.trans h2.symm) (fun i => (hι.false i).elim)
    exact zero_ne_one this
  · rw [not_isEmpty_iff] at hι
    obtain ⟨i⟩ := hι
    have : IsEmpty (ι → Fin 0) := ⟨fun f => (f i).elim0⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty] at ha
    exact one_ne_zero ha

section
variable {p : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E] {κ : Type u} [Field κ] (F : FrobeniusFiniteFrame p E κ)
  {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (T₁ T₂ : E →+* H)

noncomputable def frameChangePoint : Fin F.m ⊕ Fin F.M1 → MvPowerSeries (Fin F.m) H :=
  Sum.elim (frameChangeX F T₁ T₂) (frameChangeY F T₁ T₂)

variable {w : Fin F.m ⊕ Fin F.M1 → ℝ} (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, CoeffNormBounded (frameChangePoint F T₁ T₂ i) (w i))
include hw hz

set_option maxHeartbeats 600000 in
lemma evalSubst_sub_frameChangePoint {A B : MvPowerSeries (Fin F.m ⊕ Fin F.M1) H} (hA : WeightedCoeffTendstoZero w A) (hB : WeightedCoeffTendstoZero w B) :
    evalSubst (A - B) (frameChangePoint F T₁ T₂) = evalSubst A (frameChangePoint F T₁ T₂) - evalSubst B (frameChangePoint F T₁ T₂) :=
  map_sub (evalRingHom hw hz) ⟨A, hA⟩ ⟨B, hB⟩

lemma evalSubst_sum_frameChangePoint {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries (Fin F.m ⊕ Fin F.M1) H)
    (hf : ∀ i, WeightedCoeffTendstoZero w (f i)) :
    evalSubst (∑ i ∈ s, f i) (frameChangePoint F T₁ T₂) = ∑ i ∈ s, evalSubst (f i) (frameChangePoint F T₁ T₂) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using evalSubst_C (z := frameChangePoint F T₁ T₂) (σ := Fin F.m ⊕ Fin F.M1) (0 : H)
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      evalSubst_add hz (hf j) ((weightedNullSubring (H := H) hw).sum_mem fun i _ => hf i), ih]

omit hz in
lemma weightedCoeffTendstoZero_frameCoordInl (l : Fin F.m) : WeightedCoeffTendstoZero w (frameCoordInl l : MvPowerSeries (Fin F.m ⊕ Fin F.M1) H) := by
  by_cases h : l = zeroIndex F
  · rw [h, frameCoordInl_zeroIndex]; simpa using weightedCoeffTendstoZero_C (w := w) (1 : H)
  · rw [frameCoordInl_of_ne F h]; exact weightedCoeffTendstoZero_X _

omit hz in
lemma weightedCoeffTendstoZero_sum_C_mul_frameCoordInl (c : Fin F.m → H) : WeightedCoeffTendstoZero w (∑ l, C (c l) * frameCoordInl l : MvPowerSeries (Fin F.m ⊕ Fin F.M1) H) :=
  (weightedNullSubring (H := H) hw).sum_mem fun l _ => (weightedNullSubring (H := H) hw).mul_mem (weightedCoeffTendstoZero_C _) (weightedCoeffTendstoZero_frameCoordInl F hw l)

omit hw hz in
lemma map_frameLinearForms_inl (l : Fin F.m) : MvPowerSeries.map T₁ (frameLinearForms F.M F.a (Sum.inl l)) =
    ∑ l', C (T₁ (F.M⁻¹ l l')) * frameCoordInl l' := by
  simp only [frameLinearForms, Sum.elim_inl, map_sum, map_mul, MvPowerSeries.map_C, map_frameCoordInl]

omit hw hz in
lemma map_frameLinearForms_inr (r : Fin F.M1) : MvPowerSeries.map T₁ (frameLinearForms F.M F.a (Sum.inr r)) =
    X (Sum.inr r) + ∑ l, C (T₁ (F.a r l)) * MvPowerSeries.map T₁ (frameLinearForms F.M F.a (Sum.inl l)) := by
  simp only [frameLinearForms, Sum.elim_inl, Sum.elim_inr, map_add, map_sum, map_mul, MvPowerSeries.map_C,
    MvPowerSeries.map_X, map_frameCoordInl]

omit hz in
lemma weightedCoeffTendstoZero_map_frameLinearForms (j : Fin F.m ⊕ Fin F.M1) : WeightedCoeffTendstoZero w (MvPowerSeries.map T₁ (frameLinearForms F.M F.a j)) := by
  rcases j with l | r
  · rw [map_frameLinearForms_inl]; exact weightedCoeffTendstoZero_sum_C_mul_frameCoordInl F hw _
  · rw [map_frameLinearForms_inr]
    exact (weightedNullSubring (H := H) hw).add_mem (weightedCoeffTendstoZero_X _) ((weightedNullSubring (H := H) hw).sum_mem fun l _ =>
      (weightedNullSubring (H := H) hw).mul_mem (weightedCoeffTendstoZero_C _) (by rw [map_frameLinearForms_inl]; exact weightedCoeffTendstoZero_sum_C_mul_frameCoordInl F hw _))

lemma evalSubst_one_frameChangePoint : evalSubst (1 : MvPowerSeries (Fin F.m ⊕ Fin F.M1) H) (frameChangePoint F T₁ T₂) = 1 := by
  simpa using evalSubst_C (z := frameChangePoint F T₁ T₂) (σ := Fin F.m ⊕ Fin F.M1) (1 : H)

lemma evalSubst_frameCoordInl_frameChangePoint (l : Fin F.m) : evalSubst (frameCoordInl l : MvPowerSeries (Fin F.m ⊕ Fin F.M1) H) (frameChangePoint F T₁ T₂) =
    frameChangeX F T₁ T₂ l := by
  by_cases h : l = zeroIndex F
  · rw [h, frameCoordInl_zeroIndex, frameChangeX_zeroIndex, evalSubst_one_frameChangePoint F T₁ T₂ hw hz]
  · rw [frameCoordInl_of_ne F h, evalSubst_X]; rfl

omit [CompleteSpace H] hw hz in
lemma sum_matrix_inv_mul_frameChangeX (l : Fin F.m) :
    ∑ l', C (T₁ (F.M⁻¹ l l')) * frameChangeX F T₁ T₂ l' = inverseFrameLinearForms F T₂ l := by
  simp only [frameChangeX, inverseFrameLinearForms, Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul, ← map_sum]
  congr 2
  have hm : F.M⁻¹.map T₁ * (F.M.map T₁ * (F.M.map T₂)⁻¹) = (F.M.map T₂)⁻¹ := by
    rw [← Matrix.mul_assoc, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ (isUnit_det_matrix F),
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
  have := congrFun (congrFun hm l) k
  rw [Matrix.mul_apply] at this
  simpa [Matrix.map_apply] using this

omit [CompleteSpace H] hw hz in
lemma map_restrictYZero_frameLinearForms_inl (l : Fin F.m) : MvPowerSeries.map T₂ (restrictYZero (frameLinearForms F.M F.a (Sum.inl l))) = inverseFrameLinearForms F T₂ l := by
  rw [restrictYZero_eq_setYZeroRingHom]
  simp only [frameLinearForms, Sum.elim_inl, map_sum, map_mul, setYZeroRingHom_C, setYZeroRingHom_frameCoordInl, MvPowerSeries.map_C, map_frameCoord, inverseFrameLinearForms,
    matrix_map_inv, Matrix.map_apply]

lemma evalSubst_map_frameLinearForms_inl (l : Fin F.m) : evalSubst (MvPowerSeries.map T₁ (frameLinearForms F.M F.a (Sum.inl l))) (frameChangePoint F T₁ T₂) =
    inverseFrameLinearForms F T₂ l := by
  rw [map_frameLinearForms_inl, evalSubst_sum_frameChangePoint F T₁ T₂ hw hz _ _ fun l' => weightedCoeffTendstoZero_mul hw (weightedCoeffTendstoZero_C _) (weightedCoeffTendstoZero_frameCoordInl F hw l')]
  rw [← sum_matrix_inv_mul_frameChangeX]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [evalSubst_mul hw hz (weightedCoeffTendstoZero_C _) (weightedCoeffTendstoZero_frameCoordInl F hw l'), evalSubst_C, evalSubst_frameCoordInl_frameChangePoint F T₁ T₂ hw hz]

lemma evalSubst_map_frameLinearForms (j : Fin F.m ⊕ Fin F.M1) : evalSubst (MvPowerSeries.map T₁ (frameLinearForms F.M F.a j)) (frameChangePoint F T₁ T₂) =
    MvPowerSeries.map T₂ (restrictYZero (frameLinearForms F.M F.a j)) := by
  rcases j with l | r
  · rw [evalSubst_map_frameLinearForms_inl F T₁ T₂ hw hz, map_restrictYZero_frameLinearForms_inl]
  · have hin : ∀ l, WeightedCoeffTendstoZero w (C (T₁ (F.a r l)) * MvPowerSeries.map T₁ (frameLinearForms F.M F.a (Sum.inl l))) :=
      fun l => weightedCoeffTendstoZero_mul hw (weightedCoeffTendstoZero_C _) (weightedCoeffTendstoZero_map_frameLinearForms F T₁ hw _)
    rw [map_frameLinearForms_inr, evalSubst_add hz (weightedCoeffTendstoZero_X _) ((weightedNullSubring (H := H) hw).sum_mem fun l _ => hin l),
      evalSubst_X, evalSubst_sum_frameChangePoint F T₁ T₂ hw hz _ _ hin]
    have e1 : ∀ l, evalSubst (C (T₁ (F.a r l)) * MvPowerSeries.map T₁ (frameLinearForms F.M F.a (Sum.inl l))) (frameChangePoint F T₁ T₂) =
        C (T₁ (F.a r l)) * inverseFrameLinearForms F T₂ l := fun l => by
      rw [evalSubst_mul hw hz (weightedCoeffTendstoZero_C _) (weightedCoeffTendstoZero_map_frameLinearForms F T₁ hw _), evalSubst_C, evalSubst_map_frameLinearForms_inl F T₁ T₂ hw hz]
    rw [Finset.sum_congr rfl fun l _ => e1 l, restrictYZero_eq_setYZeroRingHom]
    simp only [frameLinearForms, Sum.elim_inr, map_add, map_sum, map_mul, setYZeroRingHom_X_inr, setYZeroRingHom_C, zero_add,
      MvPowerSeries.map_C]
    have e2 : ∀ l, MvPowerSeries.map T₂ (setYZeroRingHom F (∑ l', C (F.M⁻¹ l l') * frameCoordInl l')) = inverseFrameLinearForms F T₂ l := fun l => by
      rw [← restrictYZero_eq_setYZeroRingHom]; exact map_restrictYZero_frameLinearForms_inl F T₂ l
    simp only [map_sum, map_mul, setYZeroRingHom_C, MvPowerSeries.map_C] at e2
    simp only [e2]
    show frameChangeY F T₁ T₂ r + _ = _
    unfold frameChangeY
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← add_mul, ← map_add, sub_add_cancel]

end

end WeightedNullSubring.CoeffNormBounded

open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.WeightedNullSubring.CoeffNormBounded in
theorem residueNormSubstEqZeroXZeroEqOne (p : ℕ) : ResidueNormSubstEqZeroXZeroEqOne p := by
  intro E _ _ _ κ _ F H _ _ _ T₁ T₂ R' ε hiso ht hlink hρ hε1 N' zX h2 zY hN hY G hG
  show F.residueNormModXZeroSubOne T₂ (evalSubst (MvPowerSeries.map T₁ G) (frameChangePoint F T₁ T₂)) = 0
  have hT₁ : ∀ y, ‖T₁ y‖ = ‖y‖ := fun y => (hiso y).1
  have hT₂ : ∀ y, ‖T₂ y‖ = ‖y‖ := fun y => (hiso y).2
  have hN' : ∀ l l', ‖((F.M.map T₁) * (F.M.map T₂)⁻¹) l l'‖ ≤ R' := hN
  have hY' : ∀ r l', ‖∑ l, (T₂ (F.a r l) - T₁ (F.a r l)) * (F.M.map T₂)⁻¹ l l'‖ ≤ ε := hY
  have hR1 : 1 ≤ R' := by
    have h := hN' (zeroIndex F) (zeroIndex F)
    rwa [mul_inv_map_matrix_zeroIndex_apply, if_pos rfl, norm_one] at h
  have hε0 : ∀ _ : Fin F.M1, 0 ≤ ε := fun r => (norm_nonneg _).trans (hY' r (zeroIndex F))
  let w : Fin F.m ⊕ Fin F.M1 → ℝ := Sum.elim (fun _ => R') (fun _ => ε)
  have hw : ∀ i, 0 ≤ w i := by
    rintro (l | r)
    · exact zero_le_one.trans hR1
    · exact hε0 r
  have hwp : w = Sum.elim (fun _ : Fin F.m => R') (fun _ : Fin F.M1 => max ε 0) := by
    funext i
    rcases i with l | r
    · rfl
    · exact (max_eq_left (hε0 r)).symm
  have hz : ∀ i, CoeffNormBounded (frameChangePoint F T₁ T₂ i) (w i) := by
    rintro (l | r)
    · exact coeffNormBounded_sum_C_mul_frameCoord F (zero_le_one.trans hR1) (hN' l)
    · show CoeffNormBounded (frameChangeY F T₁ T₂ r) ε
      rw [frameChangeY_eq]; exact coeffNormBounded_sum_C_mul_frameCoord F (hε0 r) (hY' r)
  have hzd : ∀ i, TotalDegreeLE (frameChangePoint F T₁ T₂ i) 1 := by
    rintro (l | r)
    · exact totalDegreeLE_sum_C_mul_frameCoord F _
    · show TotalDegreeLE (frameChangeY F T₁ T₂ r) 1
      rw [frameChangeY_eq]; exact totalDegreeLE_sum_C_mul_frameCoord F _
  have hp : p.Prime := by
    rcases CharP.char_is_prime_or_zero E p with h | h
    · exact h
    · subst h; exact absurd F.pbst (not_isPBasis_zero _)
  have : CharP H p := charP_of_injective_ringHom (f := T₁) T₁.injective p
  have hεp0 : 0 ≤ max ε 0 := le_max_right _ _
  have hεp1 : max ε 0 < 1 := max_lt hε1 one_pos
  have halN : ∀ c, WeightedCoeffTendstoZero w (MvPowerSeries.map T₁ (F.alT c)) := fun c => by
    rw [hwp]; exact weightedCoeffTendstoZero_map F T₁ hT₁ (weightedCoeffTendstoZero_of_isWeightedRestricted F (F.alT_in R' (max ε 0) hR1 hεp0 hεp1 hρ c))
  have hXN : ∀ j, WeightedCoeffTendstoZero w (MvPowerSeries.map T₁ (frameLinearForms F.M F.a j)) := weightedCoeffTendstoZero_map_frameLinearForms F T₁ hw
  let S := weightedNullSubring (H := H) hw
  let alTs : κ →+* S := ((MvPowerSeries.map T₁).comp F.alT).codRestrict S fun c => halN c
  let Φ : κ →+* MvPowerSeries (Fin F.m) H := (evalRingHom hw hz).comp alTs
  let Ψ : κ →+* MvPowerSeries (Fin F.m) H := ((MvPowerSeries.map T₂).comp (setYZeroRingHom F)).comp F.alT
  have hΦ : ∀ c, Φ c = evalSubst (MvPowerSeries.map T₁ (F.alT c)) (frameChangePoint F T₁ T₂) := fun c => rfl
  have hΨ : ∀ c, Ψ c = MvPowerSeries.map T₂ (setYZeroRingHom F (F.alT c)) := fun c => rfl
  have hE2 := evalSubst_map_frameLinearForms F T₁ T₂ hw hz
  obtain ⟨r1, hr1, hr1'⟩ := F.alT_cong R' (max ε 0) hR1 hεp0 hεp1 hρ
  obtain ⟨r2, hr2, hr2'⟩ := F.alT_cong 1 0 le_rfl le_rfl zero_lt_one (by rw [mul_one]; exact F.ρ_lt)
  obtain ⟨hl1, r3, hr3, hr3'⟩ := hlink
  have hr0 : 0 ≤ max (max r1 r2) (max r3 0) := le_max_of_le_right (le_max_right _ _)
  have hΦΨ : Φ = Ψ := by
    refine ringHom_eq_of_isPBasis_of_coeffNormBounded_sub hp F.pbst Φ Ψ ?_ ?_ (r0 := max (max r1 r2) (max r3 0))
      (max_lt (max_lt hr1 hr2) (max_lt hr3 one_pos)) ?_
    · rintro (i | b)
      · rw [hΦ, hΨ, Sum.elim_inl, F.alT_s0, MvPowerSeries.map_C, evalSubst_C, setYZeroRingHom_C, MvPowerSeries.map_C,
          hl1 i]
      · rw [hΦ, hΨ, Sum.elim_inr, F.alT_ss, hE2, restrictYZero_eq_setYZeroRingHom]
    · intro c J
      rw [hΨ, coeff_map, hT₂, coeff_setYZeroRingHom]
      exact F.alT_le c _
    · intro c
      have e1 : evalSubst (MvPowerSeries.map T₁ (F.alT c - C (F.al c))) (frameChangePoint F T₁ T₂) =
          evalSubst (MvPowerSeries.map T₁ (F.alT c)) (frameChangePoint F T₁ T₂) - C (T₁ (F.al c)) := by
        rw [map_sub (MvPowerSeries.map T₁), MvPowerSeries.map_C,
          evalSubst_sub_frameChangePoint F T₁ T₂ hw hz (halN c) (weightedCoeffTendstoZero_C _), evalSubst_C]
      have e2 : MvPowerSeries.map T₂ (setYZeroRingHom F (C (F.al c) - F.alT c)) =
          C (T₂ (F.al c)) - MvPowerSeries.map T₂ (setYZeroRingHom F (F.alT c)) := by
        rw [map_sub (setYZeroRingHom F), setYZeroRingHom_C, map_sub (MvPowerSeries.map T₂), MvPowerSeries.map_C]
      have hsplit : Φ c - Ψ c = evalSubst (MvPowerSeries.map T₁ (F.alT c - C (F.al c))) (frameChangePoint F T₁ T₂) +
          C (T₁ (F.al c) - T₂ (F.al c)) + MvPowerSeries.map T₂ (setYZeroRingHom F (C (F.al c) - F.alT c)) := by
        rw [hΦ, hΨ, e1, e2, map_sub C]; ring
      rw [hsplit]
      refine coeffNormBounded_add (coeffNormBounded_add ?_ ?_) ?_
      · refine coeffNormBounded_evalSubst hz hr0 fun I => ?_
        rw [coeff_map, hT₁, hwp, monomialWeight_sumElim, ← mul_assoc]
        exact (hr1' c I).trans (le_max_of_le_left (le_max_left _ _))
      · exact (coeffNormBounded_C _).mono ((hr3' c).trans (le_max_of_le_right (le_max_left _ _)))
      · intro J
        rw [coeff_map, hT₂, coeff_setYZeroRingHom, map_sub, norm_sub_rev]
        have := hr2' c (Finsupp.mapDomain Sum.inl J)
        rw [one_pow, mul_one, mapDomain_inl_sum_elim_eq_zero, pow_zero, mul_one, map_sub] at this
        exact this.trans (le_max_of_le_left (le_max_right _ _))
  let hXYs : Fin F.m ⊕ Fin F.M1 → S := fun j => ⟨MvPowerSeries.map T₁ (frameLinearForms F.M F.a j), hXN j⟩
  have hFYe : ∀ i, MvPowerSeries.map T₁ (F.relationSeries i) =
      ((MvPolynomial.eval₂ alTs hXYs (F.f i) : S) : MvPowerSeries (Fin F.m ⊕ Fin F.M1) H) := fun i => by
    unfold FrobeniusFiniteFrame.relationSeries
    rw [MvPolynomial.eval₂_comp_left (MvPowerSeries.map T₁)]
    exact (MvPolynomial.eval₂_comp_left S.subtype alTs hXYs (F.f i)).symm
  have hFYN : ∀ i, WeightedCoeffTendstoZero w (MvPowerSeries.map T₁ (F.relationSeries i)) := fun i => by
    rw [hFYe i]; exact (MvPolynomial.eval₂ alTs hXYs (F.f i)).2
  have hE4 : ∀ i, evalSubst (MvPowerSeries.map T₁ (F.relationSeries i)) (frameChangePoint F T₁ T₂) = MvPowerSeries.map T₂ (F.relationsAtZero i) := by
    intro i
    rw [hFYe i, ← evalRingHom_apply hw hz, MvPolynomial.eval₂_comp_left (evalRingHom hw hz)]
    have e2 : (evalRingHom hw hz).comp alTs = ((MvPowerSeries.map T₂).comp (setYZeroRingHom F)).comp F.alT := hΦΨ
    have e3 : (evalRingHom hw hz) ∘ hXYs = ((MvPowerSeries.map T₂).comp (setYZeroRingHom F)) ∘ frameLinearForms F.M F.a := by
      funext j
      rw [Function.comp_apply, evalRingHom_apply, Function.comp_apply, RingHom.comp_apply, ← restrictYZero_eq_setYZeroRingHom]
      exact hE2 j
    rw [e2, e3, ← MvPolynomial.eval₂_comp_left]
    unfold FrobeniusFiniteFrame.relationsAtZero FrobeniusFiniteFrame.relationSeries
    rw [restrictYZero_eq_setYZeroRingHom]; rfl
  have hE5 : ∀ i, frameChangeY F T₁ T₂ (F.tIdx i) = 0 := by
    intro i
    unfold frameChangeY
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : l = zeroIndex F
    · have h0 : T₂ (F.a (F.tIdx i) (zeroIndex F)) - T₁ (F.a (F.tIdx i) (zeroIndex F)) = 0 := sub_eq_zero.mpr (ht i).symm
      rw [hl, h0, map_zero, zero_mul]
    · rw [F.t_row i l (val_ne_zero_of_ne_zeroIndex F hl), map_zero, map_zero, sub_zero, map_zero, zero_mul]
  obtain ⟨q, q', q0, hq, hq', hq0, hGeq⟩ := hG
  have hqN : ∀ i, WeightedCoeffTendstoZero w (MvPowerSeries.map T₁ (q i)) := fun i => by
    rw [hwp]; exact weightedCoeffTendstoZero_map F T₁ hT₁ (by rw [← hwp]; exact weightedCoeffTendstoZero_of_isWeightedRestricted F (hq i))
  have hq'N : ∀ i, WeightedCoeffTendstoZero w (MvPowerSeries.map T₁ (q' i)) := fun i => by
    rw [hwp]; exact weightedCoeffTendstoZero_map F T₁ hT₁ (by rw [← hwp]; exact weightedCoeffTendstoZero_of_isWeightedRestricted F (hq' i))
  have hq0N : WeightedCoeffTendstoZero w (MvPowerSeries.map T₁ q0) := by
    rw [hwp]; exact weightedCoeffTendstoZero_map F T₁ hT₁ (by rw [← hwp]; exact weightedCoeffTendstoZero_of_isWeightedRestricted F hq0)
  have n1 : ∀ i, WeightedCoeffTendstoZero w (MvPowerSeries.map T₁ (q i) * MvPowerSeries.map T₁ (F.relationSeries i)) :=
    fun i => weightedCoeffTendstoZero_mul hw (hqN i) (hFYN i)
  have n2 : ∀ i, WeightedCoeffTendstoZero w (MvPowerSeries.map T₁ (q' i) * X (Sum.inr (F.tIdx i))) :=
    fun i => weightedCoeffTendstoZero_mul hw (hq'N i) (weightedCoeffTendstoZero_X _)
  have n3 : WeightedCoeffTendstoZero w (X (Sum.inl ⟨0, F.m_pos⟩) - 1 : MvPowerSeries (Fin F.m ⊕ Fin F.M1) H) :=
    S.sub_mem (weightedCoeffTendstoZero_X _) S.one_mem
  have hmapG : MvPowerSeries.map T₁ G =
      (∑ i, MvPowerSeries.map T₁ (q i) * MvPowerSeries.map T₁ (F.relationSeries i) +
        ∑ i, MvPowerSeries.map T₁ (q' i) * X (Sum.inr (F.tIdx i))) +
      MvPowerSeries.map T₁ q0 * (X (Sum.inl ⟨0, F.m_pos⟩) - 1) := by
    rw [hGeq]
    simp only [map_add, map_sum, map_mul, map_sub, map_one, MvPowerSeries.map_X]
  have hgeq : evalSubst (MvPowerSeries.map T₁ G) (frameChangePoint F T₁ T₂) =
      ∑ i, evalSubst (MvPowerSeries.map T₁ (q i)) (frameChangePoint F T₁ T₂) * MvPowerSeries.map T₂ (F.relationsAtZero i) := by
    rw [hmapG, evalSubst_add hz (S.add_mem (S.sum_mem fun i _ => n1 i) (S.sum_mem fun i _ => n2 i))
      (weightedCoeffTendstoZero_mul hw hq0N n3), evalSubst_add hz (S.sum_mem fun i _ => n1 i) (S.sum_mem fun i _ => n2 i),
      evalSubst_sum_frameChangePoint F T₁ T₂ hw hz _ _ n1, evalSubst_sum_frameChangePoint F T₁ T₂ hw hz _ _ n2]
    have s2 : ∑ i, evalSubst (MvPowerSeries.map T₁ (q' i) * X (Sum.inr (F.tIdx i))) (frameChangePoint F T₁ T₂) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [evalSubst_mul hw hz (hq'N i) (weightedCoeffTendstoZero_X _), evalSubst_X]
        show _ * frameChangeY F T₁ T₂ (F.tIdx i) = 0
        rw [hE5, mul_zero]
    have s3 : evalSubst (MvPowerSeries.map T₁ q0 * (X (Sum.inl ⟨0, F.m_pos⟩) - 1)) (frameChangePoint F T₁ T₂) = 0 := by
      rw [evalSubst_mul hw hz hq0N n3, evalSubst_sub_frameChangePoint F T₁ T₂ hw hz (weightedCoeffTendstoZero_X _) S.one_mem, evalSubst_X,
        evalSubst_one_frameChangePoint F T₁ T₂ hw hz]
      show _ * (frameChangeX F T₁ T₂ (zeroIndex F) - 1) = 0
      rw [frameChangeX_zeroIndex, sub_self, mul_zero]
    rw [s2, s3, add_zero, add_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [evalSubst_mul hw hz (hqN i) (hFYN i), hE4]
  have hres : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (-evalSubst (MvPowerSeries.map T₁ (q i)) (frameChangePoint F T₁ T₂)) := fun i δ hδ => by
    simpa only [map_neg, norm_neg] using isRestricted_evalSubst hz hzd (hqN i) δ hδ
  have hres0 : Desingularization.NonarchimedeanAnalysis.IsRestricted (0 : MvPowerSeries (Fin F.m) H) := fun δ hδ => by
    convert Set.finite_empty using 1
    ext I
    simp [not_le.mpr hδ]
  have hsup0 : ∀ f : MvPowerSeries (Fin F.m) H, 0 ≤ Desingularization.NonarchimedeanAnalysis.supNorm f := fun f => Real.iSup_nonneg fun _ => norm_nonneg _
  unfold FrobeniusFiniteFrame.residueNormModXZeroSubOne
  apply le_antisymm
  · refine (ciInf_le ⟨0, ?_⟩ ⟨(fun i => -evalSubst (MvPowerSeries.map T₁ (q i)) (frameChangePoint F T₁ T₂), 0),
      hres, hres0⟩).trans (le_of_eq ?_)
    · rintro _ ⟨x, rfl⟩; exact hsup0 _
    · rw [hgeq]
      simp [Desingularization.NonarchimedeanAnalysis.supNorm, neg_mul, Finset.sum_neg_distrib]
  · exact Real.iInf_nonneg fun _ => hsup0 _

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

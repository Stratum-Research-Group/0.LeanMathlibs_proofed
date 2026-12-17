import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.GroundChange.RelationIdeal
import Desingularization.LogResolution.PurelyInseparableApproximation.PBasisCoefficientSeries
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan

namespace WeightedRelationIdeal

section
variable {E : Type u} [NormedField E] {m M1 : ℕ}

noncomputable def weight (R ε : ℝ) (I : Fin m ⊕ Fin M1 →₀ ℕ) : ℝ :=
  R ^ (I.sum fun i n => Sum.elim (fun _ => n) (fun _ => 0) i) *
    ε ^ (I.sum fun i n => Sum.elim (fun _ => 0) (fun _ => n) i)

lemma weight_add (R ε : ℝ) (I J : Fin m ⊕ Fin M1 →₀ ℕ) : weight R ε (I + J) = weight R ε I * weight R ε J := by
  unfold weight
  rw [Finsupp.sum_add_index' (fun i => by cases i <;> rfl) (fun i a b => by cases i <;> simp),
    Finsupp.sum_add_index' (fun i => by cases i <;> rfl) (fun i a b => by cases i <;> simp), pow_add, pow_add]
  ring

lemma weight_zero (R ε : ℝ) : weight R ε (0 : Fin m ⊕ Fin M1 →₀ ℕ) = 1 := by
  simp [weight]

lemma weight_smul (R ε : ℝ) (k : ℕ) (I : Fin m ⊕ Fin M1 →₀ ℕ) : weight R ε (k • I) = weight R ε I ^ k := by
  induction k with
  | zero => simp [weight_zero]
  | succ k ih => rw [succ_nsmul, weight_add, ih, pow_succ]

lemma weight_pos {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (I : Fin m ⊕ Fin M1 →₀ ℕ) : 0 < weight R ε I := by
  unfold weight; positivity

lemma isWeightedRestricted_iff (R ε : ℝ) (f : MvPowerSeries (Fin m ⊕ Fin M1) E) :
    IsWeightedRestricted R ε f ↔ ∀ δ : ℝ, 0 < δ → {I | δ ≤ ‖coeff I f‖ * weight R ε I}.Finite := by
  unfold IsWeightedRestricted weight
  simp only [mul_assoc]
  rfl

lemma weightedGaussNorm_eq_iSup (R ε : ℝ) (f : MvPowerSeries (Fin m ⊕ Fin M1) E) :
    weightedGaussNorm R ε f = ⨆ I, ‖coeff I f‖ * weight R ε I := by
  unfold weightedGaussNorm weight
  simp only [mul_assoc]
  rfl

def WeightedBounded (R ε B : ℝ) (f : MvPowerSeries (Fin m ⊕ Fin M1) E) : Prop := ∀ I, ‖coeff I f‖ * weight R ε I ≤ B

variable {R ε : ℝ}

lemma exists_weightedBounded_of_isWeightedRestricted {f : MvPowerSeries (Fin m ⊕ Fin M1) E} (hf : IsWeightedRestricted R ε f) : ∃ B, 0 ≤ B ∧ WeightedBounded R ε B f := by
  classical
  have hfin := (isWeightedRestricted_iff R ε f).1 hf 1 one_pos
  have hnn : 0 ≤ ∑ I ∈ hfin.toFinset, ‖coeff I f‖ * weight R ε I :=
    Finset.sum_nonneg fun I hI => by
      have := (Set.Finite.mem_toFinset hfin).1 hI
      simp only [Set.mem_ofPred_eq] at this
      linarith
  refine ⟨1 + ∑ I ∈ hfin.toFinset, ‖coeff I f‖ * weight R ε I, by linarith, ?_⟩
  intro I
  by_cases hI : 1 ≤ ‖coeff I f‖ * weight R ε I
  · have hmem : I ∈ hfin.toFinset := (Set.Finite.mem_toFinset hfin).2 hI
    have h1 := Finset.single_le_sum (f := fun I => ‖coeff I f‖ * weight R ε I) (fun J hJ => by
      have := (Set.Finite.mem_toFinset hfin).1 hJ
      simp only [Set.mem_ofPred_eq] at this
      linarith) hmem
    linarith
  · push Not at hI
    linarith

lemma le_weightedGaussNorm {f : MvPowerSeries (Fin m ⊕ Fin M1) E} (hf : IsWeightedRestricted R ε f) (I : Fin m ⊕ Fin M1 →₀ ℕ) :
    ‖coeff I f‖ * weight R ε I ≤ weightedGaussNorm R ε f := by
  obtain ⟨B, -, hB⟩ := exists_weightedBounded_of_isWeightedRestricted hf
  rw [weightedGaussNorm_eq_iSup]
  exact le_ciSup (f := fun I => ‖coeff I f‖ * weight R ε I) ⟨B, by rintro _ ⟨J, rfl⟩; exact hB J⟩ I

lemma weightedGaussNorm_le_of_weightedBounded {f : MvPowerSeries (Fin m ⊕ Fin M1) E} {B : ℝ} (hf : WeightedBounded R ε B f) : weightedGaussNorm R ε f ≤ B := by
  rw [weightedGaussNorm_eq_iSup]; exact ciSup_le hf

lemma weightedBounded_weightedGaussNorm {f : MvPowerSeries (Fin m ⊕ Fin M1) E} (hf : IsWeightedRestricted R ε f) : WeightedBounded R ε (weightedGaussNorm R ε f) f := le_weightedGaussNorm hf

lemma weightedBounded_mono {f : MvPowerSeries (Fin m ⊕ Fin M1) E} {A B : ℝ} (h : WeightedBounded R ε A f) (hAB : A ≤ B) : WeightedBounded R ε B f :=
  fun I => (h I).trans hAB

lemma weightedBounded_zero {B : ℝ} (hB : 0 ≤ B) : WeightedBounded R ε B (0 : MvPowerSeries (Fin m ⊕ Fin M1) E) := by
  intro I; simp [hB]

lemma weightedBounded_add [IsUltrametricDist E] {f g : MvPowerSeries (Fin m ⊕ Fin M1) E} {B : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hf : WeightedBounded R ε B f) (hg : WeightedBounded R ε B g) : WeightedBounded R ε B (f + g) := by
  intro I
  have hw := (weight_pos hR hε I).le
  rw [map_add]
  calc ‖coeff I f + coeff I g‖ * weight R ε I ≤ max ‖coeff I f‖ ‖coeff I g‖ * weight R ε I :=
        mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) hw
    _ ≤ B := by
        rw [max_mul_of_nonneg _ _ hw]; exact max_le (hf I) (hg I)

lemma weightedBounded_sum [IsUltrametricDist E] {ι : Type*} (s : Finset ι) {f : ι → MvPowerSeries (Fin m ⊕ Fin M1) E} {B : ℝ}
    (hR : 0 < R) (hε : 0 < ε) (hB : 0 ≤ B) (hf : ∀ i ∈ s, WeightedBounded R ε B (f i)) : WeightedBounded R ε B (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weightedBounded_zero hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact weightedBounded_add hR hε (hf a (Finset.mem_insert_self _ _)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma weightedBounded_C_mul {f : MvPowerSeries (Fin m ⊕ Fin M1) E} {B : ℝ} (c : E) (hf : WeightedBounded R ε B f) :
    WeightedBounded R ε (‖c‖ * B) (C c * f) := by
  intro I
  rw [coeff_C_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf I) (norm_nonneg _)

lemma weightedBounded_mul [IsUltrametricDist E] {f g : MvPowerSeries (Fin m ⊕ Fin M1) E} {A B : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hf : WeightedBounded R ε A f) (hg : WeightedBounded R ε B g) : WeightedBounded R ε (A * B) (f * g) := by
  classical
  intro n
  have hw := weight_pos hR hε n
  rw [coeff_mul, ← le_div_iff₀ hw]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (div_nonneg (mul_nonneg hA hB) hw.le) ?_
  rintro ⟨a, b⟩ hab
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  rw [le_div_iff₀ hw, norm_mul, ← hab, weight_add]
  calc ‖coeff a f‖ * ‖coeff b g‖ * (weight R ε a * weight R ε b)
        = (‖coeff a f‖ * weight R ε a) * (‖coeff b g‖ * weight R ε b) := by ring
    _ ≤ A * B := mul_le_mul (hf a) (hg b) (by have := weight_pos hR hε b; positivity) hA

lemma isWeightedRestricted_of_support_subset_finite {f : MvPowerSeries (Fin m ⊕ Fin M1) E} (s : Set (Fin m ⊕ Fin M1 →₀ ℕ)) (hs : s.Finite)
    (h : ∀ I, coeff I f ≠ 0 → I ∈ s) : IsWeightedRestricted R ε f := by
  rw [isWeightedRestricted_iff]
  intro δ hδ
  refine hs.subset fun I hI => h I fun h0 => ?_
  simp only [Set.mem_ofPred_eq, h0, norm_zero, zero_mul] at hI
  linarith

lemma isWeightedRestricted_C (c : E) : IsWeightedRestricted R ε (C c : MvPowerSeries (Fin m ⊕ Fin M1) E) := by
  classical
  refine isWeightedRestricted_of_support_subset_finite {0} (Set.finite_singleton _) fun I hI => ?_
  rw [coeff_C] at hI; by_contra h; exact hI (if_neg h)

lemma isWeightedRestricted_zero : IsWeightedRestricted R ε (0 : MvPowerSeries (Fin m ⊕ Fin M1) E) := by simpa using isWeightedRestricted_C (R := R) (ε := ε) (0 : E)

lemma isWeightedRestricted_one : IsWeightedRestricted R ε (1 : MvPowerSeries (Fin m ⊕ Fin M1) E) := by simpa using isWeightedRestricted_C (R := R) (ε := ε) (1 : E)

lemma isWeightedRestricted_X (v : Fin m ⊕ Fin M1) : IsWeightedRestricted R ε (X v : MvPowerSeries (Fin m ⊕ Fin M1) E) := by
  classical
  refine isWeightedRestricted_of_support_subset_finite {Finsupp.single v 1} (Set.finite_singleton _) fun I hI => ?_
  rw [coeff_X] at hI; by_contra h; exact hI (if_neg h)

lemma isWeightedRestricted_monomial (d : Fin m ⊕ Fin M1 →₀ ℕ) (c : E) : IsWeightedRestricted R ε (MvPowerSeries.monomial d c : MvPowerSeries (Fin m ⊕ Fin M1) E) := by
  classical
  refine isWeightedRestricted_of_support_subset_finite {d} (Set.finite_singleton _) fun I hI => ?_
  rw [coeff_monomial] at hI; by_contra h; exact hI (if_neg h)

lemma isWeightedRestricted_add [IsUltrametricDist E] {f g : MvPowerSeries (Fin m ⊕ Fin M1) E} (hf : IsWeightedRestricted R ε f) (hg : IsWeightedRestricted R ε g) :
    IsWeightedRestricted R ε (f + g) := by
  rw [isWeightedRestricted_iff] at *
  intro δ hδ
  refine ((hf δ hδ).union (hg δ hδ)).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq, map_add] at hI ⊢
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at h
  have h1 := IsUltrametricDist.norm_add_le_max (coeff I f) (coeff I g)
  by_cases hw : 0 ≤ weight R ε I
  · have := mul_le_mul_of_nonneg_right h1 hw
    rw [max_mul_of_nonneg _ _ hw] at this
    have := max_lt h.1 h.2
    linarith
  · push Not at hw
    have := mul_nonpos_of_nonneg_of_nonpos (norm_nonneg (coeff I f + coeff I g)) hw.le
    linarith

lemma isWeightedRestricted_mul [IsUltrametricDist E] (hR : 0 < R) (hε : 0 < ε) {f g : MvPowerSeries (Fin m ⊕ Fin M1) E}
    (hf : IsWeightedRestricted R ε f) (hg : IsWeightedRestricted R ε g) : IsWeightedRestricted R ε (f * g) := by
  classical
  obtain ⟨A, hA0, hA⟩ := exists_weightedBounded_of_isWeightedRestricted hf
  obtain ⟨B, hB0, hB⟩ := exists_weightedBounded_of_isWeightedRestricted hg
  have hf' := (isWeightedRestricted_iff R ε f).1 hf
  have hg' := (isWeightedRestricted_iff R ε g).1 hg
  rw [isWeightedRestricted_iff]
  intro δ hδ
  set A' := A + 1
  set B' := B + 1
  have hA' : 0 < A' := by positivity
  have hB' : 0 < B' := by positivity
  have sa := hf' (δ / 2 / B') (by positivity)
  have sb := hg' (δ / 2 / A') (by positivity)
  refine ((sa.image2 (· + ·) sb)).subset fun n hn => ?_
  simp only [Set.mem_ofPred_eq] at hn
  by_contra hno
  have key : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal n, ‖coeff x.1 f * coeff x.2 g‖ ≤ δ / 2 / weight R ε n := by
    rintro ⟨a, b⟩ hab
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have hw := weight_pos hR hε n
    rw [le_div_iff₀ hw, norm_mul, ← hab, weight_add]
    have hwa := weight_pos hR hε a
    have hwb := weight_pos hR hε b
    by_contra hlt
    push Not at hlt
    apply hno
    have e : ‖coeff a f‖ * ‖coeff b g‖ * (weight R ε a * weight R ε b)
        = (‖coeff a f‖ * weight R ε a) * (‖coeff b g‖ * weight R ε b) := by ring
    rw [e] at hlt
    have ha1 := hA a
    have hb1 := hB b
    have hfa : δ / 2 / B' ≤ ‖coeff a f‖ * weight R ε a := by
      rw [div_le_iff₀ hB']
      by_contra h; push Not at h
      have : (‖coeff a f‖ * weight R ε a) * (‖coeff b g‖ * weight R ε b) ≤ (‖coeff a f‖ * weight R ε a) * B' :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have hgb : δ / 2 / A' ≤ ‖coeff b g‖ * weight R ε b := by
      rw [div_le_iff₀ hA']
      by_contra h; push Not at h
      have : (‖coeff a f‖ * weight R ε a) * (‖coeff b g‖ * weight R ε b) ≤ A' * (‖coeff b g‖ * weight R ε b) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    exact ⟨a, hfa, b, hgb, hab⟩
  have hw := weight_pos hR hε n
  have := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) key
  rw [← coeff_mul, le_div_iff₀ hw] at this
  linarith

lemma isWeightedRestricted_sum [IsUltrametricDist E] {ι : Type*} (s : Finset ι) {f : ι → MvPowerSeries (Fin m ⊕ Fin M1) E}
    (hf : ∀ i ∈ s, IsWeightedRestricted R ε (f i)) : IsWeightedRestricted R ε (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isWeightedRestricted_zero : IsWeightedRestricted R ε (0 : MvPowerSeries (Fin m ⊕ Fin M1) E))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isWeightedRestricted_add (hf a (Finset.mem_insert_self _ _)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isWeightedRestricted_prod [IsUltrametricDist E] (hR : 0 < R) (hε : 0 < ε) {ι : Type*} (s : Finset ι)
    {f : ι → MvPowerSeries (Fin m ⊕ Fin M1) E} (hf : ∀ i ∈ s, IsWeightedRestricted R ε (f i)) : IsWeightedRestricted R ε (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isWeightedRestricted_one : IsWeightedRestricted R ε (1 : MvPowerSeries (Fin m ⊕ Fin M1) E))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isWeightedRestricted_mul hR hε (hf a (Finset.mem_insert_self _ _)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isWeightedRestricted_pow [IsUltrametricDist E] (hR : 0 < R) (hε : 0 < ε) {f : MvPowerSeries (Fin m ⊕ Fin M1) E}
    (hf : IsWeightedRestricted R ε f) (k : ℕ) : IsWeightedRestricted R ε (f ^ k) := by
  induction k with
  | zero => simpa using (isWeightedRestricted_one : IsWeightedRestricted R ε (1 : MvPowerSeries (Fin m ⊕ Fin M1) E))
  | succ k ih => rw [pow_succ]; exact isWeightedRestricted_mul hR hε ih hf

end

section
variable {p : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E] {κ : Type u} [Field κ] (F : FrobeniusFiniteFrame p E κ) {R ε : ℝ}

lemma memRelationIdealWithUnit_zero : F.MemRelationIdealWithUnit R ε 0 :=
  ⟨0, 0, 0, fun _ => isWeightedRestricted_zero, fun _ => isWeightedRestricted_zero, isWeightedRestricted_zero, by simp⟩

variable {F}

lemma memRelationIdealWithUnit_add {x y : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E} (hx : F.MemRelationIdealWithUnit R ε x) (hy : F.MemRelationIdealWithUnit R ε y) :
    F.MemRelationIdealWithUnit R ε (x + y) := by
  obtain ⟨q, q', q0, hq, hq', hq0, rfl⟩ := hx
  obtain ⟨r, r', r0, hr, hr', hr0, rfl⟩ := hy
  refine ⟨q + r, q' + r', q0 + r0, fun i => isWeightedRestricted_add (hq i) (hr i), fun i => isWeightedRestricted_add (hq' i) (hr' i),
    isWeightedRestricted_add hq0 hr0, ?_⟩
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring

lemma memRelationIdealWithUnit_mul_of_isWeightedRestricted (hR : 0 < R) (hε : 0 < ε) {h x : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E} (hh : IsWeightedRestricted R ε h)
    (hx : F.MemRelationIdealWithUnit R ε x) : F.MemRelationIdealWithUnit R ε (h * x) := by
  obtain ⟨q, q', q0, hq, hq', hq0, rfl⟩ := hx
  refine ⟨fun i => h * q i, fun i => h * q' i, h * q0, fun i => isWeightedRestricted_mul hR hε hh (hq i),
    fun i => isWeightedRestricted_mul hR hε hh (hq' i), isWeightedRestricted_mul hR hε hh hq0, ?_⟩
  simp only [mul_add, Finset.mul_sum, mul_assoc]

lemma memRelationIdealWithUnit_sum {ι : Type*} (s : Finset ι) {x : ι → MvPowerSeries (Fin F.m ⊕ Fin F.M1) E}
    (hx : ∀ i ∈ s, F.MemRelationIdealWithUnit R ε (x i)) : F.MemRelationIdealWithUnit R ε (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using memRelationIdealWithUnit_zero F
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact memRelationIdealWithUnit_add (hx a (Finset.mem_insert_self _ _)) (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

lemma memRelationIdealWithUnit_X_constRowIndex (i : Fin F.nt) : F.MemRelationIdealWithUnit R ε (X (Sum.inr (F.tIdx i))) := by
  classical
  refine ⟨0, Pi.single i 1, 0, fun _ => isWeightedRestricted_zero, fun k => ?_, isWeightedRestricted_zero, ?_⟩
  · by_cases hk : k = i
    · subst hk; simpa using (isWeightedRestricted_one : IsWeightedRestricted R ε (1 : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E))
    · simpa [Pi.single_apply, hk] using (isWeightedRestricted_zero : IsWeightedRestricted R ε (0 : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E))
  · simp [Pi.single_apply]

lemma memRelationIdealWithUnit_X_zero_sub_one : F.MemRelationIdealWithUnit R ε (X (Sum.inl ⟨0, F.m_pos⟩) - 1) :=
  ⟨0, 0, 1, fun _ => isWeightedRestricted_zero, fun _ => isWeightedRestricted_zero, isWeightedRestricted_one, by simp⟩

variable (F) in
def CongrModIdeal (R ε : ℝ) (A B : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E) : Prop := F.MemRelationIdealWithUnit R ε (A - B)

lemma congrModIdeal_refl (A : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E) : CongrModIdeal F R ε A A := by
  simpa [CongrModIdeal] using memRelationIdealWithUnit_zero F

lemma congrModIdeal_of_eq {A B : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E} (h : A = B) : CongrModIdeal F R ε A B := h ▸ congrModIdeal_refl A

lemma congrModIdeal_trans {A B D : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E} (h : CongrModIdeal F R ε A B) (h' : CongrModIdeal F R ε B D) :
    CongrModIdeal F R ε A D := by
  unfold CongrModIdeal at *; simpa using memRelationIdealWithUnit_add h h'

lemma congrModIdeal_add {A B A' B' : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E} (h : CongrModIdeal F R ε A B) (h' : CongrModIdeal F R ε A' B') :
    CongrModIdeal F R ε (A + A') (B + B') := by
  unfold CongrModIdeal at *
  have := memRelationIdealWithUnit_add h h'
  rwa [show A - B + (A' - B') = A + A' - (B + B') by ring] at this

lemma congrModIdeal_mul (hR : 0 < R) (hε : 0 < ε) {A B A' B' : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E}
    (hA : IsWeightedRestricted R ε A) (hB' : IsWeightedRestricted R ε B') (h : CongrModIdeal F R ε A B) (h' : CongrModIdeal F R ε A' B') :
    CongrModIdeal F R ε (A * A') (B * B') := by
  unfold CongrModIdeal at *
  have := memRelationIdealWithUnit_add (memRelationIdealWithUnit_mul_of_isWeightedRestricted hR hε hA h') (memRelationIdealWithUnit_mul_of_isWeightedRestricted hR hε hB' h)
  rwa [show A * (A' - B') + B' * (A - B) = A * A' - B * B' by ring] at this

lemma congrModIdeal_sum {ι : Type*} (s : Finset ι) {x y : ι → MvPowerSeries (Fin F.m ⊕ Fin F.M1) E}
    (h : ∀ i ∈ s, CongrModIdeal F R ε (x i) (y i)) : CongrModIdeal F R ε (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  unfold CongrModIdeal at *
  rw [← Finset.sum_sub_distrib]; exact memRelationIdealWithUnit_sum s h

lemma congrModIdeal_prod (hR : 0 < R) (hε : 0 < ε) {ι : Type*} (s : Finset ι) {x y : ι → MvPowerSeries (Fin F.m ⊕ Fin F.M1) E}
    (hx : ∀ i ∈ s, IsWeightedRestricted R ε (x i)) (hy : ∀ i ∈ s, IsWeightedRestricted R ε (y i)) (h : ∀ i ∈ s, CongrModIdeal F R ε (x i) (y i)) :
    CongrModIdeal F R ε (∏ i ∈ s, x i) (∏ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact congrModIdeal_refl _
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact congrModIdeal_mul hR hε (hx a (Finset.mem_insert_self _ _))
      (isWeightedRestricted_prod hR hε s fun i hi => hy i (Finset.mem_insert_of_mem hi)) (h a (Finset.mem_insert_self _ _))
      (ih (fun i hi => hx i (Finset.mem_insert_of_mem hi)) (fun i hi => hy i (Finset.mem_insert_of_mem hi))
        fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma congrModIdeal_pow (hR : 0 < R) (hε : 0 < ε) {A B : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E} (hA : IsWeightedRestricted R ε A)
    (hB : IsWeightedRestricted R ε B) (h : CongrModIdeal F R ε A B) (k : ℕ) : CongrModIdeal F R ε (A ^ k) (B ^ k) := by
  have := congrModIdeal_prod hR hε (Finset.range k) (x := fun _ => A) (y := fun _ => B) (fun _ _ => hA) (fun _ _ => hB)
    fun _ _ => h
  simpa using this

lemma isWeightedRestricted_eval₂Hom (hR : 0 < R) (hε : 0 < ε) {K : Type*} [CommSemiring K] {σ : Type*}
    {m M1 : ℕ} (f : K →+* MvPowerSeries (Fin m ⊕ Fin M1) E) (g : σ → MvPowerSeries (Fin m ⊕ Fin M1) E)
    (hf : ∀ c, IsWeightedRestricted R ε (f c)) (hg : ∀ v, IsWeightedRestricted R ε (g v)) (P : MvPolynomial σ K) :
    IsWeightedRestricted R ε (MvPolynomial.eval₂Hom f g P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hf a
  | add P Q hP hQ => rw [map_add]; exact isWeightedRestricted_add hP hQ
  | mul_X P v hP => rw [map_mul, MvPolynomial.eval₂Hom_X']; exact isWeightedRestricted_mul hR hε hP (hg v)

lemma isWeightedRestricted_frameCoordInl {m M1 : ℕ} (l : Fin m) : IsWeightedRestricted R ε (frameCoordInl (E := E) (M1 := M1) l) := by
  unfold frameCoordInl; split_ifs
  · exact isWeightedRestricted_one
  · exact isWeightedRestricted_X _

lemma isWeightedRestricted_frameLinearForms (hR : 0 < R) (hε : 0 < ε) (v : Fin F.m ⊕ Fin F.M1) : IsWeightedRestricted R ε (frameLinearForms F.M F.a v) := by
  have hl : ∀ l : Fin F.m, IsWeightedRestricted R ε (∑ l', C (F.M⁻¹ l l') * frameCoordInl (E := E) (M1 := F.M1) l') := fun l =>
    isWeightedRestricted_sum _ fun l' _ => isWeightedRestricted_mul hR hε (isWeightedRestricted_C _) (isWeightedRestricted_frameCoordInl l')
  rcases v with l | r
  · exact hl l
  · exact isWeightedRestricted_add (isWeightedRestricted_X _) (isWeightedRestricted_sum _ fun l _ => isWeightedRestricted_mul hR hε (isWeightedRestricted_C _) (hl l))

variable (F) in
noncomputable abbrev evalXYHomAnchor : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ →+* MvPowerSeries (Fin F.m ⊕ Fin F.M1) E :=
  MvPolynomial.eval₂Hom F.alT (frameLinearForms F.M F.a)

variable (F) in
noncomputable abbrev evalXYHomConst : MvPolynomial (Fin F.m ⊕ Fin F.M1) E →+* MvPowerSeries (Fin F.m ⊕ Fin F.M1) E :=
  MvPolynomial.eval₂Hom C (frameLinearForms F.M F.a)

lemma isWeightedRestricted_evalXYHomAnchor (hR : 0 < R) (hε : 0 < ε) (hT : ∀ c, IsWeightedRestricted R ε (F.alT c)) (P : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) :
    IsWeightedRestricted R ε (evalXYHomAnchor F P) :=
  isWeightedRestricted_eval₂Hom hR hε _ _ hT (isWeightedRestricted_frameLinearForms hR hε) P

lemma isWeightedRestricted_evalXYHomConst (hR : 0 < R) (hε : 0 < ε) (P : MvPolynomial (Fin F.m ⊕ Fin F.M1) E) : IsWeightedRestricted R ε (evalXYHomConst F P) :=
  isWeightedRestricted_eval₂Hom hR hε _ _ isWeightedRestricted_C (isWeightedRestricted_frameLinearForms hR hε) P

lemma matrix_mul_inv : F.M * F.M⁻¹ = 1 := by
  apply Matrix.mul_nonsing_inv
  rw [Matrix.det_of_isLowerTriangular F.M (fun i j hij => F.tri i j (OrderDual.toDual_lt_toDual.1 hij))]
  exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => (F.diag i).2)

lemma matrix_inv_row_zero_eq_one (l : Fin F.m) : F.M⁻¹ ⟨0, F.m_pos⟩ l = (1 : Matrix (Fin F.m) (Fin F.m) E) ⟨0, F.m_pos⟩ l := by
  have h := congrFun (congrFun (matrix_mul_inv (F := F)) ⟨0, F.m_pos⟩) l
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨0, F.m_pos⟩, F.M00, one_mul] at h
  · exact h
  · intro k _ hk
    rw [F.tri _ _ (by rw [Fin.lt_def]; exact Nat.pos_of_ne_zero fun h => hk (Fin.ext h)), zero_mul]
  · simp

lemma frameLinearForms_inl_zero : frameLinearForms F.M F.a (Sum.inl ⟨0, F.m_pos⟩) = 1 := by
  classical
  simp only [frameLinearForms, Sum.elim_inl]
  rw [Finset.sum_eq_single ⟨0, F.m_pos⟩]
  · rw [matrix_inv_row_zero_eq_one, Matrix.one_apply_eq, map_one, one_mul]; simp [frameCoordInl]
  · intro l _ hl
    rw [matrix_inv_row_zero_eq_one, Matrix.one_apply_ne (Ne.symm hl), map_zero, zero_mul]
  · simp

lemma frameLinearForms_inr (r : Fin F.M1) : frameLinearForms F.M F.a (Sum.inr r) = X (Sum.inr r) + ∑ l, C (F.a r l) * frameLinearForms F.M F.a (Sum.inl l) :=
  rfl

lemma frameLinearForms_constRowIndex (i : Fin F.nt) :
    frameLinearForms F.M F.a (Sum.inr (F.tIdx i)) = X (Sum.inr (F.tIdx i)) + C (F.a (F.tIdx i) ⟨0, F.m_pos⟩) := by
  rw [frameLinearForms_inr, Finset.sum_eq_single ⟨0, F.m_pos⟩, frameLinearForms_inl_zero, mul_one]
  · intro l _ hl
    rw [F.t_row i l (fun h => hl (Fin.ext h)), map_zero, zero_mul]
  · simp

lemma sum_matrix_mul_frameLinearForms (l : Fin F.m) : ∑ l', C (F.M l l') * frameLinearForms F.M F.a (Sum.inl l') = frameCoordInl (E := E) (M1 := F.M1) l := by
  classical
  simp only [frameLinearForms, Sum.elim_inl, Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← map_sum, ← Matrix.mul_apply, matrix_mul_inv, Matrix.one_apply]
  rw [Finset.sum_eq_single l]
  · simp
  · intro b _ hb; rw [if_neg (Ne.symm hb), map_zero, zero_mul]
  · simp

end

section
variable {p : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E] {κ : Type u} [Field κ] {F : FrobeniusFiniteFrame p E κ} {R ε : ℝ}

variable (F) in
def HasPowerDecomposition (R ε : ℝ) (G : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (e : ι → E) (J : ι → Fin F.mτ → Fin p) (H : ι → MvPowerSeries (Fin F.m ⊕ Fin F.M1) E),
    (∀ k, IsWeightedRestricted R ε (H k)) ∧ CongrModIdeal F R ε G (∑ k, C (e k) * (∏ b, F.extraPBasisSeries b ^ (J k b : ℕ)) * H k ^ p)

lemma hasPowerDecomposition_zero : HasPowerDecomposition F R ε 0 :=
  ⟨Empty, inferInstance, Empty.elim, Empty.elim, Empty.elim, fun k => k.elim, by simpa using congrModIdeal_refl _⟩

lemma hasPowerDecomposition_add {G G' : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E} (h : HasPowerDecomposition F R ε G) (h' : HasPowerDecomposition F R ε G') :
    HasPowerDecomposition F R ε (G + G') := by
  obtain ⟨ι, hι, e, J, H, hH, hc⟩ := h
  obtain ⟨ι', hι', e', J', H', hH', hc'⟩ := h'
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim e e', Sum.elim J J', Sum.elim H H',
    fun k => by rcases k with k | k; exacts [hH k, hH' k], ?_⟩
  rw [Fintype.sum_sum_type]
  exact congrModIdeal_add hc hc'

lemma hasPowerDecomposition_C_mul (hR : 0 < R) (hε : 0 < ε) (c : E) {G : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E} (h : HasPowerDecomposition F R ε G) :
    HasPowerDecomposition F R ε (C c * G) := by
  obtain ⟨ι, hι, e, J, H, hH, hc⟩ := h
  refine ⟨ι, hι, fun k => c * e k, J, H, hH, ?_⟩
  have := memRelationIdealWithUnit_mul_of_isWeightedRestricted hR hε (isWeightedRestricted_C c) hc
  unfold CongrModIdeal
  convert this using 1
  simp only [Finset.mul_sum, map_mul, mul_sub, mul_assoc]

lemma hasPowerDecomposition_of_congrModIdeal {G G' : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E} (hc : CongrModIdeal F R ε G G') (h : HasPowerDecomposition F R ε G') :
    HasPowerDecomposition F R ε G := by
  obtain ⟨ι, hι, e, J, H, hH, hc'⟩ := h
  exact ⟨ι, hι, e, J, H, hH, congrModIdeal_trans hc hc'⟩

lemma hasPowerDecomposition_sum {ι : Type*} (s : Finset ι) {x : ι → MvPowerSeries (Fin F.m ⊕ Fin F.M1) E}
    (hx : ∀ i ∈ s, HasPowerDecomposition F R ε (x i)) : HasPowerDecomposition F R ε (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (hasPowerDecomposition_zero : HasPowerDecomposition F R ε 0)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasPowerDecomposition_add (hx a (Finset.mem_insert_self _ _)) (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

lemma evalXYHomAnchor_X (v : Fin F.m ⊕ Fin F.M1) : evalXYHomAnchor F (MvPolynomial.X v) = frameLinearForms F.M F.a v := MvPolynomial.eval₂Hom_X' _ _ _

lemma evalXYHomConst_X (v : Fin F.m ⊕ Fin F.M1) : evalXYHomConst F (MvPolynomial.X v) = frameLinearForms F.M F.a v := MvPolynomial.eval₂Hom_X' _ _ _

lemma evalXYHomConst_C (c : E) : evalXYHomConst F (MvPolynomial.C c) = C c := MvPolynomial.eval₂Hom_C _ _ _

lemma hasPowerDecomposition_evalXYHomAnchor (hR : 0 < R) (hε : 0 < ε) (hT : ∀ c, IsWeightedRestricted R ε (F.alT c)) (P : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) :
    HasPowerDecomposition F R ε (evalXYHomAnchor F P) := by
  classical
  obtain ⟨c, hc⟩ := F.pbA P
  obtain ⟨w, hw⟩ := Ideal.mem_span_range_iff_exists_fun.1 hc
  have hφ := congrArg (evalXYHomAnchor F) hw
  simp only [map_sum, map_mul, map_sub, map_prod, map_pow, evalXYHomAnchor_X] at hφ
  have hxi : ∀ b, evalXYHomAnchor F (F.Tpol b) = F.extraPBasisSeries b := fun b => rfl
  have hFY : ∀ i, evalXYHomAnchor F (F.f i) = F.relationSeries i := fun i => rfl
  simp only [hxi, hFY] at hφ
  set α : (Fin F.nt → Fin p) → E := fun I => ∏ i, F.a (F.tIdx i) ⟨0, F.m_pos⟩ ^ (I i : ℕ) with hα
  refine ⟨(Fin F.nt → Fin p) × (Fin F.mτ → Fin p), inferInstance, fun k => α k.1, fun k => k.2,
    fun k => evalXYHomAnchor F (c k.1 k.2), fun k => isWeightedRestricted_evalXYHomAnchor hR hε hT _, ?_⟩
  have h1 : CongrModIdeal F R ε (evalXYHomAnchor F P) (∑ I, ∑ J, (∏ i, frameLinearForms F.M F.a (Sum.inr (F.tIdx i)) ^ (I i : ℕ)) *
      ((∏ b, F.extraPBasisSeries b ^ (J b : ℕ)) * evalXYHomAnchor F (c I J) ^ p)) := by
    refine ⟨fun i => evalXYHomAnchor F (w i), 0, 0, fun i => isWeightedRestricted_evalXYHomAnchor hR hε hT _, fun _ => isWeightedRestricted_zero, isWeightedRestricted_zero, ?_⟩
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    rw [hφ]
    simp only [mul_assoc]
  refine congrModIdeal_trans h1 ?_
  rw [Fintype.sum_prod_type]
  refine congrModIdeal_sum _ fun I _ => congrModIdeal_sum _ fun J _ => ?_
  have hprod : CongrModIdeal F R ε (∏ i, frameLinearForms F.M F.a (Sum.inr (F.tIdx i)) ^ (I i : ℕ)) (C (α I)) := by
    rw [hα, map_prod]
    simp only [map_pow]
    refine congrModIdeal_prod hR hε _ (fun i _ => isWeightedRestricted_pow hR hε (isWeightedRestricted_frameLinearForms hR hε _) _) (fun i _ => isWeightedRestricted_pow hR hε (isWeightedRestricted_C _) _)
      fun i _ => congrModIdeal_pow hR hε (isWeightedRestricted_frameLinearForms hR hε _) (isWeightedRestricted_C _) ?_ _
    unfold CongrModIdeal
    rw [frameLinearForms_constRowIndex, add_sub_cancel_right]
    exact memRelationIdealWithUnit_X_constRowIndex i
  have hrest : IsWeightedRestricted R ε ((∏ b, F.extraPBasisSeries b ^ (J b : ℕ)) * evalXYHomAnchor F (c I J) ^ p) :=
    isWeightedRestricted_mul hR hε (isWeightedRestricted_prod hR hε _ fun b _ => isWeightedRestricted_pow hR hε (isWeightedRestricted_evalXYHomAnchor hR hε hT _) _)
      (isWeightedRestricted_pow hR hε (isWeightedRestricted_evalXYHomAnchor hR hε hT _) _)
  have := congrModIdeal_mul hR hε (isWeightedRestricted_prod hR hε _ fun i _ => isWeightedRestricted_pow hR hε (isWeightedRestricted_frameLinearForms hR hε _) _) hrest hprod (congrModIdeal_refl _)
  simpa only [mul_assoc] using this

lemma hasPowerDecomposition_evalXYHomConst (hR : 0 < R) (hε : 0 < ε) (hT : ∀ c, IsWeightedRestricted R ε (F.alT c)) (Q : MvPolynomial (Fin F.m ⊕ Fin F.M1) E) :
    HasPowerDecomposition F R ε (evalXYHomConst F Q) := by
  classical
  rw [MvPolynomial.as_sum Q, map_sum]
  refine hasPowerDecomposition_sum _ fun N _ => ?_
  have : evalXYHomConst F (MvPolynomial.monomial N (MvPolynomial.coeff N Q)) =
      C (MvPolynomial.coeff N Q) * evalXYHomAnchor F (MvPolynomial.monomial N 1) := by
    simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, map_one, one_mul]
  rw [this]
  exact hasPowerDecomposition_C_mul hR hε _ (hasPowerDecomposition_evalXYHomAnchor hR hε hT _)

lemma exists_congrModIdeal_X_evalXYHomConst (v : Fin F.m ⊕ Fin F.M1) : ∃ Q, CongrModIdeal F R ε (X v) (evalXYHomConst F Q) := by
  classical
  rcases v with l | r
  · by_cases hl : (l : ℕ) = 0
    · refine ⟨1, ?_⟩
      have : l = ⟨0, F.m_pos⟩ := Fin.ext hl
      subst this
      unfold CongrModIdeal; rw [map_one]; exact memRelationIdealWithUnit_X_zero_sub_one
    · refine ⟨∑ l', MvPolynomial.C (F.M l l') * MvPolynomial.X (Sum.inl l'), congrModIdeal_of_eq ?_⟩
      simp only [map_sum, map_mul, evalXYHomConst_C, evalXYHomConst_X]
      rw [sum_matrix_mul_frameLinearForms]; simp [frameCoordInl, hl]
  · refine ⟨MvPolynomial.X (Sum.inr r) - ∑ l, MvPolynomial.C (F.a r l) * MvPolynomial.X (Sum.inl l), congrModIdeal_of_eq ?_⟩
    simp only [map_sub, map_sum, map_mul, evalXYHomConst_C, evalXYHomConst_X]
    rw [frameLinearForms_inr, add_sub_cancel_right]

lemma exists_congrModIdeal_monomial_evalXYHomConst (hR : 0 < R) (hε : 0 < ε) (d : Fin F.m ⊕ Fin F.M1 →₀ ℕ) :
    ∃ Q, CongrModIdeal F R ε (MvPowerSeries.monomial d (1 : E)) (evalXYHomConst F Q) := by
  classical
  induction d using Finsupp.induction with
  | zero => exact ⟨1, congrModIdeal_of_eq (by rw [monomial_zero_eq_C, map_one, map_one])⟩
  | single_add a b f ha hb ih =>
    obtain ⟨Q, hQ⟩ := ih
    obtain ⟨Qa, hQa⟩ := exists_congrModIdeal_X_evalXYHomConst (R := R) (ε := ε) (F := F) a
    refine ⟨Qa ^ b * Q, ?_⟩
    rw [← mul_one (1 : E), ← monomial_mul_monomial, ← X_pow_eq, map_mul, map_pow]
    exact congrModIdeal_mul hR hε (isWeightedRestricted_pow hR hε (isWeightedRestricted_X _) _) (isWeightedRestricted_evalXYHomConst hR hε _)
      (congrModIdeal_pow hR hε (isWeightedRestricted_X _) (isWeightedRestricted_evalXYHomConst hR hε _) hQa _) hQ

lemma hasPowerDecomposition_monomial (hR : 0 < R) (hε : 0 < ε) (hT : ∀ c, IsWeightedRestricted R ε (F.alT c)) (d : Fin F.m ⊕ Fin F.M1 →₀ ℕ) :
    HasPowerDecomposition F R ε (MvPowerSeries.monomial d (1 : E)) := by
  obtain ⟨Q, hQ⟩ := exists_congrModIdeal_monomial_evalXYHomConst (F := F) hR hε d
  exact hasPowerDecomposition_of_congrModIdeal hQ (hasPowerDecomposition_evalXYHomConst hR hε hT Q)

end

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {p : ℕ} [hp : Fact p.Prime]
  {E : Type u} [NormedField E] [IsUltrametricDist E] [CharP E p] {j : ℕ} {u : Fin j → E}

noncomputable def finToFinsupp (S : σ → Fin p) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun v => (S v : ℕ))

lemma digitAddPMul_eq (S : σ → Fin p) (N : σ →₀ ℕ) : digitAddPMul S N = finToFinsupp S + p • N := by
  ext v; simp [digitAddPMul_apply, finToFinsupp]

lemma eq_sum_pBasisCoeffSeries_pow (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (G : MvPowerSeries σ E) :
    G = ∑ S : σ → Fin p, ∑ I0, C (evalMonomial u I0) * (MvPowerSeries.monomial (finToFinsupp S) 1 * pBasisCoeffSeries hu G I0 S ^ p) := by
  have : ExpChar E p := ExpChar.prime hp.out
  have hp0 : p ≠ 0 := hp.out.ne_zero
  ext n
  simp only [map_sum, coeff_C_mul, coeff_monomial_mul, one_mul]
  rw [Finset.sum_eq_single (modMultiIndex n)]
  · have hle : finToFinsupp (modMultiIndex (p := p) n) ≤ n := fun v => by simp [finToFinsupp, modMultiIndex, Nat.mod_le]
    have hsub : n - finToFinsupp (modMultiIndex (p := p) n) = p • divMultiIndex p n := by
      ext v
      have := Nat.mod_add_div (n v) p
      simp [finToFinsupp, modMultiIndex, divMultiIndex]
      omega
    conv_lhs => rw [eq_sum_mul_pBasisCoords_pow hu (coeff n G)]
    refine Finset.sum_congr rfl fun I0 _ => ?_
    rw [if_pos hle, hsub, ← map_frobenius_expand p hp0 (f := pBasisCoeffSeries hu G I0 (modMultiIndex n)), coeff_map,
      coeff_expand_smul, coeff_pBasisCoeffSeries, digitAddPMul_modMultiIndex_divMultiIndex, frobenius_def]
  · intro S _ hS
    apply Finset.sum_eq_zero
    intro I0 _
    split_ifs with hle
    · obtain ⟨v, hv⟩ : ∃ v, S v ≠ modMultiIndex n v := by
        by_contra h; push Not at h; exact hS (funext h)
      rw [← map_frobenius_expand p hp0 (f := pBasisCoeffSeries hu G I0 S), coeff_map,
        coeff_expand_of_not_dvd p hp0 _ (i := v), map_zero, mul_zero]
      intro hd
      apply hv
      have hlev : (S v : ℕ) ≤ n v := by simpa [finToFinsupp] using hle v
      have hsv : (n - finToFinsupp S) v = n v - S v := by simp [finToFinsupp]
      rw [hsv] at hd
      have hm : (S v : ℕ) % p = n v % p := (Nat.modEq_iff_dvd' hlev).2 hd
      apply Fin.ext
      simp only [modMultiIndex]
      rw [← hm, Nat.mod_eq_of_lt (S v).2]
    · exact mul_zero _
  · intro h; exact absurd (Finset.mem_univ _) h

end

lemma sum_pthPower_components_rearrange {T : Type*} [CommRing T] (p : ℕ) [ExpChar T p] (hp0 : p ≠ 0) {A B L : Type*} [Fintype A] [Fintype B]
    [Fintype L] [DecidableEq L] {ι : A → Type*} [∀ a, Fintype (ι a)] (mI : B → T) (x : ∀ a, ι a → T) (ξ : L → T)
    (Jf : ∀ a, ι a → L) (Hp : ∀ a, ι a → T) (bt : A → B → T) (al : ∀ a, B → ι a → B → T)
    (hal : ∀ a I0 k, mI I0 * x a k = ∑ I', mI I' * al a I0 k I' ^ p) :
    ∑ a, ∑ I0, mI I0 * ((∑ k, x a k * ξ (Jf a k) * Hp a k ^ p) * bt a I0 ^ p) =
      ∑ I', ∑ J0, mI I' * ξ J0 *
        (∑ a, ∑ I0, ∑ k, if Jf a k = J0 then al a I0 k I' * (bt a I0 * Hp a k) else 0) ^ p := by
  have lhs : ∀ a I0, mI I0 * ((∑ k, x a k * ξ (Jf a k) * Hp a k ^ p) * bt a I0 ^ p) =
      ∑ k, ∑ I', mI I' * ξ (Jf a k) * (al a I0 k I' * (bt a I0 * Hp a k)) ^ p := by
    intro a I0
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    calc mI I0 * (x a k * ξ (Jf a k) * Hp a k ^ p * bt a I0 ^ p)
        = (mI I0 * x a k) * (ξ (Jf a k) * (bt a I0 * Hp a k) ^ p) := by ring
      _ = _ := by
        rw [hal a I0 k, Finset.sum_mul]
        refine Finset.sum_congr rfl fun I' _ => by ring
  have rhs : ∀ I', ∑ J0, mI I' * ξ J0 *
      (∑ a, ∑ I0, ∑ k, if Jf a k = J0 then al a I0 k I' * (bt a I0 * Hp a k) else 0) ^ p
      = ∑ a, ∑ I0, ∑ k, mI I' * ξ (Jf a k) * (al a I0 k I' * (bt a I0 * Hp a k)) ^ p := by
    intro I'
    simp_rw [sum_pow_char, ite_pow, zero_pow hp0, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I0 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp_rw [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq]
    simp
  simp_rw [lhs, rhs]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I0 _ => ?_
  rw [Finset.sum_comm]

section
variable {p : ℕ} [hp : Fact p.Prime] {E : Type u} [NormedField E] [IsUltrametricDist E] [CharP E p]
  {κ : Type u} [Field κ] (F : FrobeniusFiniteFrame p E κ) {R ε : ℝ}

lemma weightedGaussNorm_nonneg (hR : 0 < R) (hε : 0 < ε) {f : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E} (hf : IsWeightedRestricted R ε f) :
    0 ≤ weightedGaussNorm R ε f :=
  le_trans (mul_nonneg (norm_nonneg _) (weight_pos hR hε 0).le) (le_weightedGaussNorm hf 0)

lemma pow_le_weight_finToFinsupp (hR : 1 ≤ R) (hε : 0 < ε) (hε1 : ε < 1) (S : Fin F.m ⊕ Fin F.M1 → Fin p) :
    ε ^ (p * Fintype.card (Fin F.m ⊕ Fin F.M1)) ≤ weight R ε (finToFinsupp S) := by
  unfold weight
  have hb : ((finToFinsupp S).sum fun i n => Sum.elim (fun _ => 0) (fun _ => n) i) ≤ p * Fintype.card (Fin F.m ⊕ Fin F.M1) := by
    rw [Finsupp.sum_fintype _ _ (fun i => by cases i <;> rfl)]
    calc ∑ i, Sum.elim (fun _ => 0) (fun _ => finToFinsupp S i) i ≤ ∑ _i : Fin F.m ⊕ Fin F.M1, p :=
          Finset.sum_le_sum fun i _ => by
            have : finToFinsupp S i < p := by simp [finToFinsupp]
            cases i <;> simp <;> omega
      _ = p * Fintype.card (Fin F.m ⊕ Fin F.M1) := by simp [mul_comm]
  calc ε ^ (p * Fintype.card (Fin F.m ⊕ Fin F.M1)) ≤ 1 * ε ^ ((finToFinsupp S).sum fun i n => Sum.elim (fun _ => 0) (fun _ => n) i) := by
        rw [one_mul]; exact pow_le_pow_of_le_one hε.le hε1.le hb
    _ ≤ _ := mul_le_mul_of_nonneg_right (one_le_pow₀ hR) (by positivity)

lemma norm_coeff_pBasisCoeffSeries_mul_weight_pow_le (hR : 1 ≤ R) (hε : 0 < ε) (hε1 : ε < 1) (G : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E)
    (S : Fin F.m ⊕ Fin F.M1 → Fin p) (I0 : Fin F.j → Fin p) (N : Fin F.m ⊕ Fin F.M1 →₀ ℕ) :
    (‖coeff N (pBasisCoeffSeries F.opb G I0 S)‖ * weight R ε N) ^ p * ε ^ (p * Fintype.card (Fin F.m ⊕ Fin F.M1)) ≤
      ‖coeff (digitAddPMul S N) G‖ * weight R ε (digitAddPMul S N) := by
  have hR0 : 0 < R := by linarith
  have hw := weight_pos hR0 hε N
  rw [digitAddPMul_eq, weight_add, weight_smul, coeff_pBasisCoeffSeries, ← digitAddPMul_eq, mul_pow]
  have h1 := norm_pBasisCoords_pow_le F.opb (coeff (digitAddPMul S N) G) I0
  have h2 := pow_le_weight_finToFinsupp F hR hε hε1 S
  have hwp : 0 ≤ weight R ε N ^ p := by positivity
  calc ‖pBasisCoords F.opb (coeff (digitAddPMul S N) G) I0‖ ^ p * weight R ε N ^ p * ε ^ (p * Fintype.card (Fin F.m ⊕ Fin F.M1))
      ≤ ‖coeff (digitAddPMul S N) G‖ * weight R ε N ^ p * weight R ε (finToFinsupp S) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right h1 hwp) h2 (by positivity) (by positivity)
    _ = _ := by ring

lemma isWeightedRestricted_pBasisCoeffSeries (hR : 1 ≤ R) (hε : 0 < ε) (hε1 : ε < 1) {G : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E}
    (hG : IsWeightedRestricted R ε G) (S : Fin F.m ⊕ Fin F.M1 → Fin p) (I0 : Fin F.j → Fin p) : IsWeightedRestricted R ε (pBasisCoeffSeries F.opb G I0 S) := by
  rw [isWeightedRestricted_iff] at hG ⊢
  intro δ hδ
  refine ((hG (δ ^ p * ε ^ (p * Fintype.card (Fin F.m ⊕ Fin F.M1))) (by positivity)).preimage
    (digitAddPMul_injective S).injOn).subset fun N hN => ?_
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hN ⊢
  refine le_trans ?_ (norm_coeff_pBasisCoeffSeries_mul_weight_pow_le F hR hε hε1 G S I0 N)
  gcongr

lemma weightedBounded_pBasisCoeffSeries (hR : 1 ≤ R) (hε : 0 < ε) (hε1 : ε < 1) {G : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E}
    (hG : IsWeightedRestricted R ε G) (S : Fin F.m ⊕ Fin F.M1 → Fin p) (I0 : Fin F.j → Fin p) :
    WeightedBounded R ε (((ε ^ (p * Fintype.card (Fin F.m ⊕ Fin F.M1)))⁻¹ * weightedGaussNorm R ε G) ^ ((p : ℝ)⁻¹)) (pBasisCoeffSeries F.opb G I0 S) := by
  intro N
  have hR0 : 0 < R := by linarith
  have hμ0 : 0 < ε ^ (p * Fintype.card (Fin F.m ⊕ Fin F.M1)) := by positivity
  have h0 : 0 ≤ ‖coeff N (pBasisCoeffSeries F.opb G I0 S)‖ * weight R ε N := mul_nonneg (norm_nonneg _) (weight_pos hR0 hε N).le
  have hx : 0 ≤ (ε ^ (p * Fintype.card (Fin F.m ⊕ Fin F.M1)))⁻¹ * weightedGaussNorm R ε G :=
    mul_nonneg (inv_nonneg.2 hμ0.le) (weightedGaussNorm_nonneg F hR0 hε hG)
  rw [← pow_le_pow_iff_left₀ h0 (Real.rpow_nonneg hx _) hp.out.ne_zero, Real.rpow_inv_natCast_pow hx hp.out.ne_zero,
    le_inv_mul_iff₀ hμ0]
  have h1 := norm_coeff_pBasisCoeffSeries_mul_weight_pow_le F hR hε hε1 G S I0 N
  have h2 := le_weightedGaussNorm hG (digitAddPMul S N)
  rw [mul_comm]
  exact h1.trans h2

theorem exists_pthPower_decomposition_memRelationIdealWithUnit (hR : 1 ≤ R) (hε : 0 < ε) (hε1 : ε < 1) (hρ : F.ρ * R < 1) :
    ∃ C₁ : ℝ, ∀ G, IsWeightedRestricted R ε G → ∃ g : (Fin F.j → Fin p) → (Fin F.mτ → Fin p) → MvPowerSeries (Fin F.m ⊕ Fin F.M1) E,
      (∀ I J, IsWeightedRestricted R ε (g I J) ∧ weightedGaussNorm R ε (g I J) ^ p ≤ C₁ * weightedGaussNorm R ε G) ∧
      F.MemRelationIdealWithUnit R ε (G - ∑ I, ∑ J, C (∏ s, F.u s ^ (I s : ℕ)) * (∏ b, F.extraPBasisSeries b ^ (J b : ℕ)) * g I J ^ p) := by
  classical
  have hR0 : 0 < R := by linarith
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hT : ∀ c, IsWeightedRestricted R ε (F.alT c) := F.alT_in R ε hR hε.le hε1 hρ
  have hpre := fun S : (Fin F.m ⊕ Fin F.M1) → Fin p => hasPowerDecomposition_monomial (F := F) hR0 hε hT (finToFinsupp S)
  choose ι hι e J H hH hc using hpre
  set μ : ℝ := ε ^ (p * Fintype.card (Fin F.m ⊕ Fin F.M1)) with hμ
  have hμ0 : 0 < μ := by positivity
  set Λ : ℝ := ∑ S, ∑ I0 : Fin F.j → Fin p, ∑ k, ∑ I', ‖pBasisCoords F.opb (evalMonomial F.u I0 * e S k) I'‖ * weightedGaussNorm R ε (H S k)
    with hΛdef
  have nn : ∀ (S : Fin F.m ⊕ Fin F.M1 → Fin p) (I0 : Fin F.j → Fin p) (k : ι S) (I' : Fin F.j → Fin p), 0 ≤ ‖pBasisCoords F.opb (evalMonomial F.u I0 * e S k) I'‖ * weightedGaussNorm R ε (H S k) :=
    fun S I0 k I' => mul_nonneg (norm_nonneg _) (weightedGaussNorm_nonneg F hR0 hε (hH S k))
  have hΛ0 : 0 ≤ Λ := Finset.sum_nonneg fun S _ => Finset.sum_nonneg fun I0 _ => Finset.sum_nonneg fun k _ =>
    Finset.sum_nonneg fun I' _ => nn S I0 k I'
  have hΛ : ∀ (S : Fin F.m ⊕ Fin F.M1 → Fin p) (I0 : Fin F.j → Fin p) (k : ι S) (I' : Fin F.j → Fin p), ‖pBasisCoords F.opb (evalMonomial F.u I0 * e S k) I'‖ * weightedGaussNorm R ε (H S k) ≤ Λ := by
    intro S I0 k I'
    calc _ ≤ ∑ I'', ‖pBasisCoords F.opb (evalMonomial F.u I0 * e S k) I''‖ * weightedGaussNorm R ε (H S k) :=
          Finset.single_le_sum (fun i _ => nn S I0 k i) (Finset.mem_univ I')
      _ ≤ ∑ k', ∑ I'', ‖pBasisCoords F.opb (evalMonomial F.u I0 * e S k') I''‖ * weightedGaussNorm R ε (H S k') :=
          Finset.single_le_sum (f := fun k' => ∑ I'', ‖pBasisCoords F.opb (evalMonomial F.u I0 * e S k') I''‖ * weightedGaussNorm R ε (H S k'))
            (fun i _ => Finset.sum_nonneg fun _ _ => nn _ _ _ _) (Finset.mem_univ k)
      _ ≤ ∑ I0', ∑ k', ∑ I'', ‖pBasisCoords F.opb (evalMonomial F.u I0' * e S k') I''‖ * weightedGaussNorm R ε (H S k') :=
          Finset.single_le_sum
            (f := fun I0' => ∑ k', ∑ I'', ‖pBasisCoords F.opb (evalMonomial F.u I0' * e S k') I''‖ * weightedGaussNorm R ε (H S k'))
            (fun i _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => nn _ _ _ _) (Finset.mem_univ I0)
      _ ≤ Λ :=
          Finset.single_le_sum
            (f := fun S' => ∑ I0', ∑ k', ∑ I'', ‖pBasisCoords F.opb (evalMonomial F.u I0' * e S' k') I''‖ * weightedGaussNorm R ε (H S' k'))
            (fun i _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
              nn _ _ _ _) (Finset.mem_univ S)
  refine ⟨Λ ^ p * μ⁻¹, fun G hG => ?_⟩
  set b : ℝ := (μ⁻¹ * weightedGaussNorm R ε G) ^ ((p : ℝ)⁻¹) with hbdef
  have hx : 0 ≤ μ⁻¹ * weightedGaussNorm R ε G := mul_nonneg (inv_nonneg.2 hμ0.le) (weightedGaussNorm_nonneg F hR0 hε hG)
  have hb0 : 0 ≤ b := Real.rpow_nonneg hx _
  let g : (Fin F.j → Fin p) → (Fin F.mτ → Fin p) → MvPowerSeries (Fin F.m ⊕ Fin F.M1) E := fun I' J0 =>
    ∑ S, ∑ I0, ∑ k, if J S k = J0 then C (pBasisCoords F.opb (evalMonomial F.u I0 * e S k) I') * (pBasisCoeffSeries F.opb G I0 S * H S k) else 0
  have hgT : ∀ I' J0, IsWeightedRestricted R ε (g I' J0) := by
    intro I' J0
    refine isWeightedRestricted_sum _ fun S _ => isWeightedRestricted_sum _ fun I0 _ => isWeightedRestricted_sum _ fun k _ => ?_
    split_ifs
    · exact isWeightedRestricted_mul hR0 hε (isWeightedRestricted_C _) (isWeightedRestricted_mul hR0 hε (isWeightedRestricted_pBasisCoeffSeries F hR hε hε1 hG S I0) (hH S k))
    · exact isWeightedRestricted_zero
  have hgB : ∀ I' J0, WeightedBounded R ε (Λ * b) (g I' J0) := by
    intro I' J0
    refine weightedBounded_sum _ hR0 hε (mul_nonneg hΛ0 hb0) fun S _ => weightedBounded_sum _ hR0 hε (mul_nonneg hΛ0 hb0) fun I0 _ =>
      weightedBounded_sum _ hR0 hε (mul_nonneg hΛ0 hb0) fun k _ => ?_
    split_ifs
    · refine weightedBounded_mono (weightedBounded_C_mul _ (weightedBounded_mul hR0 hε hb0 (weightedGaussNorm_nonneg F hR0 hε (hH S k)) (weightedBounded_pBasisCoeffSeries F hR hε hε1 hG S I0)
        (weightedBounded_weightedGaussNorm (hH S k)))) ?_
      calc ‖pBasisCoords F.opb (evalMonomial F.u I0 * e S k) I'‖ * (b * weightedGaussNorm R ε (H S k))
          = (‖pBasisCoords F.opb (evalMonomial F.u I0 * e S k) I'‖ * weightedGaussNorm R ε (H S k)) * b := by ring
        _ ≤ Λ * b := mul_le_mul_of_nonneg_right (hΛ S I0 k I') hb0
    · exact weightedBounded_zero (mul_nonneg hΛ0 hb0)
  refine ⟨g, fun I' J0 => ⟨hgT I' J0, ?_⟩, ?_⟩
  · have h1 : weightedGaussNorm R ε (g I' J0) ≤ Λ * b := weightedGaussNorm_le_of_weightedBounded (hgB I' J0)
    calc weightedGaussNorm R ε (g I' J0) ^ p ≤ (Λ * b) ^ p := pow_le_pow_left₀ (weightedGaussNorm_nonneg F hR0 hε (hgT I' J0)) h1 p
      _ = Λ ^ p * μ⁻¹ * weightedGaussNorm R ε G := by
          rw [mul_pow, hbdef, Real.rpow_inv_natCast_pow hx hp0]; ring
  · have : CharP (MvPowerSeries (Fin F.m ⊕ Fin F.M1) E) p := charP_of_injective_ringHom C_injective p
    have : ExpChar (MvPowerSeries (Fin F.m ⊕ Fin F.M1) E) p := ExpChar.prime hp.out
    have hsplit := eq_sum_pBasisCoeffSeries_pow F.opb G
    have h1 : CongrModIdeal F R ε (∑ S : Fin F.m ⊕ Fin F.M1 → Fin p, ∑ I0, C (evalMonomial F.u I0) *
        (MvPowerSeries.monomial (finToFinsupp S) 1 * pBasisCoeffSeries F.opb G I0 S ^ p))
        (∑ S : Fin F.m ⊕ Fin F.M1 → Fin p, ∑ I0, C (evalMonomial F.u I0) *
        ((∑ k, C (e S k) * (∏ b, F.extraPBasisSeries b ^ (J S k b : ℕ)) * H S k ^ p) * pBasisCoeffSeries F.opb G I0 S ^ p)) := by
      refine congrModIdeal_sum _ fun S _ => congrModIdeal_sum _ fun I0 _ => ?_
      have hbp : IsWeightedRestricted R ε (pBasisCoeffSeries F.opb G I0 S ^ p) := isWeightedRestricted_pow hR0 hε (isWeightedRestricted_pBasisCoeffSeries F hR hε hε1 hG S I0) p
      refine congrModIdeal_mul hR0 hε (isWeightedRestricted_C _) (isWeightedRestricted_mul hR0 hε ?_ hbp) (congrModIdeal_refl _)
        (congrModIdeal_mul hR0 hε (isWeightedRestricted_monomial _ _) hbp (hc S) (congrModIdeal_refl _))
      exact isWeightedRestricted_sum _ fun k _ => isWeightedRestricted_mul hR0 hε (isWeightedRestricted_mul hR0 hε (isWeightedRestricted_C _)
        (isWeightedRestricted_prod hR0 hε _ fun b _ => isWeightedRestricted_pow hR0 hε (isWeightedRestricted_evalXYHomAnchor hR0 hε hT _) _)) (isWeightedRestricted_pow hR0 hε (hH S k) p)
    rw [← hsplit] at h1
    have hal : ∀ (S : Fin F.m ⊕ Fin F.M1 → Fin p) (I0 : Fin F.j → Fin p) (k : ι S),
        (C (evalMonomial F.u I0) : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E) * C (e S k) =
          ∑ I', C (evalMonomial F.u I') * C (pBasisCoords F.opb (evalMonomial F.u I0 * e S k) I') ^ p := by
      intro S I0 k
      conv_lhs => rw [← map_mul, eq_sum_mul_pBasisCoords_pow F.opb (evalMonomial F.u I0 * e S k)]
      rw [map_sum]
      simp only [map_mul, map_pow]
    rw [sum_pthPower_components_rearrange p hp0 (fun I => (C (evalMonomial F.u I) : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E)) (fun S k => C (e S k))
      (fun J0 => ∏ b, F.extraPBasisSeries b ^ (J0 b : ℕ)) J H (fun S I0 => pBasisCoeffSeries F.opb G I0 S)
      (fun S I0 k I' => C (pBasisCoords F.opb (evalMonomial F.u I0 * e S k) I')) hal] at h1
    exact h1

end

end WeightedRelationIdeal

open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.WeightedRelationIdeal in
theorem existsPthPowerComponentsModRelationsAndUnit (p : ℕ) : ExistsPthPowerComponentsModRelationsAndUnit p := by
  intro E _ _ _ _ κ _ F R ε hR hε hε1 hρ
  have hp : p.Prime := by
    rcases CharP.char_is_prime_or_zero E p with h | h
    · exact h
    · exfalso
      obtain ⟨y, -, hy⟩ := F.perf 0 F.P.zero_mem
      rw [h, pow_zero] at hy
      exact one_ne_zero hy
  haveI : Fact p.Prime := ⟨hp⟩
  exact exists_pthPower_decomposition_memRelationIdealWithUnit F hR hε hε1 hρ

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

import Desingularization.LogResolution.UniformizationStates.FrameMatrices
import Desingularization.LogResolution.PurelyInseparableApproximation.DeckTransformation
import Desingularization.LogResolution.AdditivePolynomials.SeriesEvaluationMultiplicative
import Desingularization.LogResolution.AdditivePolynomials.RestrictedSeriesApprox
import Desingularization.LogResolution.FFiniteResolution.PBasis.FormallySmoothOfPBasis
open scoped NNReal
open MvPowerSeries Filter Topology

universe u
namespace Desingularization.LogResolution.AnalyticFrames.WoundSpanEvaluation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ThickLocalUniformization

noncomputable def evalMap {E Pf : Type u} [NormedField E] [NormedField Pf] {m : ℕ} (ι : E →+* Pf) (x : Fin m → Pf)
    (G : MvPowerSeries (Fin m) E) : Pf := Desingularization.NonarchimedeanAnalysis.evalTsum x (MvPowerSeries.map ι G)

noncomputable def evalTsum {σ : Type} {H : Type u} [NormedCommRing H] (a : σ → H) (f : MvPowerSeries σ H) : H :=
  ∑' I : σ →₀ ℕ, MvPowerSeries.coeff I f * I.prod fun m e => a m ^ e

namespace WeightedEvaluation.WeightedSpace

section
variable {σ : Type} {H : Type u} [NormedCommRing H] [IsUltrametricDist H]

noncomputable def evalTerm (a : σ → H) (f : MvPowerSeries σ H) (I : σ →₀ ℕ) : H :=
  MvPowerSeries.coeff I f * I.prod fun m e => a m ^ e

lemma evalTsum_eq_tsum (a : σ → H) (f : MvPowerSeries σ H) : evalTsum a f = ∑' I, evalTerm a f I := rfl

end

section
variable {m M1 : ℕ}

def degreeX (I : Fin m ⊕ Fin M1 →₀ ℕ) : ℕ := I.sum fun i n => Sum.elim (fun _ => n) (fun _ => 0) i
def degreeY (I : Fin m ⊕ Fin M1 →₀ ℕ) : ℕ := I.sum fun i n => Sum.elim (fun _ => 0) (fun _ => n) i
noncomputable def weight (R ε : ℝ) (I : Fin m ⊕ Fin M1 →₀ ℕ) : ℝ := R ^ degreeX I * ε ^ degreeY I

lemma degreeX_add (I J : Fin m ⊕ Fin M1 →₀ ℕ) : degreeX (I + J) = degreeX I + degreeX J := by
  unfold degreeX; exact Finsupp.sum_add_index' (fun i => by cases i <;> rfl) (fun i a b => by cases i <;> rfl)

lemma degreeY_add (I J : Fin m ⊕ Fin M1 →₀ ℕ) : degreeY (I + J) = degreeY I + degreeY J := by
  unfold degreeY; exact Finsupp.sum_add_index' (fun i => by cases i <;> rfl) (fun i a b => by cases i <;> rfl)

lemma weight_add (R ε : ℝ) (I J : Fin m ⊕ Fin M1 →₀ ℕ) : weight R ε (I + J) = weight R ε I * weight R ε J := by
  simp only [weight, degreeX_add, degreeY_add, pow_add]; ring

lemma weight_nonneg {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 ≤ ε) (I : Fin m ⊕ Fin M1 →₀ ℕ) : 0 ≤ weight R ε I := by
  unfold weight; positivity

lemma degreeY_eq_zero_iff (I : Fin m ⊕ Fin M1 →₀ ℕ) : degreeY I = 0 ↔ ∀ r, I (Sum.inr r) = 0 := by
  unfold degreeY Finsupp.sum
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h r
    by_contra hr
    have := h (Sum.inr r) (Finsupp.mem_support_iff.2 hr)
    simp only [Sum.elim_inr] at this
    exact hr this
  · intro h i _
    cases i with
    | inl l => rfl
    | inr r => simp [h r]

variable {E : Type u} [NormedField E] [IsUltrametricDist E]

def MemWeightedSpace (R ε : ℝ) (f : MvPowerSeries (Fin m ⊕ Fin M1) E) : Prop :=
  ∀ δ : ℝ, 0 < δ → {I | δ ≤ ‖coeff I f‖ * weight R ε I}.Finite

lemma memWeightedTate_iff_memWeightedSpace (R ε : ℝ) (f : MvPowerSeries (Fin m ⊕ Fin M1) E) : MemWeightedTate R ε f ↔ MemWeightedSpace R ε f := by
  unfold MemWeightedTate MemWeightedSpace weight degreeX degreeY
  simp only [mul_assoc]
  exact Iff.rfl

lemma MemWeightedSpace.exists_bound {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 ≤ ε) {f : MvPowerSeries (Fin m ⊕ Fin M1) E}
    (hf : MemWeightedSpace R ε f) : ∃ B : ℝ, 0 < B ∧ ∀ I, ‖coeff I f‖ * weight R ε I ≤ B := by
  classical
  have hs := hf 1 one_pos
  have h0 : 0 ≤ ∑ I ∈ hs.toFinset, ‖coeff I f‖ * weight R ε I :=
    Finset.sum_nonneg fun I _ => mul_nonneg (norm_nonneg _) (weight_nonneg hR hε I)
  refine ⟨1 + ∑ I ∈ hs.toFinset, ‖coeff I f‖ * weight R ε I, by linarith, fun I => ?_⟩
  by_cases hI : 1 ≤ ‖coeff I f‖ * weight R ε I
  · have hmem : I ∈ hs.toFinset := by simpa using hI
    have := Finset.single_le_sum (f := fun I => ‖coeff I f‖ * weight R ε I)
      (fun I _ => mul_nonneg (norm_nonneg _) (weight_nonneg hR hε I)) hmem
    linarith
  · have := not_le.1 hI; linarith

lemma MemWeightedSpace.add {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 ≤ ε) {f g : MvPowerSeries (Fin m ⊕ Fin M1) E}
    (hf : MemWeightedSpace R ε f) (hg : MemWeightedSpace R ε g) : MemWeightedSpace R ε (f + g) := by
  intro δ hδ
  refine ((hf δ hδ).union (hg δ hδ)).subset fun I hI => ?_
  have hW := weight_nonneg hR hε I
  have h1 : ‖coeff I (f + g)‖ * weight R ε I ≤ max (‖coeff I f‖ * weight R ε I) (‖coeff I g‖ * weight R ε I) := by
    rw [← max_mul_of_nonneg _ _ hW, map_add]
    exact mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) hW
  exact le_max_iff.1 ((show δ ≤ _ from hI).trans h1)

lemma MemWeightedSpace.mul {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 ≤ ε) {f g : MvPowerSeries (Fin m ⊕ Fin M1) E}
    (hf : MemWeightedSpace R ε f) (hg : MemWeightedSpace R ε g) : MemWeightedSpace R ε (f * g) := by
  classical
  obtain ⟨Bf, hBf, hf'⟩ := hf.exists_bound hR hε
  obtain ⟨Bg, hBg, hg'⟩ := hg.exists_bound hR hε
  intro δ hδ
  refine (((hf (δ / Bg) (by positivity)).prod (hg (δ / Bf) (by positivity))).image
    fun x => x.1 + x.2).subset ?_
  intro I hI
  have hI' : δ ≤ ‖coeff I (f * g)‖ * weight R ε I := hI
  rw [MvPowerSeries.coeff_mul] at hI'
  have hne : (Finset.HasAntidiagonal.antidiagonal I).Nonempty := ⟨(0, I), by simp⟩
  obtain ⟨x, hx, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
    (fun x => coeff x.1 f * coeff x.2 g)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have hW : weight R ε I = weight R ε x.1 * weight R ε x.2 := by rw [← hx, weight_add]
  set a := ‖coeff x.1 f‖ * weight R ε x.1
  set b := ‖coeff x.2 g‖ * weight R ε x.2
  have ha0 : 0 ≤ a := mul_nonneg (norm_nonneg _) (weight_nonneg hR hε _)
  have hb0 : 0 ≤ b := mul_nonneg (norm_nonneg _) (weight_nonneg hR hε _)
  have hab : δ ≤ a * b := by
    refine hI'.trans ?_
    rw [hW]
    calc ‖∑ x ∈ Finset.HasAntidiagonal.antidiagonal I, coeff x.1 f * coeff x.2 g‖ * (weight R ε x.1 * weight R ε x.2)
        ≤ ‖coeff x.1 f * coeff x.2 g‖ * (weight R ε x.1 * weight R ε x.2) :=
          mul_le_mul_of_nonneg_right hle (mul_nonneg (weight_nonneg hR hε _) (weight_nonneg hR hε _))
      _ = a * b := by simp only [a, b, norm_mul]; ring
  have hba : a * b ≤ a * Bg := mul_le_mul_of_nonneg_left (hg' x.2) ha0
  have hab' : a * b ≤ Bf * b := mul_le_mul_of_nonneg_right (hf' x.1) hb0
  refine ⟨x, ⟨?_, ?_⟩, hx⟩
  · show δ / Bg ≤ a
    rw [div_le_iff₀ hBg]; linarith
  · show δ / Bf ≤ b
    rw [div_le_iff₀ hBf]; linarith

lemma MemWeightedSpace.of_finite {R ε : ℝ} {f : MvPowerSeries (Fin m ⊕ Fin M1) E} (h : {I | coeff I f ≠ 0}.Finite) :
    MemWeightedSpace R ε f := by
  intro δ hδ
  refine h.subset fun I hI => ?_
  have hI' : δ ≤ ‖coeff I f‖ * weight R ε I := hI
  intro h0
  rw [show coeff I f = 0 from h0, norm_zero, zero_mul] at hI'
  linarith

lemma MemWeightedSpace.zero {R ε : ℝ} : MemWeightedSpace R ε (0 : MvPowerSeries (Fin m ⊕ Fin M1) E) :=
  MemWeightedSpace.of_finite (by simp)

lemma MemWeightedSpace.const {R ε : ℝ} (c : E) : MemWeightedSpace R ε (MvPowerSeries.C c : MvPowerSeries (Fin m ⊕ Fin M1) E) := by
  classical
  refine MemWeightedSpace.of_finite ((Set.finite_singleton 0).subset fun I hI => ?_)
  by_contra h
  exact hI (by rw [MvPowerSeries.coeff_C]; exact if_neg h)

lemma MemWeightedSpace.one {R ε : ℝ} : MemWeightedSpace R ε (1 : MvPowerSeries (Fin m ⊕ Fin M1) E) := by
  simpa using (MemWeightedSpace.const (R := R) (ε := ε) (m := m) (M1 := M1) (1 : E))

lemma MemWeightedSpace.monomial_X {R ε : ℝ} (i : Fin m ⊕ Fin M1) : MemWeightedSpace R ε (MvPowerSeries.X i : MvPowerSeries (Fin m ⊕ Fin M1) E) := by
  classical
  refine MemWeightedSpace.of_finite ((Set.finite_singleton (Finsupp.single i 1)).subset fun I hI => ?_)
  by_contra h
  exact hI (by rw [MvPowerSeries.coeff_X]; exact if_neg h)

lemma MemWeightedSpace.sum {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 ≤ ε) {ι : Type*} (s : Finset ι)
    (f : ι → MvPowerSeries (Fin m ⊕ Fin M1) E) (h : ∀ i ∈ s, MemWeightedSpace R ε (f i)) : MemWeightedSpace R ε (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (MemWeightedSpace.zero (R := R) (ε := ε) (E := E) (m := m) (M1 := M1))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add hR hε (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end

section
variable {m M1 : ℕ} {E : Type u} [NormedField E]

noncomputable def inlExponent (J : Fin m →₀ ℕ) : Fin m ⊕ Fin M1 →₀ ℕ := Finsupp.mapDomain Sum.inl J
noncomputable def restrictX (I : Fin m ⊕ Fin M1 →₀ ℕ) : Fin m →₀ ℕ :=
  Finsupp.comapDomain Sum.inl I Sum.inl_injective.injOn

lemma inlExponent_apply_inl (J : Fin m →₀ ℕ) (l : Fin m) : inlExponent (M1 := M1) J (Sum.inl l) = J l :=
  Finsupp.mapDomain_apply_of_injective Sum.inl_injective _ _
lemma inlExponent_apply_inr (J : Fin m →₀ ℕ) (r : Fin M1) : inlExponent (M1 := M1) J (Sum.inr r) = 0 :=
  Finsupp.mapDomain_notin_range _ _ (by simp)
lemma restrictX_apply (I : Fin m ⊕ Fin M1 →₀ ℕ) (l : Fin m) : restrictX I l = I (Sum.inl l) := rfl
lemma restrictX_inlExponent (J : Fin m →₀ ℕ) : restrictX (inlExponent (M1 := M1) J) = J := by
  ext l; rw [restrictX_apply, inlExponent_apply_inl]
lemma inlExponent_restrictX (I : Fin m ⊕ Fin M1 →₀ ℕ) (h : ∀ r, I (Sum.inr r) = 0) : inlExponent (restrictX I) = I := by
  ext i
  cases i with
  | inl l => rw [inlExponent_apply_inl, restrictX_apply]
  | inr r => rw [inlExponent_apply_inr, h r]
lemma restrictX_add (I J : Fin m ⊕ Fin M1 →₀ ℕ) : restrictX (I + J) = restrictX I + restrictX J := by
  ext l; simp [restrictX_apply]
lemma inlExponent_add (J J' : Fin m →₀ ℕ) : inlExponent (M1 := M1) (J + J') = inlExponent J + inlExponent J' := Finsupp.mapDomain_add
lemma inlExponent_injective : Function.Injective (inlExponent (m := m) (M1 := M1)) :=
  Finsupp.mapDomain_injective Sum.inl_injective
lemma degreeY_inlExponent (J : Fin m →₀ ℕ) : degreeY (inlExponent (M1 := M1) J) = 0 :=
  (degreeY_eq_zero_iff _).2 fun r => inlExponent_apply_inr J r

lemma coeff_setYZero (f : MvPowerSeries (Fin m ⊕ Fin M1) E) (J : Fin m →₀ ℕ) :
    coeff J (setYZero f) = coeff (inlExponent J) f := rfl

lemma setYZero_sub (f g : MvPowerSeries (Fin m ⊕ Fin M1) E) : setYZero (f - g) = setYZero f - setYZero g := by
  ext J; simp only [coeff_setYZero, map_sub]

lemma setYZero_add (f g : MvPowerSeries (Fin m ⊕ Fin M1) E) : setYZero (f + g) = setYZero f + setYZero g := by
  ext J; simp only [coeff_setYZero, map_add]

lemma setYZero_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries (Fin m ⊕ Fin M1) E) :
    setYZero (∑ i ∈ s, f i) = ∑ i ∈ s, setYZero (f i) := by
  ext J; simp only [coeff_setYZero, map_sum]

lemma setYZero_one : setYZero (1 : MvPowerSeries (Fin m ⊕ Fin M1) E) = 1 := by
  classical
  ext J
  rw [coeff_setYZero, MvPowerSeries.coeff_one, MvPowerSeries.coeff_one]
  by_cases hJ : J = 0
  · subst hJ; simp [inlExponent]
  · have : inlExponent (M1 := M1) J ≠ 0 := fun h => hJ (inlExponent_injective (h.trans (by simp [inlExponent])))
    rw [if_neg hJ, if_neg this]

lemma setYZero_X_inl (l : Fin m) : setYZero (X (Sum.inl l) : MvPowerSeries (Fin m ⊕ Fin M1) E) = X l := by
  classical
  ext J
  rw [coeff_setYZero, MvPowerSeries.coeff_X, MvPowerSeries.coeff_X]
  have hs : inlExponent (M1 := M1) (Finsupp.single l 1) = Finsupp.single (Sum.inl l) 1 := Finsupp.mapDomain_single
  by_cases hJ : J = Finsupp.single l 1
  · subst hJ; rw [if_pos hs, if_pos rfl]
  · have : inlExponent (M1 := M1) J ≠ Finsupp.single (Sum.inl l) 1 := fun h => hJ (inlExponent_injective (h.trans hs.symm))
    rw [if_neg hJ, if_neg this]

lemma setYZero_mul (f g : MvPowerSeries (Fin m ⊕ Fin M1) E) : setYZero (f * g) = setYZero f * setYZero g := by
  classical
  ext J
  rw [coeff_setYZero, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  have hzero : ∀ x : (Fin m ⊕ Fin M1 →₀ ℕ) × (Fin m ⊕ Fin M1 →₀ ℕ), x.1 + x.2 = inlExponent J →
      (∀ r, x.1 (Sum.inr r) = 0) ∧ ∀ r, x.2 (Sum.inr r) = 0 := by
    intro x hx
    have h : ∀ r, x.1 (Sum.inr r) + x.2 (Sum.inr r) = 0 := fun r => by
      rw [← Finsupp.add_apply, hx, inlExponent_apply_inr]
    exact ⟨fun r => (Nat.add_eq_zero_iff.1 (h r)).1, fun r => (Nat.add_eq_zero_iff.1 (h r)).2⟩
  refine Finset.sum_nbij' (fun x => (restrictX x.1, restrictX x.2)) (fun y => (inlExponent y.1, inlExponent y.2)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
    rw [← restrictX_add, hx, restrictX_inlExponent]
  · intro y hy
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hy ⊢
    rw [← inlExponent_add, hy]
  · intro x hx
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h := hzero x hx
    exact Prod.ext (inlExponent_restrictX _ h.1) (inlExponent_restrictX _ h.2)
  · intro y _
    exact Prod.ext (restrictX_inlExponent _) (restrictX_inlExponent _)
  · intro x hx
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h := hzero x hx
    rw [coeff_setYZero, coeff_setYZero, inlExponent_restrictX _ h.1, inlExponent_restrictX _ h.2]

end

section
variable {m M1 : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma one_le_weight_inlExponent {R ε : ℝ} (h1R : 1 ≤ R) (J : Fin m →₀ ℕ) : 1 ≤ weight R ε (inlExponent (M1 := M1) J) := by
  unfold weight; rw [degreeY_inlExponent, pow_zero, mul_one]; exact one_le_pow₀ h1R

lemma isRestricted_setYZero_of_memWeightedSpace {R ε : ℝ} (h1R : 1 ≤ R) {f : MvPowerSeries (Fin m ⊕ Fin M1) E} (hf : MemWeightedSpace R ε f) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (setYZero f) := by
  intro δ hδ
  refine ((hf δ hδ).preimage inlExponent_injective.injOn).subset fun J hJ => ?_
  have hJ' : δ ≤ ‖coeff J (setYZero f)‖ := hJ
  show δ ≤ ‖coeff (inlExponent J) f‖ * weight R ε (inlExponent J)
  rw [coeff_setYZero] at hJ'
  exact hJ'.trans (le_mul_of_one_le_right (norm_nonneg _) (one_le_weight_inlExponent h1R J))

lemma isRestricted_one {σ : Type} : Desingularization.NonarchimedeanAnalysis.IsRestricted (1 : MvPowerSeries σ E) := by
  classical
  intro δ hδ
  refine (Set.finite_singleton 0).subset fun J hJ => ?_
  have hJ' : δ ≤ ‖coeff J (1 : MvPowerSeries σ E)‖ := hJ
  by_contra h
  rw [MvPowerSeries.coeff_one, if_neg (by simpa using h), norm_zero] at hJ'
  linarith

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma memWeightedSpace_frameCoordXY {m M1 : ℕ} {R ε : ℝ} (l : Fin m) : MemWeightedSpace R ε (frameCoordXY (E := E) (M1 := M1) l) := by
  unfold frameCoordXY; split_ifs
  · exact MemWeightedSpace.one
  · exact MemWeightedSpace.monomial_X _

lemma memWeightedSpace_generatorSeries {m M1 : ℕ} {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 ≤ ε) (M : Matrix (Fin m) (Fin m) E)
    (a : Matrix (Fin M1) (Fin m) E) (n : Fin m ⊕ Fin M1) : MemWeightedSpace R ε (generatorSeries M a n) := by
  have hl : ∀ l, MemWeightedSpace R ε (∑ l', MvPowerSeries.C (M⁻¹ l l') * frameCoordXY (E := E) (M1 := M1) l') := fun l =>
    MemWeightedSpace.sum hR hε _ _ fun l' _ => (MemWeightedSpace.const _).mul hR hε (memWeightedSpace_frameCoordXY l')
  cases n with
  | inl l => exact hl l
  | inr r => exact (MemWeightedSpace.monomial_X _).add hR hε (MemWeightedSpace.sum hR hε _ _ fun l _ => (MemWeightedSpace.const _).mul hR hε (hl l))

end

end WeightedEvaluation.WeightedSpace

end Desingularization.LogResolution.AnalyticFrames.WoundSpanEvaluation

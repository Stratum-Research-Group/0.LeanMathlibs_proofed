import Desingularization.LogResolution.FFiniteResolution.GroundChange.RelationIdeal
open scoped NNReal
open MvPowerSeries Filter Topology

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

namespace ResidualIndependence.WeightedTateMembership

section
variable {σ : Type} {H : Type u} [NormedCommRing H] [IsUltrametricDist H]

noncomputable def evalTerm (a : σ → H) (f : MvPowerSeries σ H) (I : σ →₀ ℕ) : H :=
  MvPowerSeries.coeff I f * I.prod fun m e => a m ^ e

lemma evalAtRing_eq_tsum (a : σ → H) (f : MvPowerSeries σ H) : evalAtRing a f = ∑' I, evalTerm a f I := rfl

lemma norm_pow_le_of_norm_one_le (h1 : ‖(1:H)‖ ≤ 1) (y : H) (n : ℕ) : ‖y ^ n‖ ≤ ‖y‖ ^ n := by
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

lemma norm_prod_le_of_norm_one_le (h1 : ‖(1:H)‖ ≤ 1) {ι : Type*} (s : Finset ι) (g : ι → H) :
    ‖∏ i ∈ s, g i‖ ≤ ∏ i ∈ s, ‖g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

lemma norm_finsuppProd_pow_le (h1 : ‖(1:H)‖ ≤ 1) (a : σ → H) (I : σ →₀ ℕ) :
    ‖I.prod fun m e => a m ^ e‖ ≤ I.prod fun m e => ‖a m‖ ^ e := by
  unfold Finsupp.prod
  exact (norm_prod_le_of_norm_one_le h1 _ _).trans
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => norm_pow_le_of_norm_one_le h1 _ _)

lemma finsuppProd_pow_add (a : σ → H) (I J : σ →₀ ℕ) :
    ((I + J).prod fun m e => a m ^ e) = (I.prod fun m e => a m ^ e) * (J.prod fun m e => a m ^ e) :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

lemma evalTerm_add (a : σ → H) (f g : MvPowerSeries σ H) : evalTerm a (f + g) = evalTerm a f + evalTerm a g := by
  funext I; simp only [evalTerm, map_add, add_mul, Pi.add_apply]

lemma evalTerm_sub (a : σ → H) (f g : MvPowerSeries σ H) : evalTerm a (f - g) = evalTerm a f - evalTerm a g := by
  funext I; simp only [evalTerm, map_sub, sub_mul, Pi.sub_apply]

lemma evalAtRing_one (a : σ → H) : evalAtRing a 1 = 1 := by
  classical
  rw [evalAtRing_eq_tsum, tsum_eq_single 0]
  · simp [evalTerm, MvPowerSeries.coeff_one]
  · intro I hI; simp [evalTerm, MvPowerSeries.coeff_one, hI]

lemma norm_evalAtRing_le (a : σ → H) (f : MvPowerSeries σ H) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ I, ‖evalTerm a f I‖ ≤ c) : ‖evalAtRing a f‖ ≤ c :=
  IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hc h

variable [CompleteSpace H]

lemma summable_of_setOf_le_norm_finite {α : Type*} {t : α → H} (h : ∀ δ : ℝ, 0 < δ → {I | δ ≤ ‖t I‖}.Finite) :
    Summable t := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Metric.tendsto_nhds]
  intro δ hδ
  rw [Filter.eventually_cofinite]
  refine (h δ hδ).subset ?_
  intro I hI
  simp only [Set.mem_setOf_eq, dist_zero_right, not_lt] at hI ⊢
  exact hI

lemma evalAtRing_add (a : σ → H) {f g : MvPowerSeries σ H} (hf : Summable (evalTerm a f))
    (hg : Summable (evalTerm a g)) : evalAtRing a (f + g) = evalAtRing a f + evalAtRing a g := by
  rw [evalAtRing_eq_tsum, evalTerm_add]; exact hf.tsum_add hg

lemma evalAtRing_sub (a : σ → H) {f g : MvPowerSeries σ H} (hf : Summable (evalTerm a f))
    (hg : Summable (evalTerm a g)) : evalAtRing a (f - g) = evalAtRing a f - evalAtRing a g := by
  rw [evalAtRing_eq_tsum, evalTerm_sub]; exact hf.tsum_sub hg

lemma evalAtRing_mul (a : σ → H) {f g : MvPowerSeries σ H} (hf : Summable (evalTerm a f))
    (hg : Summable (evalTerm a g)) : evalAtRing a (f * g) = evalAtRing a f * evalAtRing a g := by
  classical
  have hfg : Summable fun x : (σ →₀ ℕ) × (σ →₀ ℕ) => evalTerm a f x.1 * evalTerm a g x.2 := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    exact tendsto_mul_cofinite_nhds_zero hf.tendsto_cofinite_zero hg.tendsto_cofinite_zero
  rw [evalAtRing_eq_tsum, evalAtRing_eq_tsum, evalAtRing_eq_tsum, hf.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg hfg]
  congr 1; ext I
  simp only [evalTerm, MvPowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [← hx, finsuppProd_pow_add]; ring

end

section
variable {m M1 : ℕ}

def degreeX (I : Fin m ⊕ Fin M1 →₀ ℕ) : ℕ := I.sum fun i n => Sum.elim (fun _ => n) (fun _ => 0) i
def degreeY (I : Fin m ⊕ Fin M1 →₀ ℕ) : ℕ := I.sum fun i n => Sum.elim (fun _ => 0) (fun _ => n) i
noncomputable def radiusEpsWeight (R ε : ℝ) (I : Fin m ⊕ Fin M1 →₀ ℕ) : ℝ := R ^ degreeX I * ε ^ degreeY I

lemma degreeX_add (I J : Fin m ⊕ Fin M1 →₀ ℕ) : degreeX (I + J) = degreeX I + degreeX J := by
  unfold degreeX; exact Finsupp.sum_add_index' (fun i => by cases i <;> rfl) (fun i a b => by cases i <;> rfl)

lemma degreeY_add (I J : Fin m ⊕ Fin M1 →₀ ℕ) : degreeY (I + J) = degreeY I + degreeY J := by
  unfold degreeY; exact Finsupp.sum_add_index' (fun i => by cases i <;> rfl) (fun i a b => by cases i <;> rfl)

lemma radiusEpsWeight_add (R ε : ℝ) (I J : Fin m ⊕ Fin M1 →₀ ℕ) : radiusEpsWeight R ε (I + J) = radiusEpsWeight R ε I * radiusEpsWeight R ε J := by
  simp only [radiusEpsWeight, degreeX_add, degreeY_add, pow_add]; ring

lemma radiusEpsWeight_nonneg {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 ≤ ε) (I : Fin m ⊕ Fin M1 →₀ ℕ) : 0 ≤ radiusEpsWeight R ε I := by
  unfold radiusEpsWeight; positivity

lemma radiusEpsWeight_mono {R R' ε ε' : ℝ} (h0R : 0 ≤ R') (hR : R' ≤ R) (h0 : 0 ≤ ε') (hε : ε' ≤ ε)
    (I : Fin m ⊕ Fin M1 →₀ ℕ) : radiusEpsWeight R' ε' I ≤ radiusEpsWeight R ε I := by
  unfold radiusEpsWeight
  exact mul_le_mul (pow_le_pow_left₀ h0R hR _) (pow_le_pow_left₀ h0 hε _) (by positivity)
    (pow_nonneg (h0R.trans hR) _)

lemma finsuppProd_sumElim_pow_eq_radiusEpsWeight (R ε : ℝ) (I : Fin m ⊕ Fin M1 →₀ ℕ) :
    (I.prod fun i e => (Sum.elim (fun _ => R) (fun _ => ε) i) ^ e) = radiusEpsWeight R ε I := by
  unfold radiusEpsWeight degreeX degreeY Finsupp.prod Finsupp.sum
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases i <;> simp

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

lemma norm_finsuppProd_pow_le_radiusEpsWeight {H : Type u} [NormedCommRing H] [IsUltrametricDist H] (h1 : ‖(1:H)‖ ≤ 1)
    (z : Fin m ⊕ Fin M1 → H) {R ε : ℝ} (hX : ∀ l, ‖z (Sum.inl l)‖ ≤ R) (hY : ∀ r, ‖z (Sum.inr r)‖ ≤ ε)
    (I : Fin m ⊕ Fin M1 →₀ ℕ) : ‖I.prod fun i e => z i ^ e‖ ≤ radiusEpsWeight R ε I := by
  refine (norm_finsuppProd_pow_le h1 z I).trans ?_
  rw [← finsuppProd_sumElim_pow_eq_radiusEpsWeight]
  unfold Finsupp.prod
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
  cases i with
  | inl l => exact hX l
  | inr r => exact hY r

variable {E : Type u} [NormedField E] [IsUltrametricDist E]

def MemWeightedTate (R ε : ℝ) (f : MvPowerSeries (Fin m ⊕ Fin M1) E) : Prop :=
  ∀ δ : ℝ, 0 < δ → {I | δ ≤ ‖coeff I f‖ * radiusEpsWeight R ε I}.Finite

lemma isWeightedRestricted_iff_memWeightedTate (R ε : ℝ) (f : MvPowerSeries (Fin m ⊕ Fin M1) E) : IsWeightedRestricted R ε f ↔ MemWeightedTate R ε f := by
  unfold IsWeightedRestricted MemWeightedTate radiusEpsWeight degreeX degreeY
  simp only [mul_assoc]
  exact Iff.rfl

lemma MemWeightedTate.exists_bound {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 ≤ ε) {f : MvPowerSeries (Fin m ⊕ Fin M1) E}
    (hf : MemWeightedTate R ε f) : ∃ B : ℝ, 0 < B ∧ ∀ I, ‖coeff I f‖ * radiusEpsWeight R ε I ≤ B := by
  classical
  have hs := hf 1 one_pos
  have h0 : 0 ≤ ∑ I ∈ hs.toFinset, ‖coeff I f‖ * radiusEpsWeight R ε I :=
    Finset.sum_nonneg fun I _ => mul_nonneg (norm_nonneg _) (radiusEpsWeight_nonneg hR hε I)
  refine ⟨1 + ∑ I ∈ hs.toFinset, ‖coeff I f‖ * radiusEpsWeight R ε I, by linarith, fun I => ?_⟩
  by_cases hI : 1 ≤ ‖coeff I f‖ * radiusEpsWeight R ε I
  · have hmem : I ∈ hs.toFinset := by simpa using hI
    have := Finset.single_le_sum (f := fun I => ‖coeff I f‖ * radiusEpsWeight R ε I)
      (fun I _ => mul_nonneg (norm_nonneg _) (radiusEpsWeight_nonneg hR hε I)) hmem
    linarith
  · have := not_le.1 hI; linarith

lemma MemWeightedTate.add {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 ≤ ε) {f g : MvPowerSeries (Fin m ⊕ Fin M1) E}
    (hf : MemWeightedTate R ε f) (hg : MemWeightedTate R ε g) : MemWeightedTate R ε (f + g) := by
  intro δ hδ
  refine ((hf δ hδ).union (hg δ hδ)).subset fun I hI => ?_
  have hW := radiusEpsWeight_nonneg hR hε I
  have h1 : ‖coeff I (f + g)‖ * radiusEpsWeight R ε I ≤ max (‖coeff I f‖ * radiusEpsWeight R ε I) (‖coeff I g‖ * radiusEpsWeight R ε I) := by
    rw [← max_mul_of_nonneg _ _ hW, map_add]
    exact mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) hW
  exact le_max_iff.1 ((show δ ≤ _ from hI).trans h1)

lemma MemWeightedTate.neg {R ε : ℝ} {f : MvPowerSeries (Fin m ⊕ Fin M1) E} (hf : MemWeightedTate R ε f) : MemWeightedTate R ε (-f) := by
  intro δ hδ
  refine (hf δ hδ).subset fun I hI => ?_
  have : δ ≤ ‖coeff I (-f)‖ * radiusEpsWeight R ε I := hI
  rw [map_neg, norm_neg] at this
  exact this

lemma MemWeightedTate.sub {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 ≤ ε) {f g : MvPowerSeries (Fin m ⊕ Fin M1) E}
    (hf : MemWeightedTate R ε f) (hg : MemWeightedTate R ε g) : MemWeightedTate R ε (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hR hε hg.neg

lemma MemWeightedTate.mul {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 ≤ ε) {f g : MvPowerSeries (Fin m ⊕ Fin M1) E}
    (hf : MemWeightedTate R ε f) (hg : MemWeightedTate R ε g) : MemWeightedTate R ε (f * g) := by
  classical
  obtain ⟨Bf, hBf, hf'⟩ := hf.exists_bound hR hε
  obtain ⟨Bg, hBg, hg'⟩ := hg.exists_bound hR hε
  intro δ hδ
  refine (((hf (δ / Bg) (by positivity)).prod (hg (δ / Bf) (by positivity))).image
    fun x => x.1 + x.2).subset ?_
  intro I hI
  have hI' : δ ≤ ‖coeff I (f * g)‖ * radiusEpsWeight R ε I := hI
  rw [MvPowerSeries.coeff_mul] at hI'
  have hne : (Finset.HasAntidiagonal.antidiagonal I).Nonempty := ⟨(0, I), by simp⟩
  obtain ⟨x, hx, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
    (fun x => coeff x.1 f * coeff x.2 g)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have hW : radiusEpsWeight R ε I = radiusEpsWeight R ε x.1 * radiusEpsWeight R ε x.2 := by rw [← hx, radiusEpsWeight_add]
  set a := ‖coeff x.1 f‖ * radiusEpsWeight R ε x.1
  set b := ‖coeff x.2 g‖ * radiusEpsWeight R ε x.2
  have ha0 : 0 ≤ a := mul_nonneg (norm_nonneg _) (radiusEpsWeight_nonneg hR hε _)
  have hb0 : 0 ≤ b := mul_nonneg (norm_nonneg _) (radiusEpsWeight_nonneg hR hε _)
  have hab : δ ≤ a * b := by
    refine hI'.trans ?_
    rw [hW]
    calc ‖∑ x ∈ Finset.HasAntidiagonal.antidiagonal I, coeff x.1 f * coeff x.2 g‖ * (radiusEpsWeight R ε x.1 * radiusEpsWeight R ε x.2)
        ≤ ‖coeff x.1 f * coeff x.2 g‖ * (radiusEpsWeight R ε x.1 * radiusEpsWeight R ε x.2) :=
          mul_le_mul_of_nonneg_right hle (mul_nonneg (radiusEpsWeight_nonneg hR hε _) (radiusEpsWeight_nonneg hR hε _))
      _ = a * b := by simp only [a, b, norm_mul]; ring
  have hba : a * b ≤ a * Bg := mul_le_mul_of_nonneg_left (hg' x.2) ha0
  have hab' : a * b ≤ Bf * b := mul_le_mul_of_nonneg_right (hf' x.1) hb0
  refine ⟨x, ⟨?_, ?_⟩, hx⟩
  · show δ / Bg ≤ a
    rw [div_le_iff₀ hBg]; linarith
  · show δ / Bf ≤ b
    rw [div_le_iff₀ hBf]; linarith

lemma MemWeightedTate.of_finite {R ε : ℝ} {f : MvPowerSeries (Fin m ⊕ Fin M1) E} (h : {I | coeff I f ≠ 0}.Finite) :
    MemWeightedTate R ε f := by
  intro δ hδ
  refine h.subset fun I hI => ?_
  have hI' : δ ≤ ‖coeff I f‖ * radiusEpsWeight R ε I := hI
  intro h0
  rw [show coeff I f = 0 from h0, norm_zero, zero_mul] at hI'
  linarith

lemma MemWeightedTate.mono {R R' ε ε' : ℝ} (h0R : 0 ≤ R') (hR : R' ≤ R) (h0 : 0 ≤ ε') (hε : ε' ≤ ε)
    {f : MvPowerSeries (Fin m ⊕ Fin M1) E} (hf : MemWeightedTate R ε f) : MemWeightedTate R' ε' f := by
  intro δ hδ
  refine (hf δ hδ).subset fun I hI => ?_
  exact (show δ ≤ _ from hI).trans (mul_le_mul_of_nonneg_left (radiusEpsWeight_mono h0R hR h0 hε I) (norm_nonneg _))

lemma MemWeightedTate.zero {R ε : ℝ} : MemWeightedTate R ε (0 : MvPowerSeries (Fin m ⊕ Fin M1) E) :=
  MemWeightedTate.of_finite (by simp)

lemma MemWeightedTate.of_C {R ε : ℝ} (c : E) : MemWeightedTate R ε (MvPowerSeries.C c : MvPowerSeries (Fin m ⊕ Fin M1) E) := by
  classical
  refine MemWeightedTate.of_finite ((Set.finite_singleton 0).subset fun I hI => ?_)
  by_contra h
  exact hI (by rw [MvPowerSeries.coeff_C]; exact if_neg h)

lemma MemWeightedTate.one {R ε : ℝ} : MemWeightedTate R ε (1 : MvPowerSeries (Fin m ⊕ Fin M1) E) := by
  simpa using (MemWeightedTate.of_C (R := R) (ε := ε) (m := m) (M1 := M1) (1 : E))

lemma MemWeightedTate.of_X {R ε : ℝ} (i : Fin m ⊕ Fin M1) : MemWeightedTate R ε (MvPowerSeries.X i : MvPowerSeries (Fin m ⊕ Fin M1) E) := by
  classical
  refine MemWeightedTate.of_finite ((Set.finite_singleton (Finsupp.single i 1)).subset fun I hI => ?_)
  by_contra h
  exact hI (by rw [MvPowerSeries.coeff_X]; exact if_neg h)

lemma MemWeightedTate.sum {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 ≤ ε) {ι : Type*} (s : Finset ι)
    (f : ι → MvPowerSeries (Fin m ⊕ Fin M1) E) (h : ∀ i ∈ s, MemWeightedTate R ε (f i)) : MemWeightedTate R ε (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (MemWeightedTate.zero (R := R) (ε := ε) (E := E) (m := m) (M1 := M1))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add hR hε (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end

section
variable {m M1 : ℕ} {E : Type u} [NormedField E]

noncomputable def inlMultiIndex (J : Fin m →₀ ℕ) : Fin m ⊕ Fin M1 →₀ ℕ := Finsupp.mapDomain Sum.inl J
noncomputable def restrictX (I : Fin m ⊕ Fin M1 →₀ ℕ) : Fin m →₀ ℕ :=
  Finsupp.comapDomain Sum.inl I Sum.inl_injective.injOn

lemma inlMultiIndex_apply_inl (J : Fin m →₀ ℕ) (l : Fin m) : inlMultiIndex (M1 := M1) J (Sum.inl l) = J l :=
  Finsupp.mapDomain_apply_of_injective Sum.inl_injective _ _
lemma inlMultiIndex_apply_inr (J : Fin m →₀ ℕ) (r : Fin M1) : inlMultiIndex (M1 := M1) J (Sum.inr r) = 0 :=
  Finsupp.mapDomain_notin_range _ _ (by simp)
lemma restrictX_apply (I : Fin m ⊕ Fin M1 →₀ ℕ) (l : Fin m) : restrictX I l = I (Sum.inl l) := rfl
lemma restrictX_inlMultiIndex (J : Fin m →₀ ℕ) : restrictX (inlMultiIndex (M1 := M1) J) = J := by
  ext l; rw [restrictX_apply, inlMultiIndex_apply_inl]
lemma inlMultiIndex_restrictX_of_inr_eq_zero (I : Fin m ⊕ Fin M1 →₀ ℕ) (h : ∀ r, I (Sum.inr r) = 0) : inlMultiIndex (restrictX I) = I := by
  ext i
  cases i with
  | inl l => rw [inlMultiIndex_apply_inl, restrictX_apply]
  | inr r => rw [inlMultiIndex_apply_inr, h r]
lemma restrictX_add (I J : Fin m ⊕ Fin M1 →₀ ℕ) : restrictX (I + J) = restrictX I + restrictX J := by
  ext l; simp [restrictX_apply]
lemma inlMultiIndex_add (J J' : Fin m →₀ ℕ) : inlMultiIndex (M1 := M1) (J + J') = inlMultiIndex J + inlMultiIndex J' := Finsupp.mapDomain_add
lemma inlMultiIndex_injective : Function.Injective (inlMultiIndex (m := m) (M1 := M1)) :=
  Finsupp.mapDomain_injective Sum.inl_injective
lemma degreeY_inlMultiIndex (J : Fin m →₀ ℕ) : degreeY (inlMultiIndex (M1 := M1) J) = 0 :=
  (degreeY_eq_zero_iff _).2 fun r => inlMultiIndex_apply_inr J r

lemma coeff_restrictYZero (f : MvPowerSeries (Fin m ⊕ Fin M1) E) (J : Fin m →₀ ℕ) :
    coeff J (restrictYZero f) = coeff (inlMultiIndex J) f := rfl

lemma restrictYZero_sub (f g : MvPowerSeries (Fin m ⊕ Fin M1) E) : restrictYZero (f - g) = restrictYZero f - restrictYZero g := by
  ext J; simp only [coeff_restrictYZero, map_sub]

lemma restrictYZero_add (f g : MvPowerSeries (Fin m ⊕ Fin M1) E) : restrictYZero (f + g) = restrictYZero f + restrictYZero g := by
  ext J; simp only [coeff_restrictYZero, map_add]

lemma restrictYZero_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries (Fin m ⊕ Fin M1) E) :
    restrictYZero (∑ i ∈ s, f i) = ∑ i ∈ s, restrictYZero (f i) := by
  ext J; simp only [coeff_restrictYZero, map_sum]

lemma restrictYZero_one : restrictYZero (1 : MvPowerSeries (Fin m ⊕ Fin M1) E) = 1 := by
  classical
  ext J
  rw [coeff_restrictYZero, MvPowerSeries.coeff_one, MvPowerSeries.coeff_one]
  by_cases hJ : J = 0
  · subst hJ; simp [inlMultiIndex]
  · have : inlMultiIndex (M1 := M1) J ≠ 0 := fun h => hJ (inlMultiIndex_injective (h.trans (by simp [inlMultiIndex])))
    rw [if_neg hJ, if_neg this]

lemma restrictYZero_X_inl (l : Fin m) : restrictYZero (X (Sum.inl l) : MvPowerSeries (Fin m ⊕ Fin M1) E) = X l := by
  classical
  ext J
  rw [coeff_restrictYZero, MvPowerSeries.coeff_X, MvPowerSeries.coeff_X]
  have hs : inlMultiIndex (M1 := M1) (Finsupp.single l 1) = Finsupp.single (Sum.inl l) 1 := Finsupp.mapDomain_single
  by_cases hJ : J = Finsupp.single l 1
  · subst hJ; rw [if_pos hs, if_pos rfl]
  · have : inlMultiIndex (M1 := M1) J ≠ Finsupp.single (Sum.inl l) 1 := fun h => hJ (inlMultiIndex_injective (h.trans hs.symm))
    rw [if_neg hJ, if_neg this]

lemma restrictYZero_mul (f g : MvPowerSeries (Fin m ⊕ Fin M1) E) : restrictYZero (f * g) = restrictYZero f * restrictYZero g := by
  classical
  ext J
  rw [coeff_restrictYZero, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  have hzero : ∀ x : (Fin m ⊕ Fin M1 →₀ ℕ) × (Fin m ⊕ Fin M1 →₀ ℕ), x.1 + x.2 = inlMultiIndex J →
      (∀ r, x.1 (Sum.inr r) = 0) ∧ ∀ r, x.2 (Sum.inr r) = 0 := by
    intro x hx
    have h : ∀ r, x.1 (Sum.inr r) + x.2 (Sum.inr r) = 0 := fun r => by
      rw [← Finsupp.add_apply, hx, inlMultiIndex_apply_inr]
    exact ⟨fun r => (Nat.add_eq_zero_iff.1 (h r)).1, fun r => (Nat.add_eq_zero_iff.1 (h r)).2⟩
  refine Finset.sum_nbij' (fun x => (restrictX x.1, restrictX x.2)) (fun y => (inlMultiIndex y.1, inlMultiIndex y.2)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
    rw [← restrictX_add, hx, restrictX_inlMultiIndex]
  · intro y hy
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hy ⊢
    rw [← inlMultiIndex_add, hy]
  · intro x hx
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h := hzero x hx
    exact Prod.ext (inlMultiIndex_restrictX_of_inr_eq_zero _ h.1) (inlMultiIndex_restrictX_of_inr_eq_zero _ h.2)
  · intro y _
    exact Prod.ext (restrictX_inlMultiIndex _) (restrictX_inlMultiIndex _)
  · intro x hx
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h := hzero x hx
    rw [coeff_restrictYZero, coeff_restrictYZero, inlMultiIndex_restrictX_of_inr_eq_zero _ h.1, inlMultiIndex_restrictX_of_inr_eq_zero _ h.2]

noncomputable def ofXSeries (g : MvPowerSeries (Fin m) E) : MvPowerSeries (Fin m ⊕ Fin M1) E := by
  classical
  exact fun I => if ∀ r, I (Sum.inr r) = 0 then coeff (restrictX I) g else 0

lemma restrictYZero_ofXSeries (g : MvPowerSeries (Fin m) E) : restrictYZero (ofXSeries (M1 := M1) g) = g := by
  classical
  ext J
  rw [coeff_restrictYZero]
  show (if ∀ r, inlMultiIndex (M1 := M1) J (Sum.inr r) = 0 then coeff (restrictX (inlMultiIndex J)) g else 0) = _
  rw [if_pos (fun r => inlMultiIndex_apply_inr J r), restrictX_inlMultiIndex]

lemma finite_coeff_ne_zero_ofXSeries (g : MvPowerSeries (Fin m) E) (h : {J | coeff J g ≠ 0}.Finite) :
    {I | coeff I (ofXSeries (M1 := M1) g) ≠ 0}.Finite := by
  classical
  refine (h.image inlMultiIndex).subset fun I hI => ?_
  have hI' : (if ∀ r, I (Sum.inr r) = 0 then coeff (restrictX I) g else 0) ≠ 0 := hI
  by_cases hc : ∀ r, I (Sum.inr r) = 0
  · rw [if_pos hc] at hI'
    exact ⟨restrictX I, hI', inlMultiIndex_restrictX_of_inr_eq_zero I hc⟩
  · rw [if_neg hc] at hI'; exact absurd rfl hI'

end

section
variable {m M1 : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma one_le_radiusEpsWeight_inlMultiIndex {R ε : ℝ} (h1R : 1 ≤ R) (J : Fin m →₀ ℕ) : 1 ≤ radiusEpsWeight R ε (inlMultiIndex (M1 := M1) J) := by
  unfold radiusEpsWeight; rw [degreeY_inlMultiIndex, pow_zero, mul_one]; exact one_le_pow₀ h1R

lemma isRestricted_restrictYZero_of_memWeightedTate {R ε : ℝ} (h1R : 1 ≤ R) {f : MvPowerSeries (Fin m ⊕ Fin M1) E} (hf : MemWeightedTate R ε f) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (restrictYZero f) := by
  intro δ hδ
  refine ((hf δ hδ).preimage inlMultiIndex_injective.injOn).subset fun J hJ => ?_
  have hJ' : δ ≤ ‖coeff J (restrictYZero f)‖ := hJ
  show δ ≤ ‖coeff (inlMultiIndex J) f‖ * radiusEpsWeight R ε (inlMultiIndex J)
  rw [coeff_restrictYZero] at hJ'
  exact hJ'.trans (le_mul_of_one_le_right (norm_nonneg _) (one_le_radiusEpsWeight_inlMultiIndex h1R J))

lemma isRestricted_one {σ : Type} : Desingularization.NonarchimedeanAnalysis.IsRestricted (1 : MvPowerSeries σ E) := by
  classical
  intro δ hδ
  refine (Set.finite_singleton 0).subset fun J hJ => ?_
  have hJ' : δ ≤ ‖coeff J (1 : MvPowerSeries σ E)‖ := hJ
  by_contra h
  rw [MvPowerSeries.coeff_one, if_neg (by simpa using h), norm_zero] at hJ'
  linarith

lemma norm_coeff_X_sub_one_le {σ : Type} (s : σ) (J : σ →₀ ℕ) : ‖coeff J (X s - 1 : MvPowerSeries σ E)‖ ≤ 1 := by
  classical
  rw [map_sub, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [MvPowerSeries.coeff_X]; split_ifs <;> simp
  · rw [norm_neg, MvPowerSeries.coeff_one]; split_ifs <;> simp

lemma norm_coeff_mul_le {σ : Type} (f g : MvPowerSeries σ E) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ J, ‖coeff J f‖ ≤ A) (hg : ∀ J, ‖coeff J g‖ ≤ B) (J : σ →₀ ℕ) : ‖coeff J (f * g)‖ ≤ A * B := by
  classical
  rw [MvPowerSeries.coeff_mul]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hA hB) fun x _ => by
    rw [norm_mul]; exact mul_le_mul (hf _) (hg _) (norm_nonneg _) hA

noncomputable def truncNormGE {σ : Type} (g : MvPowerSeries σ E) (η : ℝ) : MvPowerSeries σ E := by
  classical exact fun J => if η ≤ ‖coeff J g‖ then coeff J g else 0

lemma finite_setOf_coeff_truncNormGE_ne_zero {σ : Type} {g : MvPowerSeries σ E} (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) {η : ℝ} (hη : 0 < η) :
    {J | coeff J (truncNormGE g η) ≠ 0}.Finite := by
  classical
  refine (hg η hη).subset fun J hJ => ?_
  have hJ' : (if η ≤ ‖coeff J g‖ then coeff J g else 0) ≠ 0 := hJ
  by_contra h
  exact hJ' (if_neg h)

lemma norm_coeff_sub_truncNormGE_le {σ : Type} (g : MvPowerSeries σ E) {η : ℝ} (hη : 0 ≤ η) (J : σ →₀ ℕ) :
    ‖coeff J (g - truncNormGE g η)‖ ≤ η := by
  classical
  rw [map_sub]
  show ‖coeff J g - (if η ≤ ‖coeff J g‖ then coeff J g else 0)‖ ≤ η
  split_ifs with h
  · simpa using hη
  · rw [sub_zero]; exact (not_le.1 h).le

variable {H : Type u} [NormedCommRing H] [IsUltrametricDist H]

lemma norm_evalTerm_map_le (h1 : ‖(1:H)‖ ≤ 1) (T₁ : E →+* H) (hT : ∀ y, ‖T₁ y‖ ≤ ‖y‖) (z : Fin m ⊕ Fin M1 → H)
    {R ε : ℝ} (hX : ∀ l, ‖z (Sum.inl l)‖ ≤ R) (hY : ∀ r, ‖z (Sum.inr r)‖ ≤ ε)
    (G : MvPowerSeries (Fin m ⊕ Fin M1) E) (I : Fin m ⊕ Fin M1 →₀ ℕ) :
    ‖evalTerm z (MvPowerSeries.map T₁ G) I‖ ≤ ‖coeff I G‖ * radiusEpsWeight R ε I := by
  unfold evalTerm; rw [MvPowerSeries.coeff_map]
  exact (norm_mul_le _ _).trans (mul_le_mul (hT _) (norm_finsuppProd_pow_le_radiusEpsWeight h1 z hX hY I) (norm_nonneg _)
    (norm_nonneg _))

variable [CompleteSpace H]

lemma summable_evalTerm_map_of_memWeightedTate (h1 : ‖(1:H)‖ ≤ 1) (T₁ : E →+* H) (hT : ∀ y, ‖T₁ y‖ ≤ ‖y‖) (z : Fin m ⊕ Fin M1 → H)
    {R ε : ℝ} (hX : ∀ l, ‖z (Sum.inl l)‖ ≤ R) (hY : ∀ r, ‖z (Sum.inr r)‖ ≤ ε)
    {G : MvPowerSeries (Fin m ⊕ Fin M1) E} (hG : MemWeightedTate R ε G) : Summable (evalTerm z (MvPowerSeries.map T₁ G)) :=
  summable_of_setOf_le_norm_finite fun δ hδ => (hG δ hδ).subset fun I hI =>
    (show δ ≤ ‖evalTerm z (MvPowerSeries.map T₁ G) I‖ from hI).trans (norm_evalTerm_map_le h1 T₁ hT z hX hY G I)

lemma summable_evalTerm_map_of_isRestricted {σ : Type} (T : E →+* H) (h1 : ‖(1:H)‖ ≤ 1) (hT : ∀ y, ‖T y‖ ≤ ‖y‖) (x : σ → H)
    (hx : ∀ l, ‖x l‖ ≤ 1) {g : MvPowerSeries σ E} (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) :
    Summable (evalTerm x (MvPowerSeries.map T g)) := by
  refine summable_of_setOf_le_norm_finite fun δ hδ => (hg δ hδ).subset fun I hI => ?_
  have hI' : δ ≤ ‖evalTerm x (MvPowerSeries.map T g) I‖ := hI
  show δ ≤ ‖coeff I g‖
  refine hI'.trans ?_
  unfold evalTerm; rw [MvPowerSeries.coeff_map]
  refine (norm_mul_le _ _).trans ?_
  refine (mul_le_mul_of_nonneg_right (hT _) (norm_nonneg _)).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) ((norm_finsuppProd_pow_le h1 x I).trans ?_)
  unfold Finsupp.prod
  exact Finset.prod_le_one₀ (fun _ _ => by positivity) fun i _ => pow_le_one₀ (norm_nonneg _) (hx i)

end

section
variable {p : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E] {κ : Type u} [Field κ]

lemma memWeightedTate_frameCoordInl {m M1 : ℕ} {R ε : ℝ} (l : Fin m) : MemWeightedTate R ε (frameCoordInl (E := E) (M1 := M1) l) := by
  unfold frameCoordInl; split_ifs
  · exact MemWeightedTate.one
  · exact MemWeightedTate.of_X _

lemma memWeightedTate_frameLinearForms {m M1 : ℕ} {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 ≤ ε) (M : Matrix (Fin m) (Fin m) E)
    (a : Matrix (Fin M1) (Fin m) E) (n : Fin m ⊕ Fin M1) : MemWeightedTate R ε (frameLinearForms M a n) := by
  have hl : ∀ l, MemWeightedTate R ε (∑ l', MvPowerSeries.C (M⁻¹ l l') * frameCoordInl (E := E) (M1 := M1) l') := fun l =>
    MemWeightedTate.sum hR hε _ _ fun l' _ => (MemWeightedTate.of_C _).mul hR hε (memWeightedTate_frameCoordInl l')
  cases n with
  | inl l => exact hl l
  | inr r => exact (MemWeightedTate.of_X _).add hR hε (MemWeightedTate.sum hR hε _ _ fun l _ => (MemWeightedTate.of_C _).mul hR hε (hl l))

lemma memWeightedTate_relationSeries (F : FrobeniusFiniteFrame p E κ) {R ε : ℝ} (h1R : 1 ≤ R) (hε : 0 ≤ ε) (hε1 : ε < 1) (hρ : F.ρ * R < 1)
    (i : Fin F.nf) : MemWeightedTate R ε (F.relationSeries i) := by
  have hR0 : (0:ℝ) ≤ R := by linarith
  unfold FrobeniusFiniteFrame.relationSeries
  generalize F.f i = P
  refine MvPolynomial.induction_on (motive := fun P => MemWeightedTate R ε (MvPolynomial.eval₂ F.alT (frameLinearForms F.M F.a) P)) P ?_ ?_ ?_
  · intro a; rw [MvPolynomial.eval₂_C]; exact (isWeightedRestricted_iff_memWeightedTate _ _ _).1 (F.alT_in R ε h1R hε hε1 hρ a)
  · intro P Q hP hQ; rw [MvPolynomial.eval₂_add]; exact hP.add hR0 hε hQ
  · intro P n hP; rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]; exact hP.mul hR0 hε (memWeightedTate_frameLinearForms hR0 hε _ _ n)

lemma memRelationIdealWithUnit_mono (F : FrobeniusFiniteFrame p E κ) {R R' ε : ℝ} (h0 : 0 ≤ R') (hRR : R' ≤ R) (hε : 0 ≤ ε)
    {G : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E} (h : F.MemRelationIdealWithUnit R ε G) : F.MemRelationIdealWithUnit R' ε G := by
  obtain ⟨q, q', q0, hq, hq', hq0, hG⟩ := h
  exact ⟨q, q', q0, fun i => (isWeightedRestricted_iff_memWeightedTate _ _ _).2 (((isWeightedRestricted_iff_memWeightedTate _ _ _).1 (hq i)).mono h0 hRR hε le_rfl),
    fun i => (isWeightedRestricted_iff_memWeightedTate _ _ _).2 (((isWeightedRestricted_iff_memWeightedTate _ _ _).1 (hq' i)).mono h0 hRR hε le_rfl),
    (isWeightedRestricted_iff_memWeightedTate _ _ _).2 (((isWeightedRestricted_iff_memWeightedTate _ _ _).1 hq0).mono h0 hRR hε le_rfl), hG⟩

end

lemma exists_radiusEpsWeight_coeff_le_of_restrictYZero_le {m M1 : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E] (D : MvPowerSeries (Fin m ⊕ Fin M1) E)
    {R ε : ℝ} (hR : 1 < R) (hε : 0 < ε) (hD : MemWeightedTate R ε D) (hk : ∀ J, ‖coeff J (restrictYZero D)‖ ≤ 1/2) :
    ∃ R' ε₀ : ℝ, 1 < R' ∧ R' ≤ R ∧ 0 < ε₀ ∧ ε₀ ≤ ε ∧ ∀ I, ‖coeff I D‖ * radiusEpsWeight R' ε₀ I ≤ 3/4 := by
  classical
  obtain ⟨B, hB, hBD⟩ := hD.exists_bound (by linarith) hε.le
  have hA := hD (1/4) (by norm_num)
  set N := hA.toFinset.sup degreeX
  have hev : ∀ᶠ r in 𝓝 (1:ℝ), r ^ N < 3/2 :=
    (continuous_pow N).continuousAt.eventually_lt continuousAt_const (by norm_num)
  obtain ⟨δ, hδ, hδr⟩ := Metric.eventually_nhds_iff.1 hev
  set R' := min R (1 + δ/2) with hR'def
  have hR'1 : 1 < R' := lt_min hR (by linarith)
  have hR'R : R' ≤ R := min_le_left _ _
  have hR'N : R' ^ N < 3/2 := by
    refine hδr ?_
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    have := min_le_right R (1 + δ/2)
    linarith
  set t := 1 / (2 * (B + 1)) with htdef
  have ht : 0 < t := by positivity
  have ht1 : t ≤ 1 := by
    rw [htdef, div_le_one (by positivity)]; linarith
  have hBt : B * t ≤ 1/2 := by
    rw [htdef, mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have hεt : ε * t ≤ ε := mul_le_of_le_one_right hε.le ht1
  refine ⟨R', ε * t, hR'1, hR'R, by positivity, hεt, fun I => ?_⟩
  by_cases hy : degreeY I = 0
  · have hI : inlMultiIndex (restrictX I) = I := inlMultiIndex_restrictX_of_inr_eq_zero I ((degreeY_eq_zero_iff I).1 hy)
    have hW' : radiusEpsWeight R' (ε * t) I = R' ^ degreeX I := by simp [radiusEpsWeight, hy]
    by_cases hA' : 1/4 ≤ ‖coeff I D‖ * radiusEpsWeight R ε I
    · have hmem : I ∈ hA.toFinset := by simpa using hA'
      have hdx : degreeX I ≤ N := Finset.le_sup hmem
      have hpow : R' ^ degreeX I ≤ 3/2 := (pow_le_pow_right₀ hR'1.le hdx).trans hR'N.le
      have hc : ‖coeff I D‖ ≤ 1/2 := by
        have := hk (restrictX I); rwa [coeff_restrictYZero, hI] at this
      rw [hW']
      calc ‖coeff I D‖ * R' ^ degreeX I ≤ 1/2 * (3/2) :=
            mul_le_mul hc hpow (by positivity) (by norm_num)
        _ = 3/4 := by norm_num
    · have h14 := not_le.1 hA'
      have hm : radiusEpsWeight R' (ε * t) I ≤ radiusEpsWeight R ε I := radiusEpsWeight_mono (by linarith) hR'R (by positivity) hεt I
      calc ‖coeff I D‖ * radiusEpsWeight R' (ε * t) I ≤ ‖coeff I D‖ * radiusEpsWeight R ε I :=
            mul_le_mul_of_nonneg_left hm (norm_nonneg _)
        _ ≤ 3/4 := by linarith
  · have hk1 : 1 ≤ degreeY I := Nat.one_le_iff_ne_zero.2 hy
    have h1 : R' ^ degreeX I ≤ R ^ degreeX I := pow_le_pow_left₀ (by linarith) hR'R _
    have h2 : t ^ degreeY I ≤ t := by
      calc t ^ degreeY I ≤ t ^ 1 := pow_le_pow_of_le_one ht.le ht1 hk1
        _ = t := pow_one t
    have hW' : radiusEpsWeight R' (ε * t) I ≤ radiusEpsWeight R ε I * t := by
      unfold radiusEpsWeight
      rw [mul_pow]
      calc R' ^ degreeX I * (ε ^ degreeY I * t ^ degreeY I) ≤ R ^ degreeX I * (ε ^ degreeY I * t) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity) (by positivity)
        _ = R ^ degreeX I * ε ^ degreeY I * t := by ring
    calc ‖coeff I D‖ * radiusEpsWeight R' (ε * t) I ≤ ‖coeff I D‖ * (radiusEpsWeight R ε I * t) :=
          mul_le_mul_of_nonneg_left hW' (norm_nonneg _)
      _ = (‖coeff I D‖ * radiusEpsWeight R ε I) * t := by ring
      _ ≤ B * t := mul_le_mul_of_nonneg_right (hBD I) ht.le
      _ ≤ 3/4 := by linarith

end ResidualIndependence.WeightedTateMembership

open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.WeightedTateMembership in
theorem existsTransferRadiusPIndepValues_of_existsIdempotent (p : ℕ) (hId : ExistsIdempotentPIndepValues.{u} p) : ExistsTransferRadiusPIndepValues.{u} p := by
  intro E Pf _ _ _ _ _ _ _ κ _ F ι x R ε hι hFV hInd hF0 hnorm hR hε hε1 hρ
  have hR0 : (0:ℝ) ≤ R := by linarith
  have h1R : (1:ℝ) ≤ R := hR.le
  obtain ⟨e, he, hev, hke⟩ := hId E Pf κ F ι x R ε hι hFV h1R hε hε1 hρ hInd hF0
  have heW : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.WeightedTateMembership.MemWeightedTate R ε e := (isWeightedRestricted_iff_memWeightedTate R ε e).1 he
  have h1eW : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.WeightedTateMembership.MemWeightedTate R ε (1 - e) := MemWeightedTate.one.sub hR0 hε.le heW
  have hkr : Desingularization.NonarchimedeanAnalysis.IsRestricted (restrictYZero (1 - e)) := isRestricted_restrictYZero_of_memWeightedTate h1R h1eW
  have hk0 : evalFrame ι x (restrictYZero (1 - e)) = 0 := by
    have hι' : ∀ y, ‖ι y‖ ≤ ‖y‖ := fun y => (hι y).le
    have hs1 := summable_evalTerm_map_of_isRestricted ι (by simp) hι' x hFV.2.1 (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.WeightedTateMembership.isRestricted_one (E := E) (σ := Fin F.m))
    have hs2 := summable_evalTerm_map_of_isRestricted ι (by simp) hι' x hFV.2.1 (isRestricted_restrictYZero_of_memWeightedTate h1R heW)
    have hev' : evalAtRing x (MvPowerSeries.map ι (restrictYZero e)) = 1 := hev
    show evalAtRing x (MvPowerSeries.map ι (restrictYZero (1 - e))) = 0
    rw [restrictYZero_sub, restrictYZero_one, map_sub, evalAtRing_sub x hs1 hs2, map_one, evalAtRing_one, hev', sub_self]
  obtain ⟨q, q0, hq, hq0, hkq⟩ := (hnorm _ hkr).1 hk0
  have hFYW : ∀ i, Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.WeightedTateMembership.MemWeightedTate R ε (F.relationSeries i) := fun i => memWeightedTate_relationSeries F h1R hε.le hε1 hρ i
  obtain ⟨B0, hB0, hB0F, hB0X⟩ : ∃ B0 : ℝ, 0 < B0 ∧ (∀ i J, ‖coeff J (F.relationsAtZero i)‖ ≤ B0) ∧
      ∀ J, ‖coeff J (X ⟨0, F.m_pos⟩ - 1 : MvPowerSeries (Fin F.m) E)‖ ≤ B0 := by
    choose B hB hBle using fun i => (hFYW i).exists_bound hR0 hε.le
    have hs0 : 0 ≤ ∑ i, B i := Finset.sum_nonneg fun j _ => (hB j).le
    refine ⟨1 + ∑ i, B i, by linarith, fun i J => ?_, fun J => ?_⟩
    · have h1 := hBle i (inlMultiIndex J)
      have hle : ‖coeff J (F.relationsAtZero i)‖ ≤ B i :=
        (le_mul_of_one_le_right (norm_nonneg _) (one_le_radiusEpsWeight_inlMultiIndex h1R J)).trans h1
      have : B i ≤ ∑ i, B i := Finset.single_le_sum (fun j _ => (hB j).le) (Finset.mem_univ i)
      linarith
    · have := norm_coeff_X_sub_one_le (E := E) (⟨0, F.m_pos⟩ : Fin F.m) J
      linarith
  set η : ℝ := 1 / (2 * B0) with hηdef
  have hη : 0 < η := by positivity
  have hηB : η * B0 = 1/2 := by rw [hηdef]; field_simp
  set qt : Fin F.nf → MvPowerSeries (Fin F.m) E := fun i => truncNormGE (q i) η
  set q0t : MvPowerSeries (Fin F.m) E := truncNormGE q0 η
  have hqtW : ∀ (R₁ ε₁ : ℝ) i, Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.WeightedTateMembership.MemWeightedTate R₁ ε₁ (ofXSeries (M1 := F.M1) (qt i)) :=
    fun R₁ ε₁ i => MemWeightedTate.of_finite (finite_coeff_ne_zero_ofXSeries _ (finite_setOf_coeff_truncNormGE_ne_zero (hq i) hη))
  have hq0tW : ∀ (R₁ ε₁ : ℝ), Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.WeightedTateMembership.MemWeightedTate R₁ ε₁ (ofXSeries (M1 := F.M1) q0t) :=
    fun R₁ ε₁ => MemWeightedTate.of_finite (finite_coeff_ne_zero_ofXSeries _ (finite_setOf_coeff_truncNormGE_ne_zero hq0 hη))
  have hX1W : ∀ (R₁ ε₁ : ℝ), 0 ≤ R₁ → 0 ≤ ε₁ →
      Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.WeightedTateMembership.MemWeightedTate R₁ ε₁ (X (Sum.inl ⟨0, F.m_pos⟩) - 1 : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E) :=
    fun R₁ ε₁ h0 h0' => (MemWeightedTate.of_X _).sub h0 h0' MemWeightedTate.one
  obtain ⟨P, hPdef⟩ : ∃ P : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E,
      P = ∑ i, ofXSeries (qt i) * F.relationSeries i + ofXSeries q0t * (X (Sum.inl ⟨0, F.m_pos⟩) - 1) := ⟨_, rfl⟩
  obtain ⟨D, hDdef⟩ : ∃ D : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E, D = (1 - e) - P := ⟨_, rfl⟩
  have hPW : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.WeightedTateMembership.MemWeightedTate R ε P := by
    rw [hPdef]
    exact (MemWeightedTate.sum hR0 hε.le _ _ fun i _ => (hqtW R ε i).mul hR0 hε.le (hFYW i)).add hR0 hε.le
      ((hq0tW R ε).mul hR0 hε.le (hX1W R ε hR0 hε.le))
  have hDW : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.WeightedTateMembership.MemWeightedTate R ε D := by rw [hDdef]; exact h1eW.sub hR0 hε.le hPW
  have hF0def : ∀ i, restrictYZero (F.relationSeries i) = F.relationsAtZero i := fun i => rfl
  have hkD : restrictYZero D = ∑ i, (q i - qt i) * F.relationsAtZero i + (q0 - q0t) * (X ⟨0, F.m_pos⟩ - 1) := by
    rw [hDdef, restrictYZero_sub, hkq, hPdef]
    simp only [restrictYZero_add, restrictYZero_sum, restrictYZero_mul, restrictYZero_ofXSeries, restrictYZero_sub, restrictYZero_X_inl, restrictYZero_one, hF0def]
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  have hk : ∀ J, ‖coeff J (restrictYZero D)‖ ≤ 1/2 := by
    intro J
    have hterm : ∀ i, ‖coeff J ((q i - qt i) * F.relationsAtZero i)‖ ≤ 1/2 := fun i => by
      rw [← hηB]
      exact norm_coeff_mul_le _ _ hη.le hB0.le (norm_coeff_sub_truncNormGE_le (q i) hη.le) (hB0F i) J
    have hlast : ‖coeff J ((q0 - q0t) * (X ⟨0, F.m_pos⟩ - 1 : MvPowerSeries (Fin F.m) E))‖ ≤ 1/2 := by
      rw [← hηB]
      exact norm_coeff_mul_le _ _ hη.le hB0.le (norm_coeff_sub_truncNormGE_le q0 hη.le) hB0X J
    rw [hkD, map_add, map_sum]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hlast)
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by norm_num) fun i _ => hterm i
  obtain ⟨R', ε₀, hR'1, hR'R, hε₀, hε₀ε, hDbd⟩ := exists_radiusEpsWeight_coeff_le_of_restrictYZero_le D hR hε hDW hk
  refine ⟨R', ε₀, hR'1, hR'R, hε₀, hε₀ε, ?_⟩
  intro H _ _ _ h1 _ T₁ z hT hzX hzY hkill G hG hGev
  have hR'0 : (0:ℝ) ≤ R' := by linarith
  have hmono : ∀ f : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E, Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.WeightedTateMembership.MemWeightedTate R ε f → Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.WeightedTateMembership.MemWeightedTate R' ε₀ f := fun f hf => hf.mono hR'0 hR'R hε₀.le hε₀ε
  have hS : ∀ f : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E, Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.WeightedTateMembership.MemWeightedTate R ε f → Summable (evalTerm z (MvPowerSeries.map T₁ f)) := fun f hf =>
    summable_evalTerm_map_of_memWeightedTate h1 T₁ hT z hzX hzY (hmono f hf)
  have hP : F.MemRelationIdealWithUnit R' ε P := by
    refine ⟨fun i => ofXSeries (qt i), fun _ => 0, ofXSeries q0t, fun i => (isWeightedRestricted_iff_memWeightedTate _ _ _).2 (hqtW R' ε i),
      fun _ => (isWeightedRestricted_iff_memWeightedTate _ _ _).2 MemWeightedTate.zero, (isWeightedRestricted_iff_memWeightedTate _ _ _).2 (hq0tW R' ε), ?_⟩
    rw [hPdef]; simp
  have hZP : evalAtRing z (MvPowerSeries.map T₁ P) = 0 := hkill P hP
  have hZe : evalAtRing z (MvPowerSeries.map T₁ e) = 1 - evalAtRing z (MvPowerSeries.map T₁ D) := by
    have h1e : (1 : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E) - e = D + P := by rw [hDdef, sub_add_cancel]
    have hA : evalAtRing z (MvPowerSeries.map T₁ (1 - e)) = evalAtRing z (MvPowerSeries.map T₁ D) := by
      rw [h1e, map_add, evalAtRing_add z (hS D hDW) (hS P hPW), hZP, add_zero]
    have hB : evalAtRing z (MvPowerSeries.map T₁ (1 - e)) = 1 - evalAtRing z (MvPowerSeries.map T₁ e) := by
      rw [map_sub, evalAtRing_sub z (hS 1 MemWeightedTate.one) (hS e heW), map_one, evalAtRing_one]
    rw [← hA, hB, sub_sub_cancel]
  have hZD : ‖evalAtRing z (MvPowerSeries.map T₁ D)‖ ≤ 3/4 :=
    norm_evalAtRing_le z _ (by norm_num) fun I =>
      (norm_evalTerm_map_le h1 T₁ hT z hzX hzY D I).trans (hDbd I)
  have hu : IsUnit (evalAtRing z (MvPowerSeries.map T₁ e)) := by
    have := (Units.oneSub (evalAtRing z (MvPowerSeries.map T₁ D)) (by linarith)).isUnit
    rwa [Units.val_oneSub, ← hZe] at this
  have hGW : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.WeightedTateMembership.MemWeightedTate R ε G := (isWeightedRestricted_iff_memWeightedTate R ε G).1 hG
  have heG : F.MemRelationIdealWithUnit R' ε (e * G) := memRelationIdealWithUnit_mono F hR'0 hR'R hε.le (hke G hG hGev)
  have hZeG : evalAtRing z (MvPowerSeries.map T₁ (e * G)) = 0 := hkill _ heG
  rw [map_mul, evalAtRing_mul z (hS e heW) (hS G hGW)] at hZeG
  exact (hu.mul_right_eq_zero).1 hZeG

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

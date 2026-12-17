import Desingularization.LogResolution.FFiniteResolution.GroundChange.FrameRelationSeries
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFiniteEquivalences
import Desingularization.LogResolution.IsometricExtensions.JacobianEvaluationBounds
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.AmbientFrame
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.WeightedNullSubring.CoeffNormBounded

section
variable {τ : Type} [DecidableEq τ] {H : Type u} [NormedField H] [IsUltrametricDist H]

def WeightedCoeffBounded (w : τ → ℝ) (f : MvPowerSeries τ H) (θ : ℝ) : Prop := ∀ e, ‖coeff e f‖ * monomialWeight w e ≤ θ

lemma norm_sum_mul_le {ι : Type*} (s : Finset ι) (g : ι → H) {c θ : ℝ} (hc : 0 ≤ c) (hθ : 0 ≤ θ)
    (h : ∀ i ∈ s, ‖g i‖ * c ≤ θ) : ‖∑ i ∈ s, g i‖ * c ≤ θ := by
  rcases hc.eq_or_lt with hc0 | hc0
  · rw [← hc0, mul_zero]; exact hθ
  · have : ‖∑ i ∈ s, g i‖ ≤ θ / c :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (div_nonneg hθ hc0.le)
        (fun i hi => (le_div_iff₀ hc0).2 (h i hi))
    exact (le_div_iff₀ hc0).1 this

variable {w : τ → ℝ}

lemma monomialWeight_zero : monomialWeight w (0 : τ →₀ ℕ) = 1 := by simp [monomialWeight]

lemma monomialWeight_single (i : τ) (n : ℕ) : monomialWeight w (Finsupp.single i n) = w i ^ n := by
  unfold monomialWeight; rw [Finsupp.prod_single_index (by simp)]

lemma weightedCoeffBounded_zero {θ : ℝ} (hθ : 0 ≤ θ) : WeightedCoeffBounded w (0 : MvPowerSeries τ H) θ := fun e => by simp [hθ]

lemma weightedCoeffBounded_add (hw : ∀ i, 0 ≤ w i) {f g : MvPowerSeries τ H} {θ : ℝ} (hf : WeightedCoeffBounded w f θ) (hg : WeightedCoeffBounded w g θ) :
    WeightedCoeffBounded w (f + g) θ := fun e => by
  rw [map_add]
  have h0 := monomialWeight_nonneg hw e
  calc ‖coeff e f + coeff e g‖ * monomialWeight w e ≤ max ‖coeff e f‖ ‖coeff e g‖ * monomialWeight w e :=
        mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) h0
    _ = max (‖coeff e f‖ * monomialWeight w e) (‖coeff e g‖ * monomialWeight w e) := max_mul_of_nonneg _ _ h0
    _ ≤ θ := max_le (hf e) (hg e)

lemma weightedCoeffBounded_sum (hw : ∀ i, 0 ≤ w i) {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries τ H) {θ : ℝ}
    (hθ : 0 ≤ θ) (h : ∀ i ∈ s, WeightedCoeffBounded w (f i) θ) : WeightedCoeffBounded w (∑ i ∈ s, f i) θ := fun e => by
  rw [map_sum]
  exact norm_sum_mul_le s _ (monomialWeight_nonneg hw e) hθ fun i hi => h i hi e

lemma weightedCoeffBounded_mul (hw : ∀ i, 0 ≤ w i) {f g : MvPowerSeries τ H} {a b : ℝ} (hf : WeightedCoeffBounded w f a) (hg : WeightedCoeffBounded w g b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : WeightedCoeffBounded w (f * g) (a * b) := fun e => by
  rw [coeff_mul]
  refine norm_sum_mul_le _ _ (monomialWeight_nonneg hw e) (mul_nonneg ha hb) fun q hq => ?_
  have he : q.1 + q.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
  rw [← he, monomialWeight_add, norm_mul]
  calc ‖coeff q.1 f‖ * ‖coeff q.2 g‖ * (monomialWeight w q.1 * monomialWeight w q.2)
      = (‖coeff q.1 f‖ * monomialWeight w q.1) * (‖coeff q.2 g‖ * monomialWeight w q.2) := by ring
    _ ≤ a * b := mul_le_mul (hf q.1) (hg q.2) (mul_nonneg (norm_nonneg _) (monomialWeight_nonneg hw _)) ha

lemma weightedCoeffBounded_one : WeightedCoeffBounded w (1 : MvPowerSeries τ H) 1 := fun e => by
  rw [coeff_one]
  split_ifs with h
  · subst h; simp [monomialWeight_zero]
  · simp

lemma weightedCoeffBounded_prod (hw : ∀ i, 0 ≤ w i) {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → MvPowerSeries τ H)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (h : ∀ i ∈ s, WeightedCoeffBounded w (f i) (a i)) :
    WeightedCoeffBounded w (∏ i ∈ s, f i) (∏ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (weightedCoeffBounded_one (w := w) (H := H))
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact weightedCoeffBounded_mul hw (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
      (ha i) (Finset.prod_nonneg fun j _ => ha j)

lemma weightedCoeffBounded_pow (hw : ∀ i, 0 ≤ w i) {f : MvPowerSeries τ H} {a : ℝ} (hf : WeightedCoeffBounded w f a) (ha : 0 ≤ a) (n : ℕ) :
    WeightedCoeffBounded w (f ^ n) (a ^ n) := by
  induction n with
  | zero => simpa using (weightedCoeffBounded_one (w := w) (H := H))
  | succ n ih => rw [pow_succ, pow_succ]; exact weightedCoeffBounded_mul hw ih hf (pow_nonneg ha n) ha

lemma weightedCoeffBounded_monomialPow {σ : Type} [DecidableEq σ] (hw : ∀ i, 0 ≤ w i) {z : σ → MvPowerSeries τ H} {θ : ℝ}
    (hθ : 0 ≤ θ) (hz : ∀ i, WeightedCoeffBounded w (z i) θ) (d : σ →₀ ℕ) : WeightedCoeffBounded w (monomialPow z d) (θ ^ d.degree) := by
  have e1 : θ ^ d.degree = ∏ i ∈ d.support, θ ^ d i := by
    rw [Finset.prod_pow_eq_pow_sum]; rfl
  rw [e1]
  exact weightedCoeffBounded_prod hw _ _ _ (fun i => pow_nonneg hθ _) fun i _ => weightedCoeffBounded_pow hw (hz i) hθ _

lemma weightedCoeffBounded_C_mul_X (hw : ∀ i, 0 ≤ w i) (c : H) (i : τ) : WeightedCoeffBounded w (C c * X i : MvPowerSeries τ H) (‖c‖ * w i) := fun e => by
  rw [coeff_C_mul, coeff_X]
  split_ifs with h
  · subst h; rw [mul_one, monomialWeight_single, pow_one]
  · rw [mul_zero, norm_zero, zero_mul]; exact mul_nonneg (norm_nonneg _) (hw i)

lemma weightedCoeffBounded_X (hw : ∀ i, 0 ≤ w i) (i : τ) : WeightedCoeffBounded w (X i : MvPowerSeries τ H) (w i) := fun e => by
  rw [coeff_X]
  split_ifs with h
  · subst h; rw [norm_one, one_mul, monomialWeight_single, pow_one]
  · rw [norm_zero, zero_mul]; exact hw i

lemma weightedCoeffBounded_mono {f : MvPowerSeries τ H} {a b : ℝ} (h : WeightedCoeffBounded w f a) (hab : a ≤ b) : WeightedCoeffBounded w f b :=
  fun e => (h e).trans hab

end

section
variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [DecidableEq τ] {H : Type u} [NormedField H]
  [IsUltrametricDist H]

lemma prod_pow_eq_monomialPow (Z : σ → MvPowerSeries τ H) (d : σ →₀ ℕ) : (d.prod fun s e => Z s ^ e) = monomialPow Z d := rfl

lemma norm_coeff_subst_mul_monomialWeight_le (Z : σ → MvPowerSeries τ H) (hZ : HasSubst Z) {w : τ → ℝ} (hw : ∀ i, 0 ≤ w i)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hZw : ∀ s, WeightedCoeffBounded w (Z s) θ) (hZd : ∀ s, TotalDegreeLE (Z s) 1)
    (f : MvPowerSeries σ H) (hf : ∀ d, ‖coeff d f‖ ≤ 1) (e : τ →₀ ℕ) :
    ‖coeff e (subst Z f)‖ * monomialWeight w e ≤ θ ^ e.degree := by
  rw [coeff_subst hZ, finsum_eq_sum _ (coeff_subst_finite hZ f e)]
  refine norm_sum_mul_le _ _ (monomialWeight_nonneg hw e) (pow_nonneg hθ0 _) fun d _ => ?_
  rw [prod_pow_eq_monomialPow, smul_eq_mul, norm_mul, mul_assoc]
  by_cases h0 : coeff e (monomialPow Z d) = 0
  · rw [h0, norm_zero, zero_mul, mul_zero]; exact pow_nonneg hθ0 _
  · have hdeg : e.degree ≤ d.degree := totalDegreeLE_monomialPow hZd d e h0
    calc ‖coeff d f‖ * (‖coeff e (monomialPow Z d)‖ * monomialWeight w e) ≤ 1 * θ ^ d.degree :=
          mul_le_mul (hf d) (weightedCoeffBounded_monomialPow hw hθ0 hZw d e) (mul_nonneg (norm_nonneg _) (monomialWeight_nonneg hw e)) zero_le_one
      _ = θ ^ d.degree := one_mul _
      _ ≤ θ ^ e.degree := pow_le_pow_of_le_one hθ0 hθ1 hdeg

lemma coeff_zero_monomialPow (Z : σ → MvPowerSeries τ H) (hZ0 : ∀ s, constantCoeff (Z s) = 0) (d : σ →₀ ℕ) :
    coeff 0 (monomialPow Z d) = if d = 0 then 1 else 0 := by
  split_ifs with hd
  · subst hd; simp [monomialPow]
  · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 hd
    rw [coeff_zero_eq_constantCoeff_apply, monomialPow, Finsupp.prod, map_prod]
    exact Finset.prod_eq_zero hi (by rw [map_pow, hZ0, zero_pow (Finsupp.mem_support_iff.1 hi)])

lemma coeff_zero_subst (Z : σ → MvPowerSeries τ H) (hZ : HasSubst Z) (hZ0 : ∀ s, constantCoeff (Z s) = 0)
    (f : MvPowerSeries σ H) : coeff 0 (subst Z f) = constantCoeff f := by
  rw [coeff_subst hZ, finsum_eq_single _ 0]
  · rw [prod_pow_eq_monomialPow, coeff_zero_monomialPow Z hZ0, if_pos rfl, smul_eq_mul, mul_one, coeff_zero_eq_constantCoeff_apply]
  · intro d hd
    rw [prod_pow_eq_monomialPow, coeff_zero_monomialPow Z hZ0, if_neg hd, smul_zero]

end

lemma monomialWeight_elim {m M1 : ℕ} (a b : ℝ) (I : Fin m ⊕ Fin M1 →₀ ℕ) :
    monomialWeight (Sum.elim (fun _ : Fin m => a) (fun _ : Fin M1 => b)) I =
      a ^ (I.sum fun i n => Sum.elim (fun _ => n) (fun _ => 0) i) *
        b ^ (I.sum fun i n => Sum.elim (fun _ => 0) (fun _ => n) i) := by
  unfold monomialWeight Finsupp.prod Finsupp.sum
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases i <;> simp

lemma monomialWeight_const_one {τ : Type} [DecidableEq τ] (I : τ →₀ ℕ) : monomialWeight (fun _ : τ => (1 : ℝ)) I = 1 := by
  simp [monomialWeight, Finsupp.prod]

section
variable {p : ℕ} [hp : Fact p.Prime] {E κ M1 : Type u} [NormedField E] [IsUltrametricDist E] [CharP E p]
  [Field κ] [NormedField M1] [IsUltrametricDist M1] (F : FrobeniusFiniteFrame p E κ)

noncomputable def taylorMap : κ →+* MvPowerSeries (Fin F.e0 ⊕ Fin F.e'') κ :=
  haveI : CharP κ p := F.al.charP F.al.injective p
  (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.existsUniqueTaylorMap p κ (Sum.elim F.s0 F.ss) ((Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.isPBasis_iff_isPBasis p _).1 F.pbst)).exists.choose

lemma taylorMap_spec : (∀ i, taylorMap F (Sum.elim F.s0 F.ss i) =
      algebraMap κ (MvPowerSeries (Fin F.e0 ⊕ Fin F.e'') κ) (Sum.elim F.s0 F.ss i) + X i) ∧
    ∀ g, constantCoeff (taylorMap F g) = g :=
  haveI : CharP κ p := F.al.charP F.al.injective p
  (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.existsUniqueTaylorMap p κ (Sum.elim F.s0 F.ss)
    ((Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.isPBasis_iff_isPBasis p _).1 F.pbst)).exists.choose_spec

lemma map_taylorMap_pBasis (al' : κ →+* M1) (i : Fin F.e0 ⊕ Fin F.e'') :
    MvPowerSeries.map al' (taylorMap F (Sum.elim F.s0 F.ss i)) = C (al' (Sum.elim F.s0 F.ss i)) + X i := by
  rw [(taylorMap_spec F).1 i, map_add, MvPowerSeries.map_X, MvPowerSeries.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, MvPowerSeries.map_C]

noncomputable def shiftPoint (ze' : Fin F.e'' → Fin F.m → M1) : Fin F.e0 ⊕ Fin F.e'' → M1 :=
  Sum.elim 0 (fun b => ze' b ⟨0, F.m_pos⟩)

lemma norm_shiftPoint_le {ze' : Fin F.e'' → Fin F.m → M1} {ρ' : ℝ} (hρ0 : 0 ≤ ρ') (hze : ∀ b l, ‖ze' b l‖ ≤ ρ')
    (s : Fin F.e0 ⊕ Fin F.e'') : ‖shiftPoint F ze' s‖ ≤ ρ' := by
  rcases s with i | b
  · simp [shiftPoint, hρ0]
  · exact hze b _

lemma hasBoundedCoeffs_map_taylorMap (al' : κ →+* M1) (hal : ∀ c, ‖al' c‖ ≤ 1) (c : κ) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (MvPowerSeries.map al' (taylorMap F c)) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_of_norm_coeff_le (C := 1) fun I => by rw [coeff_map]; exact hal _

variable [CompleteSpace M1]

noncomputable def anchorTaylorShift (al' : κ →+* M1) (hal : ∀ c, ‖al' c‖ ≤ 1) (ze' : Fin F.e'' → Fin F.m → M1)
    (hpt : ∀ s, ‖shiftPoint F ze' s‖ < 1) : κ →+* M1 :=
  letI : LinearOrder (Fin F.e0 ⊕ Fin F.e'') := LinearOrder.lift' finSumFinEquiv finSumFinEquiv.injective
  (evalRingHomBounded hpt).comp (((MvPowerSeries.map al').comp (taylorMap F)).codRestrict (boundedSubring _ M1)
    (hasBoundedCoeffs_map_taylorMap F al' hal))

variable (al' : κ →+* M1) (hal : ∀ c, ‖al' c‖ ≤ 1) (ze' : Fin F.e'' → Fin F.m → M1)
  (hpt : ∀ s, ‖shiftPoint F ze' s‖ < 1)

lemma anchorTaylorShift_apply (c : κ) :
    anchorTaylorShift F al' hal ze' hpt c = Desingularization.NonarchimedeanAnalysis.evalTsum (shiftPoint F ze') (MvPowerSeries.map al' (taylorMap F c)) := rfl

lemma anchorTaylorShift_pBasis (i : Fin F.e0 ⊕ Fin F.e'') :
    anchorTaylorShift F al' hal ze' hpt (Sum.elim F.s0 F.ss i) = al' (Sum.elim F.s0 F.ss i) + shiftPoint F ze' i := by
  letI : LinearOrder (Fin F.e0 ⊕ Fin F.e'') := LinearOrder.lift' finSumFinEquiv finSumFinEquiv.injective
  rw [anchorTaylorShift_apply, map_taylorMap_pBasis, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hpt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]

lemma norm_anchorTaylorShift_le_one (c : κ) : ‖anchorTaylorShift F al' hal ze' hpt c‖ ≤ 1 := by
  letI : LinearOrder (Fin F.e0 ⊕ Fin F.e'') := LinearOrder.lift' finSumFinEquiv finSumFinEquiv.injective
  rw [anchorTaylorShift_apply]
  refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun s => (hpt s).le) _ (hasBoundedCoeffs_map_taylorMap F al' hal c)).trans ?_
  exact ciSup_le fun I => by rw [coeff_map]; exact hal _

lemma norm_anchorTaylorShift_sub_le {ρ' : ℝ} (hρ0 : 0 ≤ ρ') (hρ1 : ρ' ≤ 1) (hpt' : ∀ s, ‖shiftPoint F ze' s‖ ≤ ρ') (c : κ) :
    ‖anchorTaylorShift F al' hal ze' hpt c - al' c‖ ≤ ρ' := by
  letI : LinearOrder (Fin F.e0 ⊕ Fin F.e'') := LinearOrder.lift' finSumFinEquiv finSumFinEquiv.injective
  have h := norm_evalTsum_sub_constantCoeff_le hρ0 hρ1 hpt' hpt (hasBoundedCoeffs_map_taylorMap F al' hal c) zero_le_one
    (fun I _ => by rw [coeff_map]; exact hal _)
  rw [MvPowerSeries.constantCoeff_map, (taylorMap_spec F).2, one_mul] at h
  rw [anchorTaylorShift_apply]; exact h

end

section
variable {p : ℕ} {E κ M1 : Type u} [NormedField E] [IsUltrametricDist E]
  [Field κ] [NormedField M1] [IsUltrametricDist M1] (F : FrobeniusFiniteFrame p E κ)

noncomputable def yPart (j : Fin F.m ⊕ Fin F.M1) : MvPowerSeries (Fin F.m ⊕ Fin F.M1) M1 :=
  Sum.elim (fun _ => 0) (fun r => X (Sum.inr r)) j

noncomputable def linearForm (ze' : Fin F.e'' → Fin F.m → M1) (b : Fin F.e'') : MvPowerSeries (Fin F.m ⊕ Fin F.M1) M1 :=
  yPart F (F.ssIdx b) + ∑ l : Fin F.m, if (l : ℕ) = 0 then 0 else C (ze' b l) * X (Sum.inl l)

noncomputable def substFamily (ze' : Fin F.e'' → Fin F.m → M1) :
    Fin F.e0 ⊕ Fin F.e'' → MvPowerSeries (Fin F.m ⊕ Fin F.M1) M1 :=
  Sum.elim (fun _ => 0) (linearForm F ze')

variable (ze' : Fin F.e'' → Fin F.m → M1)

lemma constantCoeff_yPart (j : Fin F.m ⊕ Fin F.M1) : constantCoeff (yPart (M1 := M1) F j) = 0 := by
  rcases j with l | r <;> simp [yPart]

lemma constantCoeff_substFamily (s : Fin F.e0 ⊕ Fin F.e'') : constantCoeff (substFamily F ze' s) = 0 := by
  rcases s with i | b
  · simp [substFamily]
  · simp only [substFamily, Sum.elim_inr, linearForm, map_add, map_sum, constantCoeff_yPart, zero_add]
    refine Finset.sum_eq_zero fun l _ => ?_
    split_ifs <;> simp

lemma hasSubst_substFamily : HasSubst (substFamily F ze') :=
  hasSubst_of_constantCoeff_zero (constantCoeff_substFamily F ze')

lemma totalDegreeLE_substFamily (s : Fin F.e0 ⊕ Fin F.e'') : TotalDegreeLE (substFamily F ze' s) 1 := by
  have h0 : TotalDegreeLE (0 : MvPowerSeries (Fin F.m ⊕ Fin F.M1) M1) 1 := by simpa using totalDegreeLE_C (τ := Fin F.m ⊕ Fin F.M1) (0 : M1) 1
  rcases s with i | b
  · exact h0
  · refine totalDegreeLE_add ?_ (totalDegreeLE_sum _ _ fun l _ => ?_)
    · rcases h : F.ssIdx b with l | r
      · simp only [yPart, h, Sum.elim_inl]; exact h0
      · simp only [yPart, h, Sum.elim_inr]; exact totalDegreeLE_X _
    · split_ifs
      · exact h0
      · simpa using totalDegreeLE_mul (totalDegreeLE_C (ze' b l) 0) (totalDegreeLE_X (Sum.inl l))

lemma weightedCoeffBounded_substFamily {w : Fin F.m ⊕ Fin F.M1 → ℝ} (hw : ∀ i, 0 ≤ w i) {ρ' θ : ℝ} (hθ : 0 ≤ θ)
    (hze : ∀ b l, ‖ze' b l‖ ≤ ρ') (hX : ∀ l, ρ' * w (Sum.inl l) ≤ θ) (hY : ∀ r, w (Sum.inr r) ≤ θ)
    (s : Fin F.e0 ⊕ Fin F.e'') : WeightedCoeffBounded w (substFamily F ze' s) θ := by
  rcases s with i | b
  · exact weightedCoeffBounded_zero hθ
  · refine weightedCoeffBounded_add hw ?_ (weightedCoeffBounded_sum hw _ _ hθ fun l _ => ?_)
    · rcases h : F.ssIdx b with l | r
      · simp only [yPart, h, Sum.elim_inl]; exact weightedCoeffBounded_zero hθ
      · simp only [yPart, h, Sum.elim_inr]; exact weightedCoeffBounded_mono (weightedCoeffBounded_X hw _) (hY r)
    · split_ifs
      · exact weightedCoeffBounded_zero hθ
      · exact weightedCoeffBounded_mono (weightedCoeffBounded_C_mul_X hw _ _) ((mul_le_mul_of_nonneg_right (hze b l) (hw _)).trans (hX l))

variable {F}

lemma vecMul_single_zero_eq (Bm : Matrix (Fin F.m) (Fin F.m) M1) (htri : ∀ a l, a < l → Bm a l = 0)
    (h00 : Bm ⟨0, F.m_pos⟩ ⟨0, F.m_pos⟩ = 1) :
    Matrix.vecMul (Pi.single ⟨0, F.m_pos⟩ 1 : Fin F.m → M1) Bm = Pi.single ⟨0, F.m_pos⟩ 1 := by
  funext l
  simp only [Matrix.vecMul, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  split_ifs with h
  · subst h; exact h00
  · exact htri _ _ (by rw [Fin.lt_def]; exact Nat.pos_of_ne_zero fun h' => h (Fin.ext h'))

lemma vecMul_single_zero_inv_eq (Bm : Matrix (Fin F.m) (Fin F.m) M1) (hdet : IsUnit Bm.det)
    (htri : ∀ a l, a < l → Bm a l = 0) (h00 : Bm ⟨0, F.m_pos⟩ ⟨0, F.m_pos⟩ = 1) :
    Matrix.vecMul (Pi.single ⟨0, F.m_pos⟩ 1 : Fin F.m → M1) Bm⁻¹ = Pi.single ⟨0, F.m_pos⟩ 1 := by
  conv_lhs => rw [← vecMul_single_zero_eq Bm htri h00]
  rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one]

lemma vecMul_single_one_apply (Bm : Matrix (Fin F.m) (Fin F.m) M1) (l l' : Fin F.m) :
    Matrix.vecMul (Pi.single l 1 : Fin F.m → M1) Bm l' = Bm l l' := by
  simp [Matrix.vecMul, dotProduct, Pi.single_apply]

lemma frameLinearForms_eq (Bm : Matrix (Fin F.m) (Fin F.m) M1) (a' : Matrix (Fin F.M1) (Fin F.m) M1)
    (j : Fin F.m ⊕ Fin F.M1) :
    frameLinearForms Bm a' j = yPart F j + ∑ l', C (Matrix.vecMul (Sum.elim (fun l => (Pi.single l 1 : Fin F.m → M1))
      (fun r => a' r) j) Bm⁻¹ l') * frameCoordInl l' := by
  rcases j with l | r
  · simp only [frameLinearForms, yPart, Sum.elim_inl, zero_add, vecMul_single_one_apply]
  · simp only [frameLinearForms, yPart, Sum.elim_inr]
    congr 1
    simp only [Matrix.vecMul, dotProduct, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

lemma frameLinearForms_coordPBasisIndex (Bm : Matrix (Fin F.m) (Fin F.m) M1) (hdet : IsUnit Bm.det) (htri : ∀ a l, a < l → Bm a l = 0)
    (h00 : Bm ⟨0, F.m_pos⟩ ⟨0, F.m_pos⟩ = 1) (al' : κ →+* M1) (a' : Matrix (Fin F.M1) (Fin F.m) M1)
    (hrow : ∀ b, Sum.elim (fun l => (Pi.single l 1 : Fin F.m → M1)) (fun r => a' r) (F.ssIdx b) -
        al' (F.ss b) • (Pi.single ⟨0, F.m_pos⟩ 1 : Fin F.m → M1) = Matrix.vecMul (ze' b) Bm) (b : Fin F.e'') :
    frameLinearForms Bm a' (F.ssIdx b) = C (al' (F.ss b) + ze' b ⟨0, F.m_pos⟩) + linearForm F ze' b := by
  have hv : Matrix.vecMul (Sum.elim (fun l => (Pi.single l 1 : Fin F.m → M1)) (fun r => a' r) (F.ssIdx b)) Bm⁻¹ =
      ze' b + al' (F.ss b) • (Pi.single ⟨0, F.m_pos⟩ 1 : Fin F.m → M1) := by
    rw [sub_eq_iff_eq_add.mp (hrow b), Matrix.add_vecMul, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet,
      Matrix.vecMul_one, Matrix.smul_vecMul, vecMul_single_zero_inv_eq Bm hdet htri h00]
  rw [frameLinearForms_eq, hv, linearForm, add_left_comm]
  congr 1
  have hterm : ∀ l' : Fin F.m, C ((ze' b + al' (F.ss b) • (Pi.single ⟨0, F.m_pos⟩ 1 : Fin F.m → M1)) l') *
      (frameCoordInl l' : MvPowerSeries (Fin F.m ⊕ Fin F.M1) M1) =
      (if l' = ⟨0, F.m_pos⟩ then C (al' (F.ss b) + ze' b ⟨0, F.m_pos⟩) else 0) +
        (if (l' : ℕ) = 0 then 0 else C (ze' b l') * X (Sum.inl l')) := by
    intro l'
    by_cases h : (l' : ℕ) = 0
    · have hl : l' = ⟨0, F.m_pos⟩ := Fin.ext h
      subst hl
      simp [frameCoordInl, add_comm]
    · have hl : l' ≠ ⟨0, F.m_pos⟩ := fun h' => h (by rw [h'])
      simp [frameCoordInl, h, hl, Pi.single_apply]
  rw [Finset.sum_congr rfl fun l' _ => hterm l', Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

end

section
variable {p : ℕ} [hp : Fact p.Prime] {E κ M1 : Type u} [NormedField E] [IsUltrametricDist E] [CharP E p]
  [Field κ] [NormedField M1] [IsUltrametricDist M1] [CompleteSpace M1] (F : FrobeniusFiniteFrame p E κ)
  (al' : κ →+* M1) (hal : ∀ c, ‖al' c‖ ≤ 1) (ze' : Fin F.e'' → Fin F.m → M1)
  (hpt : ∀ s, ‖shiftPoint F ze' s‖ < 1)

noncomputable def anchorSeries : κ →+* MvPowerSeries (Fin F.m ⊕ Fin F.M1) M1 :=
  ((substAlgHom (R := M1) (S := M1) (hasSubst_substFamily F ze')).toRingHom).comp
    ((MvPowerSeries.map (anchorTaylorShift F al' hal ze' hpt)).comp (taylorMap F))

lemma anchorSeries_apply (c : κ) : anchorSeries F al' hal ze' hpt c =
    subst (substFamily F ze') (MvPowerSeries.map (anchorTaylorShift F al' hal ze' hpt) (taylorMap F c)) := by
  simp [anchorSeries]

lemma anchorSeries_pBasis (i : Fin F.e0 ⊕ Fin F.e'') : anchorSeries F al' hal ze' hpt (Sum.elim F.s0 F.ss i) =
    C (anchorTaylorShift F al' hal ze' hpt (Sum.elim F.s0 F.ss i)) + substFamily F ze' i := by
  rw [anchorSeries_apply, map_taylorMap_pBasis, subst_add (hasSubst_substFamily F ze'), subst_C, subst_X (hasSubst_substFamily F ze')]

lemma anchorSeries_constPBasis (i : Fin F.e0) : anchorSeries F al' hal ze' hpt (F.s0 i) = C (al' (F.s0 i)) := by
  have h := anchorSeries_pBasis F al' hal ze' hpt (Sum.inl i)
  rw [anchorTaylorShift_pBasis] at h
  simpa [substFamily, shiftPoint] using h

lemma anchorSeries_coordPBasis (i : Fin F.e'') : anchorSeries F al' hal ze' hpt (F.ss i) =
    C (al' (F.ss i) + ze' i ⟨0, F.m_pos⟩) + linearForm F ze' i := by
  have h := anchorSeries_pBasis F al' hal ze' hpt (Sum.inr i)
  rw [anchorTaylorShift_pBasis] at h
  simpa [substFamily, shiftPoint] using h

lemma norm_coeff_map_taylorMap_le_one (c : κ) (d : Fin F.e0 ⊕ Fin F.e'' →₀ ℕ) :
    ‖coeff d (MvPowerSeries.map (anchorTaylorShift F al' hal ze' hpt) (taylorMap F c))‖ ≤ 1 := by
  rw [coeff_map]; exact norm_anchorTaylorShift_le_one F al' hal ze' hpt _

variable {ρ' : ℝ} (hρ0 : 0 ≤ ρ') (hρ1 : ρ' < 1) (hze : ∀ b l, ‖ze' b l‖ ≤ ρ')
include hρ0 hρ1 hze

lemma norm_coeff_anchorSeries_le_one (c : κ) (I : Fin F.m ⊕ Fin F.M1 →₀ ℕ) : ‖coeff I (anchorSeries F al' hal ze' hpt c)‖ ≤ 1 := by
  have hw : ∀ i : Fin F.m ⊕ Fin F.M1, (0 : ℝ) ≤ (fun _ => (1 : ℝ)) i := fun _ => zero_le_one
  have h := norm_coeff_subst_mul_monomialWeight_le (substFamily F ze') (hasSubst_substFamily F ze') hw zero_le_one le_rfl
    (weightedCoeffBounded_substFamily F ze' hw zero_le_one hze (fun l => by simpa using hρ1.le) (fun r => le_rfl))
    (totalDegreeLE_substFamily F ze') _ (norm_coeff_map_taylorMap_le_one F al' hal ze' hpt c) I
  rw [monomialWeight_const_one, mul_one, one_pow] at h
  rw [anchorSeries_apply]; exact h

lemma norm_coeff_anchorSeries_mul_monomialWeight_le (R ε : ℝ) (hR : 1 ≤ R) (hε : 0 ≤ ε) (c : κ) (I : Fin F.m ⊕ Fin F.M1 →₀ ℕ) :
    ‖coeff I (anchorSeries F al' hal ze' hpt c)‖ * monomialWeight (Sum.elim (fun _ : Fin F.m => R) (fun _ : Fin F.M1 => ε)) I ≤
      (max (ρ' * R) ε) ^ I.degree ∨ max (ρ' * R) ε > 1 := by
  by_cases hθ1 : max (ρ' * R) ε ≤ 1
  · left
    have hw : ∀ i : Fin F.m ⊕ Fin F.M1, 0 ≤ Sum.elim (fun _ : Fin F.m => R) (fun _ : Fin F.M1 => ε) i := by
      rintro (l | r)
      · exact zero_le_one.trans hR
      · exact hε
    have hθ0 : 0 ≤ max (ρ' * R) ε := le_max_of_le_right hε
    have h := norm_coeff_subst_mul_monomialWeight_le (substFamily F ze') (hasSubst_substFamily F ze') hw hθ0 hθ1
      (weightedCoeffBounded_substFamily F ze' hw hθ0 hze (fun l => le_max_left _ _) (fun r => le_max_right _ _))
      (totalDegreeLE_substFamily F ze') _ (norm_coeff_map_taylorMap_le_one F al' hal ze' hpt c) I
    rw [anchorSeries_apply]; exact h
  · right; exact not_le.mp hθ1

lemma exists_weighted_norm_coeff_anchorSeries_sub_lt_one (R ε : ℝ) (hR : 1 ≤ R) (hε : 0 ≤ ε) (hε1 : ε < 1) (hρR : ρ' * R < 1) :
    ∃ r : ℝ, r < 1 ∧ ∀ c (I : Fin F.m ⊕ Fin F.M1 →₀ ℕ),
      ‖coeff I (anchorSeries F al' hal ze' hpt c - C (al' c))‖ * R ^ (I.sum fun i n => Sum.elim (fun _ => n) (fun _ => 0) i) *
        ε ^ (I.sum fun i n => Sum.elim (fun _ => 0) (fun _ => n) i) ≤ r := by
  set θ := max (ρ' * R) ε with hθ
  have hθ1 : θ < 1 := max_lt hρR hε1
  have hθ0 : 0 ≤ θ := le_max_of_le_right hε
  refine ⟨max ρ' θ, max_lt hρ1 hθ1, fun c I => ?_⟩
  rw [mul_assoc, ← monomialWeight_elim]
  by_cases hI : I = 0
  · subst hI
    rw [monomialWeight_zero, mul_one, map_sub, coeff_C, if_pos rfl, anchorSeries_apply,
      coeff_zero_subst _ (hasSubst_substFamily F ze') (constantCoeff_substFamily F ze'), MvPowerSeries.constantCoeff_map,
      (taylorMap_spec F).2]
    exact (norm_anchorTaylorShift_sub_le F al' hal ze' hpt hρ0 hρ1.le (norm_shiftPoint_le F hρ0 hze) c).trans (le_max_left _ _)
  · rw [map_sub, coeff_C, if_neg hI, sub_zero]
    rcases norm_coeff_anchorSeries_mul_monomialWeight_le F al' hal ze' hpt hρ0 hρ1 hze R ε hR hε c I with h | h
    · refine h.trans ((pow_le_of_le_one hθ0 hθ1.le ?_).trans (le_max_right _ _))
      exact fun h0 => hI ((Finsupp.degree_eq_zero_iff I).1 h0)
    · exact absurd h (not_lt.2 hθ1.le)

lemma isWeightedRestricted_anchorSeries (R ε : ℝ) (hR : 1 ≤ R) (hε : 0 ≤ ε) (hε1 : ε < 1) (hρR : ρ' * R < 1) (c : κ) :
    IsWeightedRestricted R ε (anchorSeries F al' hal ze' hpt c) := by
  set θ := max (ρ' * R) ε with hθ
  have hθ1 : θ < 1 := max_lt hρR hε1
  intro δ hδ
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ hθ1
  refine (Finsupp.finite_of_degree_le n).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq] at hI ⊢
  rw [mul_assoc, ← monomialWeight_elim] at hI
  rcases norm_coeff_anchorSeries_mul_monomialWeight_le F al' hal ze' hpt hρ0 hρ1 hze R ε hR hε c I with h | h
  · by_contra hlt
    rw [not_le] at hlt
    have h1 : θ ^ I.degree ≤ θ ^ n :=
      pow_le_pow_of_le_one (le_max_of_le_right hε) hθ1.le hlt.le
    have : δ ≤ θ ^ n := hI.trans ((show ‖coeff I (anchorSeries F al' hal ze' hpt c)‖ * _ ≤ _ from h).trans h1)
    linarith
  · exact absurd h (not_lt.2 hθ1.le)

end

section
variable {p : ℕ} [hp : Fact p.Prime] {E κ M1 : Type u} [NormedField E] [IsUltrametricDist E] [CharP E p]
  [Field κ] [NormedField M1] [IsUltrametricDist M1] [CompleteSpace M1] (F : FrobeniusFiniteFrame p E κ)

lemma isUnit_det_of_lowerTriangular {m : ℕ} (Bm : Matrix (Fin m) (Fin m) M1) (htri : ∀ a l, a < l → Bm a l = 0)
    (hd : ∀ a, Bm a a ≠ 0) : IsUnit Bm.det := by
  rw [isUnit_iff_ne_zero, Matrix.det_of_isLowerTriangular Bm (fun i j h => htri i j (OrderDual.toDual_lt_toDual.mp h))]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i

noncomputable def shiftedFrame (P' : Subfield M1) (hperf : ∀ x ∈ P', ∃ y ∈ P', y ^ p = x)
    (honto : ∀ ρ : ℝ, 0 ≤ ρ → ∃ x ∈ P', ‖x‖ = ρ) {j' : ℕ} (u' : Fin j' → M1) (hopb : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u')
    (Bm : Matrix (Fin F.m) (Fin F.m) M1) (hdiag : ∀ a, Bm a a ∈ P' ∧ Bm a a ≠ 0)
    (htri : ∀ a l, a < l → Bm a l = 0) (h00 : Bm ⟨0, F.m_pos⟩ ⟨0, F.m_pos⟩ = 1)
    (al' : κ →+* M1) (hal : ∀ c, ‖al' c‖ ≤ 1) (a' : Matrix (Fin F.M1) (Fin F.m) M1)
    (ht_row : ∀ i (l : Fin F.m), (l : ℕ) ≠ 0 → a' (F.tIdx i) l = 0)
    (hs0_t : ∀ i, ∃ i', al' (F.s0 i) = a' (F.tIdx i') ⟨0, F.m_pos⟩)
    (ρ' : ℝ) (hρ0 : 0 ≤ ρ') (hρ1 : ρ' < 1) (ze' : Fin F.e'' → Fin F.m → M1) (hze : ∀ b l, ‖ze' b l‖ ≤ ρ')
    (hrow : ∀ b, Sum.elim (fun l => (Pi.single l 1 : Fin F.m → M1)) (fun r => a' r) (F.ssIdx b) -
        al' (F.ss b) • (Pi.single ⟨0, F.m_pos⟩ 1 : Fin F.m → M1) = Matrix.vecMul (ze' b) Bm)
    (dg : ℕ) (Ibar : Set (MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField M1))) : FrobeniusFiniteFrame p M1 κ where
  P := P'
  perf := hperf
  onto := honto
  j := j'
  u := u'
  opb := hopb
  m := F.m
  M := Bm
  diag := hdiag
  tri := htri
  e0 := F.e0
  e'' := F.e''
  s0 := F.s0
  ss := F.ss
  pbst := F.pbst
  al := al'
  al_le := hal
  ρ := ρ'
  ρ_lt := hρ1
  M1 := F.M1
  a := a'
  m_pos := F.m_pos
  nt := F.nt
  tIdx := F.tIdx
  t_row := ht_row
  s0_t := hs0_t
  ssIdx := F.ssIdx
  alT := anchorSeries F al' hal ze' (fun s => (norm_shiftPoint_le F hρ0 hze s).trans_lt hρ1)
  alT_s0 := anchorSeries_constPBasis F al' hal ze' _
  alT_ss := fun b => by
    rw [anchorSeries_coordPBasis, frameLinearForms_coordPBasisIndex ze' Bm (isUnit_det_of_lowerTriangular Bm htri fun a => (hdiag a).2) htri h00 al' a' hrow b]
  alT_le := fun c I => norm_coeff_anchorSeries_le_one F al' hal ze' _ hρ0 hρ1 hze c I
  alT_cong := fun R ε hR hε hε1 hρR => exists_weighted_norm_coeff_anchorSeries_sub_lt_one F al' hal ze' _ hρ0 hρ1 hze R ε hR hε hε1 hρR
  nf := F.nf
  f := F.f
  mτ := F.mτ
  Tpol := F.Tpol
  pbA := F.pbA
  dg := dg
  Ibar := Ibar
  alT_in := fun R ε hR hε hε1 hρR c => isWeightedRestricted_anchorSeries F al' hal ze' _ hρ0 hρ1 hze R ε hR hε hε1 hρR c
  M00 := h00

end

section
variable {p : ℕ} {E κ H : Type u} [NormedField E] [IsUltrametricDist E] [Field κ] [NormedField H]

lemma sum_elim_inr_mapDomain_inl_eq_zero {m M1 : ℕ} (J : Fin m →₀ ℕ) :
    ((Finsupp.mapDomain Sum.inl J : Fin m ⊕ Fin M1 →₀ ℕ).sum fun i n => Sum.elim (fun _ => 0) (fun _ => n) i) = 0 := by
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun b m1 m2 => by cases b <;> simp)]
  simp

lemma mapDomain_inl_eq_zero_iff {m M1 : ℕ} (J : Fin m →₀ ℕ) :
    (Finsupp.mapDomain Sum.inl J : Fin m ⊕ Fin M1 →₀ ℕ) = 0 ↔ J = 0 := by
  constructor
  · intro h
    apply Finsupp.mapDomain_injective (Sum.inl_injective (β := Fin M1))
    rw [h, Finsupp.mapDomain_zero]
  · intro h; rw [h, Finsupp.mapDomain_zero]

lemma exists_norm_coeff_restrictYZero_map_sub_lt_one (F : FrobeniusFiniteFrame p E κ) (τ : E →+* H) (hτ : ∀ y, ‖τ y‖ = ‖y‖) :
    ∃ r : ℝ, r < 1 ∧ ∀ c (J : Fin F.m →₀ ℕ),
      ‖coeff J (restrictYZero (MvPowerSeries.map τ (F.alT c)) - C (τ (F.al c)))‖ ≤ r := by
  obtain ⟨r, hr, h⟩ := F.alT_cong 1 0 le_rfl le_rfl zero_lt_one (by simpa using F.ρ_lt)
  refine ⟨r, hr, fun c J => ?_⟩
  have h1 := h c (Finsupp.mapDomain Sum.inl J)
  rw [one_pow, mul_one, sum_elim_inr_mapDomain_inl_eq_zero, pow_zero, mul_one] at h1
  have e : coeff J (restrictYZero (MvPowerSeries.map τ (F.alT c)) - C (τ (F.al c))) =
      τ (coeff (Finsupp.mapDomain Sum.inl J) (F.alT c - C (F.al c))) := by
    rw [map_sub, map_sub, coeff_C, coeff_C]
    change coeff (Finsupp.mapDomain Sum.inl J) (MvPowerSeries.map τ (F.alT c)) - _ = _
    rw [coeff_map]
    simp only [mapDomain_inl_eq_zero_iff]
    split_ifs <;> simp
  rw [e, hτ]; exact h1

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.AmbientFrame

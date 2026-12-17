import Desingularization.LogResolution.UniformizationStates.FrameMatrices
import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFiniteEquivalences
import Desingularization.LogResolution.IsometricExtensions.JacobianEvaluationBounds
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.DeckTransformations.GroundTaylorHom
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

section
variable {σ τ : Type} [DecidableEq σ] [DecidableEq τ] {H : Type u} [NormedField H] [IsUltrametricDist H]

private noncomputable def monomialWeight (w : σ → ℝ) (I : σ →₀ ℕ) : ℝ := I.prod fun i n => w i ^ n

private noncomputable def evalMonomial (z : σ → MvPowerSeries τ H) (I : σ →₀ ℕ) : MvPowerSeries τ H :=
  I.prod fun i n => z i ^ n

private def HasTotalDegreeLE (f : MvPowerSeries τ H) (n : ℕ) : Prop := ∀ J, coeff J f ≠ 0 → J.degree ≤ n

private lemma weight_add (w : σ → ℝ) (x y : σ →₀ ℕ) : monomialWeight w (x + y) = monomialWeight w x * monomialWeight w y := by
  unfold monomialWeight; exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

private lemma weight_nonneg {w : σ → ℝ} (hw : ∀ i, 0 ≤ w i) (I : σ →₀ ℕ) : 0 ≤ monomialWeight w I :=
  Finset.prod_nonneg fun i _ => pow_nonneg (hw i) _

private lemma totalDegreeLE_add {f g : MvPowerSeries τ H} {a : ℕ} (hf : HasTotalDegreeLE f a) (hg : HasTotalDegreeLE g a) : HasTotalDegreeLE (f + g) a := by
  intro J hJ
  rw [map_add] at hJ
  by_cases h1 : coeff J f = 0
  · rw [h1, zero_add] at hJ; exact hg J hJ
  · exact hf J h1

private lemma isHomogeneous_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries τ H) {a : ℕ}
    (h : ∀ i ∈ s, HasTotalDegreeLE (f i) a) : HasTotalDegreeLE (∑ i ∈ s, f i) a := by
  intro J hJ
  rw [map_sum] at hJ
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hJ
  exact h i hi J hne

private lemma totalDegreeLE_mul {f g : MvPowerSeries τ H} {a b : ℕ} (hf : HasTotalDegreeLE f a) (hg : HasTotalDegreeLE g b) :
    HasTotalDegreeLE (f * g) (a + b) := by
  intro J hJ
  rw [coeff_mul] at hJ
  obtain ⟨q, hq, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hJ
  have h1 : coeff q.1 f ≠ 0 := left_ne_zero_of_mul hne
  have h2 : coeff q.2 g ≠ 0 := right_ne_zero_of_mul hne
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hq, map_add]
  exact Nat.add_le_add (hf _ h1) (hg _ h2)

private lemma totalDegreeLE_C (c : H) (n : ℕ) : HasTotalDegreeLE (C c : MvPowerSeries τ H) n := by
  intro J hJ
  rw [coeff_C] at hJ
  split_ifs at hJ with h
  · subst h; simp
  · exact absurd rfl hJ

private lemma totalDegreeLE_one (n : ℕ) : HasTotalDegreeLE (1 : MvPowerSeries τ H) n := by
  simpa using totalDegreeLE_C (τ := τ) (1 : H) n

private lemma totalDegreeLE_X (l : τ) : HasTotalDegreeLE (X l : MvPowerSeries τ H) 1 := by
  intro J hJ
  rw [coeff_X] at hJ
  split_ifs at hJ with h
  · subst h; simp
  · exact absurd rfl hJ

private lemma isHomogeneous_pow {f : MvPowerSeries τ H} {a : ℕ} (hf : HasTotalDegreeLE f a) (n : ℕ) : HasTotalDegreeLE (f ^ n) (n * a) := by
  induction n with
  | zero => simpa using totalDegreeLE_one (τ := τ) (H := H) 0
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact totalDegreeLE_mul ih hf

private lemma isHomogeneous_prod {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries τ H) (a : ι → ℕ)
    (h : ∀ i ∈ s, HasTotalDegreeLE (f i) (a i)) : HasTotalDegreeLE (∏ i ∈ s, f i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using totalDegreeLE_one (τ := τ) (H := H) 0
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact totalDegreeLE_mul (h j (by simp)) (ih fun i hi => h i (by simp [hi]))

private lemma isHomogeneous_prod_pow {z : σ → MvPowerSeries τ H} (hz : ∀ i, HasTotalDegreeLE (z i) 1) (I : σ →₀ ℕ) :
    HasTotalDegreeLE (evalMonomial z I) I.degree := by
  have := isHomogeneous_prod I.support (fun i => z i ^ I i) (fun i => I i * 1) fun i _ => isHomogeneous_pow (hz i) _
  rw [Finsupp.degree_apply]; simp only [mul_one] at this; exact this

end

section
variable {τ : Type} [DecidableEq τ] {H : Type u} [NormedField H] [IsUltrametricDist H]

private def HasWeightedCoeffBound (w : τ → ℝ) (f : MvPowerSeries τ H) (θ : ℝ) : Prop := ∀ e, ‖coeff e f‖ * monomialWeight w e ≤ θ

private lemma norm_sum_mul_le_of_forall {ι : Type*} (s : Finset ι) (g : ι → H) {c θ : ℝ} (hc : 0 ≤ c) (hθ : 0 ≤ θ)
    (h : ∀ i ∈ s, ‖g i‖ * c ≤ θ) : ‖∑ i ∈ s, g i‖ * c ≤ θ := by
  rcases hc.eq_or_lt with hc0 | hc0
  · rw [← hc0, mul_zero]; exact hθ
  · have : ‖∑ i ∈ s, g i‖ ≤ θ / c :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (div_nonneg hθ hc0.le)
        (fun i hi => (le_div_iff₀ hc0).2 (h i hi))
    exact (le_div_iff₀ hc0).1 this

variable {w : τ → ℝ}

private lemma weight_zero : monomialWeight w (0 : τ →₀ ℕ) = 1 := by simp [monomialWeight]

private lemma weight_single (i : τ) (n : ℕ) : monomialWeight w (Finsupp.single i n) = w i ^ n := by
  unfold monomialWeight; rw [Finsupp.prod_single_index (by simp)]

private lemma weightedBound_zero {θ : ℝ} (hθ : 0 ≤ θ) : HasWeightedCoeffBound w (0 : MvPowerSeries τ H) θ := fun e => by simp [hθ]

private lemma weightedBound_add (hw : ∀ i, 0 ≤ w i) {f g : MvPowerSeries τ H} {θ : ℝ} (hf : HasWeightedCoeffBound w f θ)
    (hg : HasWeightedCoeffBound w g θ) : HasWeightedCoeffBound w (f + g) θ := fun e => by
  rw [map_add]
  have h0 := weight_nonneg hw e
  calc ‖coeff e f + coeff e g‖ * monomialWeight w e ≤ max ‖coeff e f‖ ‖coeff e g‖ * monomialWeight w e :=
        mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) h0
    _ = max (‖coeff e f‖ * monomialWeight w e) (‖coeff e g‖ * monomialWeight w e) := max_mul_of_nonneg _ _ h0
    _ ≤ θ := max_le (hf e) (hg e)

private lemma weightedBound_sum (hw : ∀ i, 0 ≤ w i) {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries τ H) {θ : ℝ}
    (hθ : 0 ≤ θ) (h : ∀ i ∈ s, HasWeightedCoeffBound w (f i) θ) : HasWeightedCoeffBound w (∑ i ∈ s, f i) θ := fun e => by
  rw [map_sum]
  exact norm_sum_mul_le_of_forall s _ (weight_nonneg hw e) hθ fun i hi => h i hi e

private lemma weightedBound_mul (hw : ∀ i, 0 ≤ w i) {f g : MvPowerSeries τ H} {a b : ℝ} (hf : HasWeightedCoeffBound w f a)
    (hg : HasWeightedCoeffBound w g b) (ha : 0 ≤ a) (hb : 0 ≤ b) : HasWeightedCoeffBound w (f * g) (a * b) := fun e => by
  rw [coeff_mul]
  refine norm_sum_mul_le_of_forall _ _ (weight_nonneg hw e) (mul_nonneg ha hb) fun q hq => ?_
  have he : q.1 + q.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
  rw [← he, weight_add, norm_mul]
  calc ‖coeff q.1 f‖ * ‖coeff q.2 g‖ * (monomialWeight w q.1 * monomialWeight w q.2)
      = (‖coeff q.1 f‖ * monomialWeight w q.1) * (‖coeff q.2 g‖ * monomialWeight w q.2) := by ring
    _ ≤ a * b := mul_le_mul (hf q.1) (hg q.2) (mul_nonneg (norm_nonneg _) (weight_nonneg hw _)) ha

private lemma weightedBound_one : HasWeightedCoeffBound w (1 : MvPowerSeries τ H) 1 := fun e => by
  rw [coeff_one]
  split_ifs with h
  · subst h; simp [weight_zero]
  · simp

private lemma weightedBound_prod (hw : ∀ i, 0 ≤ w i) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → MvPowerSeries τ H) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (h : ∀ i ∈ s, HasWeightedCoeffBound w (f i) (a i)) :
    HasWeightedCoeffBound w (∏ i ∈ s, f i) (∏ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (weightedBound_one (w := w) (H := H))
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact weightedBound_mul hw (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
      (ha i) (Finset.prod_nonneg fun j _ => ha j)

private lemma weightedBound_pow (hw : ∀ i, 0 ≤ w i) {f : MvPowerSeries τ H} {a : ℝ} (hf : HasWeightedCoeffBound w f a) (ha : 0 ≤ a)
    (n : ℕ) : HasWeightedCoeffBound w (f ^ n) (a ^ n) := by
  induction n with
  | zero => simpa using (weightedBound_one (w := w) (H := H))
  | succ n ih => rw [pow_succ, pow_succ]; exact weightedBound_mul hw ih hf (pow_nonneg ha n) ha

private lemma weightedBound_prod_pow {σ : Type} [DecidableEq σ] (hw : ∀ i, 0 ≤ w i) {z : σ → MvPowerSeries τ H} {θ : ℝ}
    (hθ : 0 ≤ θ) (hz : ∀ i, HasWeightedCoeffBound w (z i) θ) (d : σ →₀ ℕ) : HasWeightedCoeffBound w (evalMonomial z d) (θ ^ d.degree) := by
  have e1 : θ ^ d.degree = ∏ i ∈ d.support, θ ^ d i := by
    rw [Finset.prod_pow_eq_pow_sum]; rfl
  rw [e1]
  exact weightedBound_prod hw _ _ _ (fun i => pow_nonneg hθ _) fun i _ => weightedBound_pow hw (hz i) hθ _

private lemma weightedBound_C_mul_X (hw : ∀ i, 0 ≤ w i) (c : H) (i : τ) :
    HasWeightedCoeffBound w (C c * X i : MvPowerSeries τ H) (‖c‖ * w i) := fun e => by
  rw [coeff_C_mul, coeff_X]
  split_ifs with h
  · subst h; rw [mul_one, weight_single, pow_one]
  · rw [mul_zero, norm_zero, zero_mul]; exact mul_nonneg (norm_nonneg _) (hw i)

private lemma weightedBound_X (hw : ∀ i, 0 ≤ w i) (i : τ) : HasWeightedCoeffBound w (X i : MvPowerSeries τ H) (w i) := fun e => by
  rw [coeff_X]
  split_ifs with h
  · subst h; rw [norm_one, one_mul, weight_single, pow_one]
  · rw [norm_zero, zero_mul]; exact hw i

private lemma weightedBound_mono {f : MvPowerSeries τ H} {a b : ℝ} (h : HasWeightedCoeffBound w f a) (hab : a ≤ b) : HasWeightedCoeffBound w f b :=
  fun e => (h e).trans hab

end

section
variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [DecidableEq τ] {H : Type u} [NormedField H]
  [IsUltrametricDist H]

private lemma finsuppProd_pow_eq_prodPow (Z : σ → MvPowerSeries τ H) (d : σ →₀ ℕ) : (d.prod fun s e => Z s ^ e) = evalMonomial Z d := rfl

private lemma norm_coeff_subst_mul_weight_le (Z : σ → MvPowerSeries τ H) (hZ : HasSubst Z) {w : τ → ℝ} (hw : ∀ i, 0 ≤ w i)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hZw : ∀ s, HasWeightedCoeffBound w (Z s) θ) (hZd : ∀ s, HasTotalDegreeLE (Z s) 1)
    (f : MvPowerSeries σ H) (hf : ∀ d, ‖coeff d f‖ ≤ 1) (e : τ →₀ ℕ) :
    ‖coeff e (subst Z f)‖ * monomialWeight w e ≤ θ ^ e.degree := by
  rw [coeff_subst hZ, finsum_eq_sum _ (coeff_subst_finite hZ f e)]
  refine norm_sum_mul_le_of_forall _ _ (weight_nonneg hw e) (pow_nonneg hθ0 _) fun d _ => ?_
  rw [finsuppProd_pow_eq_prodPow, smul_eq_mul, norm_mul, mul_assoc]
  by_cases h0 : coeff e (evalMonomial Z d) = 0
  · rw [h0, norm_zero, zero_mul, mul_zero]; exact pow_nonneg hθ0 _
  · have hdeg : e.degree ≤ d.degree := isHomogeneous_prod_pow hZd d e h0
    calc ‖coeff d f‖ * (‖coeff e (evalMonomial Z d)‖ * monomialWeight w e) ≤ 1 * θ ^ d.degree :=
          mul_le_mul (hf d) (weightedBound_prod_pow hw hθ0 hZw d e) (mul_nonneg (norm_nonneg _) (weight_nonneg hw e))
            zero_le_one
      _ = θ ^ d.degree := one_mul _
      _ ≤ θ ^ e.degree := pow_le_pow_of_le_one hθ0 hθ1 hdeg

private lemma coeff_zero_prod_pow (Z : σ → MvPowerSeries τ H) (hZ0 : ∀ s, constantCoeff (Z s) = 0)
    (d : σ →₀ ℕ) : coeff 0 (evalMonomial Z d) = if d = 0 then 1 else 0 := by
  split_ifs with hd
  · subst hd; simp [evalMonomial]
  · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 hd
    rw [coeff_zero_eq_constantCoeff_apply, evalMonomial, Finsupp.prod, map_prod]
    exact Finset.prod_eq_zero hi (by rw [map_pow, hZ0, zero_pow (Finsupp.mem_support_iff.1 hi)])

private lemma coeff_zero_subst (Z : σ → MvPowerSeries τ H) (hZ : HasSubst Z)
    (hZ0 : ∀ s, constantCoeff (Z s) = 0) (f : MvPowerSeries σ H) : coeff 0 (subst Z f) = constantCoeff f := by
  rw [coeff_subst hZ, finsum_eq_single _ 0]
  · rw [finsuppProd_pow_eq_prodPow, coeff_zero_prod_pow Z hZ0, if_pos rfl, smul_eq_mul, mul_one, coeff_zero_eq_constantCoeff_apply]
  · intro d hd
    rw [finsuppProd_pow_eq_prodPow, coeff_zero_prod_pow Z hZ0, if_neg hd, smul_zero]

end

private lemma weight_sumElim_const {m M1 : ℕ} (a b : ℝ) (I : Fin m ⊕ Fin M1 →₀ ℕ) :
    monomialWeight (Sum.elim (fun _ : Fin m => a) (fun _ : Fin M1 => b)) I =
      a ^ (I.sum fun i n => Sum.elim (fun _ => n) (fun _ => 0) i) *
        b ^ (I.sum fun i n => Sum.elim (fun _ => 0) (fun _ => n) i) := by
  unfold monomialWeight Finsupp.prod Finsupp.sum
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases i <;> simp

private lemma weight_const_one {τ : Type} [DecidableEq τ] (I : τ →₀ ℕ) : monomialWeight (fun _ : τ => (1 : ℝ)) I = 1 := by
  simp [monomialWeight, Finsupp.prod]

section
variable {p : ℕ} [hp : Fact p.Prime] {κ E : Type u} [Field κ] [NormedField E] [IsUltrametricDist E]
  [CharP E p] {e0 e'' : ℕ}

noncomputable def taylorMap (s0 : Fin e0 → κ) (ss : Fin e'' → κ) (pbst : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim s0 ss))
    (al : κ →+* E) : κ →+* MvPowerSeries (Fin e0 ⊕ Fin e'') κ :=
  haveI : CharP κ p := al.charP al.injective p
  (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.existsUniqueTaylorMap p κ (Sum.elim s0 ss) ((Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.isPBasis_iff_isPBasis p _).1 pbst)).exists.choose

variable (s0 : Fin e0 → κ) (ss : Fin e'' → κ) (pbst : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim s0 ss)) (al : κ →+* E)

theorem taylorMap_apply_and_constantCoeff : (∀ i, taylorMap s0 ss pbst al (Sum.elim s0 ss i) =
      algebraMap κ (MvPowerSeries (Fin e0 ⊕ Fin e'') κ) (Sum.elim s0 ss i) + X i) ∧
    ∀ g, constantCoeff (taylorMap s0 ss pbst al g) = g :=
  haveI : CharP κ p := al.charP al.injective p
  (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.existsUniqueTaylorMap p κ (Sum.elim s0 ss)
    ((Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.isPBasis_iff_isPBasis p _).1 pbst)).exists.choose_spec

theorem map_taylorMap_eq_C_add_X (al' : κ →+* E) (i : Fin e0 ⊕ Fin e'') :
    MvPowerSeries.map al' (taylorMap s0 ss pbst al (Sum.elim s0 ss i)) = C (al' (Sum.elim s0 ss i)) + X i := by
  rw [(taylorMap_apply_and_constantCoeff s0 ss pbst al).1 i, map_add, MvPowerSeries.map_X, MvPowerSeries.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, MvPowerSeries.map_C]

theorem hasBoundedCoeffs_map_taylorMap (hal : ∀ c, ‖al c‖ ≤ 1) (c : κ) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (MvPowerSeries.map al (taylorMap s0 ss pbst al c)) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_of_norm_coeff_le (C := 1) fun I => by rw [coeff_map]; exact hal _

end

section
variable {E : Type u} [NormedField E]

noncomputable def recentringPoint (e0 : ℕ) {e'' m : ℕ} (m_pos : 0 < m) (ze : Fin e'' → Fin m → E) :
    Fin e0 ⊕ Fin e'' → E :=
  Sum.elim 0 (fun b => ze b ⟨0, m_pos⟩)

theorem norm_recentringPoint_le (e0 : ℕ) {e'' m : ℕ} (m_pos : 0 < m) {ze : Fin e'' → Fin m → E} {ρ' : ℝ} (hρ0 : 0 ≤ ρ')
    (hze : ∀ b l, ‖ze b l‖ ≤ ρ') (s : Fin e0 ⊕ Fin e'') : ‖recentringPoint e0 m_pos ze s‖ ≤ ρ' := by
  rcases s with i | b
  · simp [recentringPoint, hρ0]
  · exact hze b _

end

section
variable {p : ℕ} [hp : Fact p.Prime] {κ E : Type u} [Field κ] [NormedField E] [IsUltrametricDist E]
  [CharP E p] [CompleteSpace E] {e0 e'' : ℕ}

noncomputable def recentredGroundHom (s0 : Fin e0 → κ) (ss : Fin e'' → κ) (pbst : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim s0 ss))
    (al : κ →+* E) (hal : ∀ c, ‖al c‖ ≤ 1) {m : ℕ} (m_pos : 0 < m) (ze : Fin e'' → Fin m → E)
    (hpt : ∀ s, ‖recentringPoint e0 m_pos ze s‖ < 1) : κ →+* E :=
  letI : LinearOrder (Fin e0 ⊕ Fin e'') := LinearOrder.lift' finSumFinEquiv finSumFinEquiv.injective
  (Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem.evalRingHomBounded hpt).comp (((MvPowerSeries.map al).comp (taylorMap s0 ss pbst al)).codRestrict
    (Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem.boundedSubring _ E) (hasBoundedCoeffs_map_taylorMap s0 ss pbst al hal))

variable (s0 : Fin e0 → κ) (ss : Fin e'' → κ) (pbst : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim s0 ss)) (al : κ →+* E)
  (hal : ∀ c, ‖al c‖ ≤ 1) {m : ℕ} (m_pos : 0 < m) (ze : Fin e'' → Fin m → E)
  (hpt : ∀ s, ‖recentringPoint e0 m_pos ze s‖ < 1)

theorem recentredGroundHom_apply (c : κ) :
    recentredGroundHom s0 ss pbst al hal m_pos ze hpt c = Desingularization.NonarchimedeanAnalysis.evalTsum (recentringPoint e0 m_pos ze) (MvPowerSeries.map al (taylorMap s0 ss pbst al c)) :=
  rfl

theorem recentredGroundHom_sum_elim (i : Fin e0 ⊕ Fin e'') :
    recentredGroundHom s0 ss pbst al hal m_pos ze hpt (Sum.elim s0 ss i) = al (Sum.elim s0 ss i) + recentringPoint e0 m_pos ze i := by
  letI : LinearOrder (Fin e0 ⊕ Fin e'') := LinearOrder.lift' finSumFinEquiv finSumFinEquiv.injective
  rw [recentredGroundHom_apply, map_taylorMap_eq_C_add_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hpt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]

theorem norm_recentredGroundHom_le_one (c : κ) : ‖recentredGroundHom s0 ss pbst al hal m_pos ze hpt c‖ ≤ 1 := by
  letI : LinearOrder (Fin e0 ⊕ Fin e'') := LinearOrder.lift' finSumFinEquiv finSumFinEquiv.injective
  rw [recentredGroundHom_apply]
  refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun s => (hpt s).le) _ (hasBoundedCoeffs_map_taylorMap s0 ss pbst al hal c)).trans ?_
  exact ciSup_le fun I => by rw [coeff_map]; exact hal _

theorem norm_recentredGroundHom_sub_le {ρ' : ℝ} (hρ0 : 0 ≤ ρ') (hρ1 : ρ' ≤ 1) (hpt' : ∀ s, ‖recentringPoint e0 m_pos ze s‖ ≤ ρ')
    (c : κ) : ‖recentredGroundHom s0 ss pbst al hal m_pos ze hpt c - al c‖ ≤ ρ' := by
  letI : LinearOrder (Fin e0 ⊕ Fin e'') := LinearOrder.lift' finSumFinEquiv finSumFinEquiv.injective
  have h := Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem.norm_evalTsum_sub_constantCoeff_le hρ0 hρ1 hpt' hpt (hasBoundedCoeffs_map_taylorMap s0 ss pbst al hal c)
    zero_le_one (fun I _ => by rw [coeff_map]; exact hal _)
  rw [MvPowerSeries.constantCoeff_map, (taylorMap_apply_and_constantCoeff s0 ss pbst al).2, one_mul] at h
  rw [recentredGroundHom_apply]; exact h

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {e0 e'' m M1 : ℕ}

noncomputable def dependentPart (E : Type u) [NormedField E] {m M1 : ℕ} (j : Fin m ⊕ Fin M1) :
    MvPowerSeries (Fin m ⊕ Fin M1) E :=
  Sum.elim (fun _ => 0) (fun r => X (Sum.inr r)) j

noncomputable def linearSubstForm (ssIdx : Fin e'' → Fin m ⊕ Fin M1) (ze : Fin e'' → Fin m → E) (b : Fin e'') :
    MvPowerSeries (Fin m ⊕ Fin M1) E :=
  dependentPart E (ssIdx b) + ∑ l : Fin m, if (l : ℕ) = 0 then 0 else C (ze b l) * X (Sum.inl l)

noncomputable def taylorSubstFamily (e0 : ℕ) (ssIdx : Fin e'' → Fin m ⊕ Fin M1) (ze : Fin e'' → Fin m → E) :
    Fin e0 ⊕ Fin e'' → MvPowerSeries (Fin m ⊕ Fin M1) E :=
  Sum.elim (fun _ => 0) (linearSubstForm ssIdx ze)

variable (ssIdx : Fin e'' → Fin m ⊕ Fin M1) (ze : Fin e'' → Fin m → E)

theorem constantCoeff_dependentPart (j : Fin m ⊕ Fin M1) : constantCoeff (dependentPart E j) = 0 := by
  rcases j with l | r <;> simp [dependentPart]

theorem constantCoeff_taylorSubstFamily (s : Fin e0 ⊕ Fin e'') : constantCoeff (taylorSubstFamily e0 ssIdx ze s) = 0 := by
  rcases s with i | b
  · simp [taylorSubstFamily]
  · simp only [taylorSubstFamily, Sum.elim_inr, linearSubstForm, map_add, map_sum, constantCoeff_dependentPart, zero_add]
    refine Finset.sum_eq_zero fun l _ => ?_
    split_ifs <;> simp

theorem hasSubst_taylorSubstFamily : HasSubst (taylorSubstFamily e0 ssIdx ze) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_taylorSubstFamily ssIdx ze)

private lemma totalDegreeLE_taylorSubstFamily (s : Fin e0 ⊕ Fin e'') : HasTotalDegreeLE (taylorSubstFamily e0 ssIdx ze s) 1 := by
  have h0 : HasTotalDegreeLE (0 : MvPowerSeries (Fin m ⊕ Fin M1) E) 1 := by
    simpa using totalDegreeLE_C (τ := Fin m ⊕ Fin M1) (0 : E) 1
  rcases s with i | b
  · exact h0
  · refine totalDegreeLE_add ?_ (isHomogeneous_sum _ _ fun l _ => ?_)
    · rcases h : ssIdx b with l | r
      · simp only [dependentPart, h, Sum.elim_inl]; exact h0
      · simp only [dependentPart, h, Sum.elim_inr]; exact totalDegreeLE_X _
    · split_ifs
      · exact h0
      · simpa using totalDegreeLE_mul (totalDegreeLE_C (ze b l) 0) (totalDegreeLE_X (Sum.inl l))

private lemma weightedBound_taylorSubstFamily {w : Fin m ⊕ Fin M1 → ℝ} (hw : ∀ i, 0 ≤ w i) {ρ' θ : ℝ} (hθ : 0 ≤ θ)
    (hze : ∀ b l, ‖ze b l‖ ≤ ρ') (hX : ∀ l, ρ' * w (Sum.inl l) ≤ θ) (hY : ∀ r, w (Sum.inr r) ≤ θ)
    (s : Fin e0 ⊕ Fin e'') : HasWeightedCoeffBound w (taylorSubstFamily e0 ssIdx ze s) θ := by
  rcases s with i | b
  · exact weightedBound_zero hθ
  · refine weightedBound_add hw ?_ (weightedBound_sum hw _ _ hθ fun l _ => ?_)
    · rcases h : ssIdx b with l | r
      · simp only [dependentPart, h, Sum.elim_inl]; exact weightedBound_zero hθ
      · simp only [dependentPart, h, Sum.elim_inr]; exact weightedBound_mono (weightedBound_X hw _) (hY r)
    · split_ifs
      · exact weightedBound_zero hθ
      · exact weightedBound_mono (weightedBound_C_mul_X hw _ _) ((mul_le_mul_of_nonneg_right (hze b l) (hw _)).trans (hX l))

variable (m_pos : 0 < m)

theorem single_zero_vecMul_of_lowerTriangular (Bm : Matrix (Fin m) (Fin m) E) (htri : ∀ a l, a < l → Bm a l = 0)
    (h00 : Bm ⟨0, m_pos⟩ ⟨0, m_pos⟩ = 1) :
    Matrix.vecMul (Pi.single ⟨0, m_pos⟩ 1 : Fin m → E) Bm = Pi.single ⟨0, m_pos⟩ 1 := by
  funext l
  simp only [Matrix.vecMul, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  split_ifs with h
  · subst h; exact h00
  · exact htri _ _ (by rw [Fin.lt_def]; exact Nat.pos_of_ne_zero fun h' => h (Fin.ext h'))

theorem single_zero_vecMul_inv_of_lowerTriangular (Bm : Matrix (Fin m) (Fin m) E) (hdet : IsUnit Bm.det)
    (htri : ∀ a l, a < l → Bm a l = 0) (h00 : Bm ⟨0, m_pos⟩ ⟨0, m_pos⟩ = 1) :
    Matrix.vecMul (Pi.single ⟨0, m_pos⟩ 1 : Fin m → E) Bm⁻¹ = Pi.single ⟨0, m_pos⟩ 1 := by
  conv_lhs => rw [← single_zero_vecMul_of_lowerTriangular m_pos Bm htri h00]
  rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one]

theorem single_one_vecMul_apply (Bm : Matrix (Fin m) (Fin m) E) (l l' : Fin m) :
    Matrix.vecMul (Pi.single l 1 : Fin m → E) Bm l' = Bm l l' := by
  simp [Matrix.vecMul, dotProduct, Pi.single_apply]

theorem generatorSeries_eq (Bm : Matrix (Fin m) (Fin m) E) (a' : Matrix (Fin M1) (Fin m) E) (j : Fin m ⊕ Fin M1) :
    generatorSeries Bm a' j = dependentPart E j + ∑ l', C (Matrix.vecMul (Sum.elim (fun l => (Pi.single l 1 : Fin m → E))
      (fun r => a' r) j) Bm⁻¹ l') * frameCoordXY l' := by
  rcases j with l | r
  · simp only [generatorSeries, dependentPart, Sum.elim_inl, zero_add, single_one_vecMul_apply]
  · simp only [generatorSeries, dependentPart, Sum.elim_inr]
    congr 1
    simp only [Matrix.vecMul, dotProduct, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

theorem generatorSeries_eq_C_add_linearSubstForm {κ : Type u} [Field κ] (ss : Fin e'' → κ) (Bm : Matrix (Fin m) (Fin m) E)
    (hdet : IsUnit Bm.det) (htri : ∀ a l, a < l → Bm a l = 0)
    (h00 : Bm ⟨0, m_pos⟩ ⟨0, m_pos⟩ = 1) (al : κ →+* E) (a' : Matrix (Fin M1) (Fin m) E)
    (hrow : ∀ b, Sum.elim (fun l => (Pi.single l 1 : Fin m → E)) (fun r => a' r) (ssIdx b) -
        al (ss b) • (Pi.single ⟨0, m_pos⟩ 1 : Fin m → E) = Matrix.vecMul (ze b) Bm) (b : Fin e'') :
    generatorSeries Bm a' (ssIdx b) = C (al (ss b) + ze b ⟨0, m_pos⟩) + linearSubstForm ssIdx ze b := by
  have hv : Matrix.vecMul (Sum.elim (fun l => (Pi.single l 1 : Fin m → E)) (fun r => a' r) (ssIdx b)) Bm⁻¹ =
      ze b + al (ss b) • (Pi.single ⟨0, m_pos⟩ 1 : Fin m → E) := by
    rw [sub_eq_iff_eq_add.mp (hrow b), Matrix.add_vecMul, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet,
      Matrix.vecMul_one, Matrix.smul_vecMul, single_zero_vecMul_inv_of_lowerTriangular m_pos Bm hdet htri h00]
  rw [generatorSeries_eq, hv, linearSubstForm, add_left_comm]
  congr 1
  have hterm : ∀ l' : Fin m, C ((ze b + al (ss b) • (Pi.single ⟨0, m_pos⟩ 1 : Fin m → E)) l') *
      (frameCoordXY l' : MvPowerSeries (Fin m ⊕ Fin M1) E) =
      (if l' = ⟨0, m_pos⟩ then C (al (ss b) + ze b ⟨0, m_pos⟩) else 0) +
        (if (l' : ℕ) = 0 then 0 else C (ze b l') * X (Sum.inl l')) := by
    intro l'
    by_cases h : (l' : ℕ) = 0
    · have hl : l' = ⟨0, m_pos⟩ := Fin.ext h
      subst hl
      simp [frameCoordXY, add_comm]
    · have hl : l' ≠ ⟨0, m_pos⟩ := fun h' => h (by rw [h'])
      simp [frameCoordXY, h, hl, Pi.single_apply]
  rw [Finset.sum_congr rfl fun l' _ => hterm l', Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

theorem isUnit_det_of_lowerTriangular (Bm : Matrix (Fin m) (Fin m) E) (htri : ∀ a l, a < l → Bm a l = 0)
    (hd : ∀ a, Bm a a ≠ 0) : IsUnit Bm.det := by
  rw [isUnit_iff_ne_zero, Matrix.det_of_isLowerTriangular Bm
    (fun i j h => htri i j (OrderDual.toDual_lt_toDual.mp h))]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i

end

section
variable {p : ℕ} [hp : Fact p.Prime] {κ E : Type u} [Field κ] [NormedField E] [IsUltrametricDist E]
  [CharP E p] [CompleteSpace E] {e0 e'' : ℕ}

noncomputable def groundTaylorHomOfNormLt (s0 : Fin e0 → κ) (ss : Fin e'' → κ) (pbst : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim s0 ss))
    (al : κ →+* E) (hal : ∀ c, ‖al c‖ ≤ 1) {m M1 : ℕ} (m_pos : 0 < m) (ssIdx : Fin e'' → Fin m ⊕ Fin M1)
    (ze : Fin e'' → Fin m → E) (hpt : ∀ s, ‖recentringPoint e0 m_pos ze s‖ < 1) :
    κ →+* MvPowerSeries (Fin m ⊕ Fin M1) E :=
  ((substAlgHom (R := E) (S := E) (hasSubst_taylorSubstFamily (e0 := e0) ssIdx ze)).toRingHom).comp
    ((MvPowerSeries.map (recentredGroundHom s0 ss pbst al hal m_pos ze hpt)).comp (taylorMap s0 ss pbst al))

variable (s0 : Fin e0 → κ) (ss : Fin e'' → κ) (pbst : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim s0 ss)) (al : κ →+* E)
  (hal : ∀ c, ‖al c‖ ≤ 1) {m M1 : ℕ} (m_pos : 0 < m) (ssIdx : Fin e'' → Fin m ⊕ Fin M1)
  (ze : Fin e'' → Fin m → E) (hpt : ∀ s, ‖recentringPoint e0 m_pos ze s‖ < 1)

theorem groundTaylorHomOfNormLt_apply (c : κ) : groundTaylorHomOfNormLt s0 ss pbst al hal m_pos ssIdx ze hpt c =
    subst (taylorSubstFamily e0 ssIdx ze) (MvPowerSeries.map (recentredGroundHom s0 ss pbst al hal m_pos ze hpt) (taylorMap s0 ss pbst al c)) := by
  simp [groundTaylorHomOfNormLt]

theorem groundTaylorHomOfNormLt_sum_elim (i : Fin e0 ⊕ Fin e'') : groundTaylorHomOfNormLt s0 ss pbst al hal m_pos ssIdx ze hpt (Sum.elim s0 ss i) =
    C (recentredGroundHom s0 ss pbst al hal m_pos ze hpt (Sum.elim s0 ss i)) + taylorSubstFamily e0 ssIdx ze i := by
  rw [groundTaylorHomOfNormLt_apply, map_taylorMap_eq_C_add_X, subst_add (hasSubst_taylorSubstFamily ssIdx ze), subst_C, subst_X (hasSubst_taylorSubstFamily ssIdx ze)]

theorem groundTaylorHomOfNormLt_exactBasis (i : Fin e0) : groundTaylorHomOfNormLt s0 ss pbst al hal m_pos ssIdx ze hpt (s0 i) = C (al (s0 i)) := by
  have h := groundTaylorHomOfNormLt_sum_elim s0 ss pbst al hal m_pos ssIdx ze hpt (Sum.inl i)
  rw [recentredGroundHom_sum_elim] at h
  simpa [taylorSubstFamily, recentringPoint] using h

theorem groundTaylorHomOfNormLt_movingBasis (i : Fin e'') : groundTaylorHomOfNormLt s0 ss pbst al hal m_pos ssIdx ze hpt (ss i) =
    C (al (ss i) + ze i ⟨0, m_pos⟩) + linearSubstForm ssIdx ze i := by
  have h := groundTaylorHomOfNormLt_sum_elim s0 ss pbst al hal m_pos ssIdx ze hpt (Sum.inr i)
  rw [recentredGroundHom_sum_elim] at h
  simpa [taylorSubstFamily, recentringPoint] using h

theorem norm_coeff_map_taylorMap_le_one (c : κ) (d : Fin e0 ⊕ Fin e'' →₀ ℕ) :
    ‖coeff d (MvPowerSeries.map (recentredGroundHom s0 ss pbst al hal m_pos ze hpt) (taylorMap s0 ss pbst al c))‖ ≤ 1 := by
  rw [coeff_map]; exact norm_recentredGroundHom_le_one s0 ss pbst al hal m_pos ze hpt _

variable {ρ' : ℝ} (hρ0 : 0 ≤ ρ') (hρ1 : ρ' < 1) (hze : ∀ b l, ‖ze b l‖ ≤ ρ')
include hρ0 hρ1 hze

theorem norm_coeff_groundTaylorHomOfNormLt_le_one (c : κ) (I : Fin m ⊕ Fin M1 →₀ ℕ) :
    ‖coeff I (groundTaylorHomOfNormLt s0 ss pbst al hal m_pos ssIdx ze hpt c)‖ ≤ 1 := by
  have hw : ∀ i : Fin m ⊕ Fin M1, (0 : ℝ) ≤ (fun _ => (1 : ℝ)) i := fun _ => zero_le_one
  have h := norm_coeff_subst_mul_weight_le (taylorSubstFamily e0 ssIdx ze) (hasSubst_taylorSubstFamily ssIdx ze) hw zero_le_one le_rfl
    (weightedBound_taylorSubstFamily ssIdx ze hw zero_le_one hze (fun l => by simpa using hρ1.le) (fun r => le_rfl))
    (totalDegreeLE_taylorSubstFamily ssIdx ze) _ (norm_coeff_map_taylorMap_le_one s0 ss pbst al hal m_pos ze hpt c) I
  rw [weight_const_one, mul_one, one_pow] at h
  rw [groundTaylorHomOfNormLt_apply]; exact h

private lemma weighted_norm_coeff_groundTaylorHomOfNormLt_le (R ε : ℝ) (hR : 1 ≤ R) (hε : 0 ≤ ε) (c : κ) (I : Fin m ⊕ Fin M1 →₀ ℕ) :
    ‖coeff I (groundTaylorHomOfNormLt s0 ss pbst al hal m_pos ssIdx ze hpt c)‖ *
        monomialWeight (Sum.elim (fun _ : Fin m => R) (fun _ : Fin M1 => ε)) I ≤
      (max (ρ' * R) ε) ^ I.degree ∨ max (ρ' * R) ε > 1 := by
  by_cases hθ1 : max (ρ' * R) ε ≤ 1
  · left
    have hw : ∀ i : Fin m ⊕ Fin M1, 0 ≤ Sum.elim (fun _ : Fin m => R) (fun _ : Fin M1 => ε) i := by
      rintro (l | r)
      · exact zero_le_one.trans hR
      · exact hε
    have hθ0 : 0 ≤ max (ρ' * R) ε := le_max_of_le_right hε
    have h := norm_coeff_subst_mul_weight_le (taylorSubstFamily e0 ssIdx ze) (hasSubst_taylorSubstFamily ssIdx ze) hw hθ0 hθ1
      (weightedBound_taylorSubstFamily ssIdx ze hw hθ0 hze (fun l => le_max_left _ _) (fun r => le_max_right _ _))
      (totalDegreeLE_taylorSubstFamily ssIdx ze) _ (norm_coeff_map_taylorMap_le_one s0 ss pbst al hal m_pos ze hpt c) I
    rw [groundTaylorHomOfNormLt_apply]; exact h
  · right; exact not_le.mp hθ1

theorem exists_weighted_norm_groundTaylorHomOfNormLt_sub_C_le (R ε : ℝ) (hR : 1 ≤ R) (hε : 0 ≤ ε) (hε1 : ε < 1) (hρR : ρ' * R < 1) :
    ∃ r : ℝ, r < 1 ∧ ∀ c (I : Fin m ⊕ Fin M1 →₀ ℕ),
      ‖coeff I (groundTaylorHomOfNormLt s0 ss pbst al hal m_pos ssIdx ze hpt c - C (al c))‖ *
          R ^ (I.sum fun i n => Sum.elim (fun _ => n) (fun _ => 0) i) *
        ε ^ (I.sum fun i n => Sum.elim (fun _ => 0) (fun _ => n) i) ≤ r := by
  set θ := max (ρ' * R) ε with hθ
  have hθ1 : θ < 1 := max_lt hρR hε1
  have hθ0 : 0 ≤ θ := le_max_of_le_right hε
  refine ⟨max ρ' θ, max_lt hρ1 hθ1, fun c I => ?_⟩
  rw [mul_assoc, ← weight_sumElim_const]
  by_cases hI : I = 0
  · subst hI
    rw [weight_zero, mul_one, map_sub, coeff_C, if_pos rfl, groundTaylorHomOfNormLt_apply,
      coeff_zero_subst _ (hasSubst_taylorSubstFamily ssIdx ze) (constantCoeff_taylorSubstFamily ssIdx ze), MvPowerSeries.constantCoeff_map,
      (taylorMap_apply_and_constantCoeff s0 ss pbst al).2]
    exact (norm_recentredGroundHom_sub_le s0 ss pbst al hal m_pos ze hpt hρ0 hρ1.le (norm_recentringPoint_le e0 m_pos hρ0 hze) c).trans
      (le_max_left _ _)
  · rw [map_sub, coeff_C, if_neg hI, sub_zero]
    rcases weighted_norm_coeff_groundTaylorHomOfNormLt_le s0 ss pbst al hal m_pos ssIdx ze hpt hρ0 hρ1 hze R ε hR hε c I with h | h
    · refine h.trans ((pow_le_of_le_one hθ0 hθ1.le ?_).trans (le_max_right _ _))
      exact fun h0 => hI ((Finsupp.degree_eq_zero_iff I).1 h0)
    · exact absurd h (not_lt.2 hθ1.le)

theorem memWeightedTate_groundTaylorHomOfNormLt (R ε : ℝ) (hR : 1 ≤ R) (hε : 0 ≤ ε) (hε1 : ε < 1) (hρR : ρ' * R < 1) (c : κ) :
    MemWeightedTate R ε (groundTaylorHomOfNormLt s0 ss pbst al hal m_pos ssIdx ze hpt c) := by
  set θ := max (ρ' * R) ε with hθ
  have hθ1 : θ < 1 := max_lt hρR hε1
  intro δ hδ
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ hθ1
  refine (Finsupp.finite_of_degree_le n).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq] at hI ⊢
  rw [mul_assoc, ← weight_sumElim_const] at hI
  rcases weighted_norm_coeff_groundTaylorHomOfNormLt_le s0 ss pbst al hal m_pos ssIdx ze hpt hρ0 hρ1 hze R ε hR hε c I with h | h
  · by_contra hlt
    rw [not_le] at hlt
    have h1 : θ ^ I.degree ≤ θ ^ n :=
      pow_le_pow_of_le_one (le_max_of_le_right hε) hθ1.le hlt.le
    have : δ ≤ θ ^ n :=
      hI.trans ((show ‖coeff I (groundTaylorHomOfNormLt s0 ss pbst al hal m_pos ssIdx ze hpt c)‖ * _ ≤ _ from h).trans h1)
    linarith
  · exact absurd h (not_lt.2 hθ1.le)

end

section
variable {p : ℕ} [Fact p.Prime] {κ E : Type u} [Field κ] [NormedField E] [IsUltrametricDist E] [CompleteSpace E]
  [CharP E p] {e0 e'' : ℕ} (s0 : Fin e0 → κ) (ss : Fin e'' → κ) (pbst : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim s0 ss))
  {m M1 : ℕ} (m_pos : 0 < m) (ssIdx : Fin e'' → Fin m ⊕ Fin M1) (al : κ →+* E) (hal : ∀ c, ‖al c‖ ≤ 1)
  (ze : Fin e'' → Fin m → E) {ρ' : ℝ} (hρ0 : 0 ≤ ρ') (hρ1 : ρ' < 1) (hze : ∀ b l, ‖ze b l‖ ≤ ρ')

noncomputable def groundTaylorHom : κ →+* MvPowerSeries (Fin m ⊕ Fin M1) E :=
  groundTaylorHomOfNormLt s0 ss pbst al hal m_pos ssIdx ze (fun s => (norm_recentringPoint_le e0 m_pos hρ0 hze s).trans_lt hρ1)

theorem groundTaylorHom_exactBasis : ∀ i, groundTaylorHom s0 ss pbst m_pos ssIdx al hal ze hρ0 hρ1 hze (s0 i) = C (al (s0 i)) :=
  fun i => groundTaylorHomOfNormLt_exactBasis s0 ss pbst al hal m_pos ssIdx ze _ i

theorem groundTaylorHom_movingBasis (Bm : Matrix (Fin m) (Fin m) E) (htri : ∀ a l, a < l → Bm a l = 0) (hdiag : ∀ a, Bm a a ≠ 0)
    (h00 : Bm ⟨0, m_pos⟩ ⟨0, m_pos⟩ = 1) (a' : Matrix (Fin M1) (Fin m) E)
    (hrow : ∀ b, Sum.elim (fun l => (Pi.single l 1 : Fin m → E)) (fun r => a' r) (ssIdx b) -
        al (ss b) • (Pi.single ⟨0, m_pos⟩ 1 : Fin m → E) = Matrix.vecMul (ze b) Bm) :
    ∀ b, groundTaylorHom s0 ss pbst m_pos ssIdx al hal ze hρ0 hρ1 hze (ss b) = generatorSeries Bm a' (ssIdx b) := fun b => by
  rw [generatorSeries_eq_C_add_linearSubstForm ssIdx ze m_pos ss Bm (isUnit_det_of_lowerTriangular Bm htri hdiag) htri h00 al a' hrow b]
  exact groundTaylorHomOfNormLt_movingBasis s0 ss pbst al hal m_pos ssIdx ze _ b

theorem norm_groundTaylorHom_apply_le_one : ∀ c I, ‖groundTaylorHom s0 ss pbst m_pos ssIdx al hal ze hρ0 hρ1 hze c I‖ ≤ 1 :=
  fun c I => norm_coeff_groundTaylorHomOfNormLt_le_one s0 ss pbst al hal m_pos ssIdx ze _ hρ0 hρ1 hze c I

theorem exists_weighted_norm_groundTaylorHom_sub_C_le : ∀ R ε : ℝ, 1 ≤ R → 0 ≤ ε → ε < 1 → ρ' * R < 1 → ∃ r : ℝ, r < 1 ∧
    ∀ c (I : Fin m ⊕ Fin M1 →₀ ℕ),
      ‖coeff I (groundTaylorHom s0 ss pbst m_pos ssIdx al hal ze hρ0 hρ1 hze c - C (al c))‖ *
          R ^ (I.sum fun i n => Sum.elim (fun _ => n) (fun _ => 0) i) *
        ε ^ (I.sum fun i n => Sum.elim (fun _ => 0) (fun _ => n) i) ≤ r :=
  fun R ε hR hε hε1 hρR => exists_weighted_norm_groundTaylorHomOfNormLt_sub_C_le s0 ss pbst al hal m_pos ssIdx ze _ hρ0 hρ1 hze R ε hR hε hε1 hρR

theorem memWeightedTate_groundTaylorHom : ∀ R ε : ℝ, 1 ≤ R → 0 ≤ ε → ε < 1 → ρ' * R < 1 →
    ∀ c, MemWeightedTate R ε (groundTaylorHom s0 ss pbst m_pos ssIdx al hal ze hρ0 hρ1 hze c) :=
  fun R ε hR hε hε1 hρR c => memWeightedTate_groundTaylorHomOfNormLt s0 ss pbst al hal m_pos ssIdx ze _ hρ0 hρ1 hze R ε hR hε hε1 hρR c

end

end Desingularization.LogResolution.DeckTransformations.GroundTaylorHom

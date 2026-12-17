import Desingularization.LogResolution.IsometricExtensions.FiberSystem
import Desingularization.CompleteValuedFields.EvalTsum
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem

section
variable {P : Type u} [NormedField P]

lemma coeff_formalPartialDeriv {σ : Type} (b : σ) (f : MvPowerSeries σ P) (I : σ →₀ ℕ) :
    coeff I (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f) = ((I b + 1 : ℕ) : P) * coeff (I + Finsupp.single b 1) f := rfl

lemma constantCoeff_formalPartialDeriv {σ : Type} (b : σ) (f : MvPowerSeries σ P) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f) = coeff (Finsupp.single b 1) f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_formalPartialDeriv]; simp

lemma constantCoeff_jacobian {j : ℕ} (F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian F) = jacobianAtOrigin F := by
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian jacobianAtOrigin
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp [constantCoeff_formalPartialDeriv]

lemma jacobianAtOrigin_map {σ : Type} [Fintype σ] [DecidableEq σ] {Q : Type u} [NormedField Q] (g : P →+* Q)
    (F : σ → MvPowerSeries σ P) : jacobianAtOrigin (fun a => map g (F a)) = g (jacobianAtOrigin F) := by
  unfold jacobianAtOrigin
  rw [RingHom.map_det]
  congr 1

lemma formalPartialDeriv_C_add {σ : Type} (b : σ) (c : P) (f : MvPowerSeries σ P) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (C c + f) = Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f := by
  classical
  ext I
  rw [coeff_formalPartialDeriv, coeff_formalPartialDeriv, map_add, coeff_C]
  rw [if_neg (by intro h; have := congrArg (fun J => J b) h; simp at this), zero_add]

lemma jacobian_C_add {j : ℕ} (a : Fin j → P) (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (fun l => C (a l) + τ l) = Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian τ := by
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian; simp only [formalPartialDeriv_C_add]

lemma exists_eq_single_of_degree_eq_one {σ : Type} {d : σ →₀ ℕ} (h : d.degree = 1) : ∃ c, d = Finsupp.single c 1 := by
  classical
  have h1 : Multiset.card (Finsupp.toMultiset d) = 1 := by
    rw [Finsupp.card_toMultiset]; rw [Finsupp.degree] at h; exact h
  obtain ⟨c, hc⟩ := Multiset.card_eq_one.1 h1
  refine ⟨c, ?_⟩
  rw [← Finsupp.toMultiset_toFinsupp d, hc]; simp

end

section
variable {P : Type u} [NormedField P] {σ : Type} [Fintype σ] [DecidableEq σ]

lemma degree_le_order_prod_pow {τ : σ → MvPowerSeries σ P} (hτ : ∀ i, constantCoeff (τ i) = 0) (d : σ →₀ ℕ) :
    (d.degree : ℕ∞) ≤ order (d.prod fun s e => τ s ^ e) := by
  unfold Finsupp.prod
  refine le_trans ?_ (le_order_prod _ _)
  have : (d.degree : ℕ∞) = ∑ i ∈ d.support, ((d i : ℕ) : ℕ∞) := by
    show ((∑ i ∈ d.support, d i : ℕ) : ℕ∞) = _
    push_cast; rfl
  rw [this]
  exact Finset.sum_le_sum fun s _ => le_order_pow_of_constantCoeff_eq_zero _ (hτ s)

lemma coeff_single_one_prod_pow_eq_zero {τ : σ → MvPowerSeries σ P} (hτ : ∀ i, constantCoeff (τ i) = 0)
    (d : σ →₀ ℕ) (b : σ) (hd : d.degree ≠ 1) :
    coeff (Finsupp.single b 1) (d.prod fun s e => τ s ^ e) = 0 := by
  by_cases h0 : d.degree = 0
  · rw [Finsupp.degree_eq_zero_iff] at h0
    subst h0
    simp [coeff_one]
  · apply coeff_of_lt_order
    refine lt_of_lt_of_le ?_ (degree_le_order_prod_pow hτ d)
    rw [Finsupp.degree_single]
    exact_mod_cast (by omega : 1 < d.degree)

lemma coeff_single_one_subst {τ : σ → MvPowerSeries σ P} (hτ : ∀ i, constantCoeff (τ i) = 0)
    (f : MvPowerSeries σ P) (b : σ) :
    coeff (Finsupp.single b 1) (subst τ f) =
      ∑ c, coeff (Finsupp.single c 1) f * coeff (Finsupp.single b 1) (τ c) := by
  have hs : HasSubst τ := hasSubst_of_constantCoeff_zero hτ
  rw [coeff_subst hs, finsum_eq_sum_of_support_subset (s := Finset.univ.image fun c => Finsupp.single c 1)]
  · rw [Finset.sum_image (fun x _ y _ h => Finsupp.single_left_injective one_ne_zero h)]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [Finsupp.prod_single_index, smul_eq_mul]
  · intro d hd
    simp only [Function.mem_support] at hd
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
    by_contra hne
    apply hd
    have : d.degree ≠ 1 := fun h1 => by
      obtain ⟨c, hc⟩ := exists_eq_single_of_degree_eq_one h1
      exact hne ⟨c, hc.symm⟩
    rw [coeff_single_one_prod_pow_eq_zero hτ d b this, smul_zero]

theorem jacobianAtOrigin_subst {τ : σ → MvPowerSeries σ P} (hτ : ∀ i, constantCoeff (τ i) = 0)
    (F : σ → MvPowerSeries σ P) : jacobianAtOrigin (fun a => subst τ (F a)) = jacobianAtOrigin F * jacobianAtOrigin τ := by
  unfold jacobianAtOrigin
  rw [← Matrix.det_mul]
  congr 1
  ext a b
  simp [Matrix.mul_apply, coeff_single_one_subst hτ]

end

section
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Set
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {σ : Type}

theorem completeSpace_of_sphericallyComplete {F : Type*} [PseudoMetricSpace F] (h : Desingularization.AbsorbingWords.SphericallyComplete F) :
    CompleteSpace F := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose M hM using fun n : ℕ => Metric.cauchySeq_iff'.1 hu (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨z, hz⟩ := h (range fun n : ℕ => (u (M n), 1 / ((n : ℝ) + 1))) (range_nonempty _) (by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨u (max (M n) (M m)), (hM n _ (le_max_left _ _)).le, (hM m _ (le_max_right _ _)).le⟩)
  refine ⟨z, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨M n, fun m hm => ?_⟩
  have h1 := hM n m hm
  have h2 : dist z (u (M n)) ≤ 1 / ((n : ℝ) + 1) := mem_iInter₂.1 hz _ ⟨n, rfl⟩
  have := dist_triangle_right (u m) z (u (M n))
  linarith

lemma norm_eq_of_norm_sub_lt {x y : P} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  have h1 : ‖x‖ ≤ max ‖x - y‖ ‖y‖ := by
    simpa using IsUltrametricDist.norm_add_le_max (x - y) y
  have h2 : ‖y‖ ≤ max ‖y - x‖ ‖x‖ := by
    simpa using IsUltrametricDist.norm_add_le_max (y - x) x
  rw [norm_sub_rev] at h2
  have a1 : ‖x‖ ≤ ‖y‖ := h1.trans (max_le h.le le_rfl)
  have a2 : ‖y‖ ≤ ‖x‖ := by
    rcases le_max_iff.1 h2 with h5 | h5
    · linarith
    · exact h5
  exact le_antisymm a1 a2

lemma norm_coeff_formalPartialDeriv_le (b : σ) (f : MvPowerSeries σ P) (I : σ →₀ ℕ) :
    ‖coeff I (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f)‖ ≤ ‖coeff (I + Finsupp.single b 1) f‖ := by
  rw [coeff_formalPartialDeriv, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one P _)

lemma hasBoundedCoeffs_formalPartialDeriv (b : σ) {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f) := by
  obtain ⟨c, hc⟩ := hf; exact ⟨c, fun I => (norm_coeff_formalPartialDeriv_le b f I).trans (hc _)⟩

def boundedSubring (σ : Type) (P : Type u) [NormedField P] [IsUltrametricDist P] :
    Subring (MvPowerSeries σ P) where
  carrier := {f | HasBoundedCoeffs f}
  mul_mem' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul
  one_mem' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one
  add_mem' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add
  zero_mem' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero
  neg_mem' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_neg

variable [LinearOrder σ] [Finite σ] [CompleteSpace P]

noncomputable def evalRingHomBounded {a : σ → P} (ha : ∀ m, ‖a m‖ < 1) : boundedSubring σ P →+* P where
  toFun f := Desingularization.NonarchimedeanAnalysis.evalTsum a (f : MvPowerSeries σ P)
  map_one' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one a
  map_mul' f g := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul ha f.2 g.2
  map_zero' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero a
  map_add' f g := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add ha f.2 g.2

lemma evalTsum_jacobian {j : ℕ} (F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hF : ∀ x, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F x)) {a : Fin j → P}
    (ha : ∀ m, ‖a m‖ < 1) :
    Desingularization.NonarchimedeanAnalysis.evalTsum a (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian F) = Matrix.det (Matrix.of fun x b => Desingularization.NonarchimedeanAnalysis.evalTsum a (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (F x))) := by
  let M : Matrix (Fin j) (Fin j) (boundedSubring (Fin j) P) :=
    Matrix.of fun x b => ⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (F x), hasBoundedCoeffs_formalPartialDeriv b (hF x)⟩
  have h1 : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian F = (boundedSubring (Fin j) P).subtype M.det := by
    rw [RingHom.map_det]; rfl
  have h2 : Desingularization.NonarchimedeanAnalysis.evalTsum a (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian F) = evalRingHomBounded ha M.det := by rw [h1]; rfl
  rw [h2, RingHom.map_det]; rfl

lemma norm_evalTsum_sub_constantCoeff_le {a : σ → P} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (ha : ∀ m, ‖a m‖ ≤ ρ) (ha1 : ∀ m, ‖a m‖ < 1) {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : ∀ I, I ≠ 0 → ‖coeff I f‖ ≤ c) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum a f - constantCoeff f‖ ≤ c * ρ := by
  classical
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval ha1 hf).tsum_eq_add_tsum_ite 0]
  have h0 : coeff 0 f * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a 0 = constantCoeff f := by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_zero]
  rw [h0, add_sub_cancel_left]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (mul_nonneg hc0 hρ0) fun I => ?_
  split_ifs with hI
  · simp only [norm_zero]; positivity
  · rw [norm_mul]
    have h1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree hρ0 ha I
    have h2 : ρ ^ I.degree ≤ ρ :=
      pow_le_of_le_one hρ0 hρ1 (fun h => hI ((Finsupp.degree_eq_zero_iff I).1 h))
    exact mul_le_mul (hc I hI) (h1.trans h2) (norm_nonneg _) hc0

lemma norm_evalTsum_of_hasConstantNorm {j : ℕ} {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm f) {a : Fin j → P}
    (ha : ∀ m, ‖a m‖ < 1) : ‖Desingularization.NonarchimedeanAnalysis.evalTsum a f‖ = ‖constantCoeff f‖ := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  have hpos : 0 < ‖constantCoeff f‖ := norm_pos_iff.2 hf.1
  have := norm_evalTsum_sub_constantCoeff_le hρ0 hρ1.le hρ ha ⟨_, hf.2⟩ (norm_nonneg _) (fun I _ => hf.2 I)
  refine norm_eq_of_norm_sub_lt (lt_of_le_of_lt this ?_)
  nlinarith

end

end Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem

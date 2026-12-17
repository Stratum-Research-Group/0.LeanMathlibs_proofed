import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.BoundedOnPolydisc
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.WeightedBoundProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ σ' : Type}

theorem isBoundedOnPolydisc_inv {w : SeminormPoint vk K} {ρ : σ → ℝ} {F : MvPowerSeries σ K} (hρ : ∀ i, 0 ≤ ρ i)
    (hu : IsUnitIn w.R (constantCoeff F)) (hF : IsBoundedOnPolydisc w ρ F (w.v (constantCoeff F))) :
    IsBoundedOnPolydisc w ρ F⁻¹ (w.v (constantCoeff F))⁻¹ := by
  classical
  have hv := toFun_pos_and_inv_of_isUnitIn w hu
  have key : ∀ n : ℕ, ∀ d : σ →₀ ℕ, d.degree = n →
      coeff d F⁻¹ ∈ w.R ∧ w.v (coeff d F⁻¹) * radiusPow ρ d ≤ (w.v (constantCoeff F))⁻¹ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro d hd
      rw [coeff_inv]
      split_ifs with h0
      · refine ⟨hu.2.2, ?_⟩
        rw [h0, radiusPow_zero, mul_one, hv.2]
      · have hs := toFun_sum_mul_le w (Finset.HasAntidiagonal.antidiagonal d)
          (fun x => if x.2 < d then coeff x.1 F * coeff x.2 F⁻¹ else 0) (radiusPow_nonneg hρ d) zero_le_one
          (fun x hx => ?_)
        · refine ⟨w.R.mul_mem (w.R.neg_mem hu.2.2) hs.1, ?_⟩
          rw [w.mul _ (w.R.neg_mem hu.2.2) _ hs.1, toFun_neg w hu.2.2, hv.2, mul_assoc]
          calc (w.v (constantCoeff F))⁻¹ * (w.v _ * radiusPow ρ d) ≤ (w.v (constantCoeff F))⁻¹ * 1 :=
                mul_le_mul_of_nonneg_left hs.2 (inv_nonneg.2 hv.1.le)
            _ = _ := mul_one _
        · split_ifs with hlt
          · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
            have h1ne : x.1 ≠ 0 := by
              intro h; rw [h, zero_add] at hx; rw [hx] at hlt; exact lt_irrefl _ hlt
            have hdeg : x.2.degree < n := by
              rw [← hd, ← hx, map_add]
              have : 0 < x.1.degree := by
                rcases Nat.eq_zero_or_pos x.1.degree with h | h
                · exact absurd ((Finsupp.degree_eq_zero_iff _).1 h) h1ne
                · exact h
              omega
            have h2 := ih _ hdeg x.2 rfl
            have h1 := hF.1 x.1
            refine ⟨w.R.mul_mem h1 h2.1, ?_⟩
            rw [w.mul _ h1 _ h2.1, ← hx, radiusPow_add]
            calc w.v (coeff x.1 F) * w.v (coeff x.2 F⁻¹) * (radiusPow ρ x.1 * radiusPow ρ x.2)
                = (w.v (coeff x.1 F) * radiusPow ρ x.1) * (w.v (coeff x.2 F⁻¹) * radiusPow ρ x.2) := by ring
              _ ≤ w.v (constantCoeff F) * (w.v (constantCoeff F))⁻¹ :=
                mul_le_mul (hF.2 x.1) h2.2 (mul_nonneg (w.nonneg _) (radiusPow_nonneg hρ _)) hv.1.le
              _ = 1 := mul_inv_cancel₀ hv.1.ne'
          · exact ⟨w.R.zero_mem, by rw [toFun_zero, zero_mul]; exact zero_le_one⟩
  exact ⟨fun d => (key _ d rfl).1, fun d => (key _ d rfl).2⟩

theorem isInvariantUnderPolydisc_of_isLocalizationOf {w : SeminormPoint vk K} {ρ : σ → ℝ} (τ : PowerSeriesHom vk K σ) {A : Subalgebra vk.integer K} (hρ : ∀ i, 0 ≤ ρ i)
    (hτ : IsDeformationMap τ) (hA : IsLocalizationOf A w.R) (h : ∀ f ∈ A, IsBoundedOnPolydisc w ρ (τ f) (w.v f)) : IsInvariantUnderPolydisc w ρ τ := by
  intro x hx
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hA.2 x hx
  have hcb : constantCoeff (τ b) = b := hτ b
  have e : τ b⁻¹ = (τ b)⁻¹ := by
    rw [MvPowerSeries.eq_inv_iff_mul_eq_one (by rw [hcb]; exact hbu.2.1), ← map_mul,
      inv_mul_cancel₀ hbu.2.1, map_one]
  have hbinv : IsBoundedOnPolydisc w ρ (τ b⁻¹) (w.v b⁻¹) := by
    have hi := isBoundedOnPolydisc_inv hρ (by rw [hcb]; exact hbu) (by rw [hcb]; exact h b hb)
    rw [hcb] at hi
    rw [e, (toFun_pos_and_inv_of_isUnitIn w hbu).2]
    exact hi
  have hm := isBoundedOnPolydisc_mul hρ (h a ha) hbinv
  rw [div_eq_mul_inv, map_mul, w.mul _ (hA.1 ha) _ hbu.2.2]
  exact hm

theorem isBoundedOnPolydisc_pow {w : SeminormPoint vk K} {ρ : σ → ℝ} {F : MvPowerSeries σ K} {t : ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    (hF : IsBoundedOnPolydisc w ρ F t) (n : ℕ) : IsBoundedOnPolydisc w ρ (F ^ n) (t ^ n) := by
  induction n with
  | zero =>
    have := isBoundedOnPolydisc_C (w := w) (ρ := ρ) w.R.one_mem
    rwa [map_one, w.one] at this
  | succ n ih => rw [pow_succ, pow_succ]; exact isBoundedOnPolydisc_mul hρ ih hF

theorem isBoundedOnPolydisc_finsuppProd_pow {w : SeminormPoint vk K} (d : σ →₀ ℕ) (c : σ → MvPowerSeries σ' K) (ρ : σ → ℝ) {ρ' : σ' → ℝ}
    (hρ' : ∀ i, 0 ≤ ρ' i) (hc : ∀ i, IsBoundedOnPolydisc w ρ' (c i) (ρ i)) :
    IsBoundedOnPolydisc w ρ' (d.prod fun s e => c s ^ e) (radiusPow ρ d) := by
  classical
  unfold radiusPow Finsupp.prod
  induction d.support using Finset.induction_on with
  | empty =>
    have := isBoundedOnPolydisc_C (w := w) (ρ := ρ') w.R.one_mem
    rw [map_one, w.one] at this
    simpa using this
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact isBoundedOnPolydisc_mul hρ' (isBoundedOnPolydisc_pow hρ' (hc a) _) ih

theorem isBoundedOnPolydisc_subst {w : SeminormPoint vk K} {ρ : σ → ℝ} {ρ' : σ' → ℝ} [Finite σ] {F : MvPowerSeries σ K}
    {c : σ → MvPowerSeries σ' K} {t : ℝ} (hρ' : ∀ i, 0 ≤ ρ' i) (hF : IsBoundedOnPolydisc w ρ F t)
    (hc : ∀ i, constantCoeff (c i) = 0 ∧ IsBoundedOnPolydisc w ρ' (c i) (ρ i)) : IsBoundedOnPolydisc w ρ' (MvPowerSeries.subst c F) t := by
  have ha : HasSubst c := hasSubst_of_constantCoeff_zero (fun i => (hc i).1)
  have ht := (toFun_constantCoeff_le_and_nonneg hF).2
  have key : ∀ e, coeff e (MvPowerSeries.subst c F) ∈ w.R ∧
      w.v (coeff e (MvPowerSeries.subst c F)) * radiusPow ρ' e ≤ t := by
    intro e
    rw [coeff_subst ha]
    refine toFun_finsum_mul_le w _ (radiusPow_nonneg hρ' e) ht (fun d => ?_)
    have hP := isBoundedOnPolydisc_finsuppProd_pow (w := w) d c ρ hρ' (fun i => (hc i).2)
    rw [smul_eq_mul]
    refine ⟨w.R.mul_mem (hF.1 d) (hP.1 e), ?_⟩
    rw [w.mul _ (hF.1 d) _ (hP.1 e), mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hP.2 e) (w.nonneg _)).trans (hF.2 d)
  exact ⟨fun e => (key e).1, fun e => (key e).2⟩

theorem isBoundedOnPolydisc_rescale_iff {w : SeminormPoint vk K} {ρ : σ → ℝ} {F : MvPowerSeries σ K} {v : σ → K} {t : ℝ}
    (hv : ∀ i, IsUnitIn w.R (v i)) : IsBoundedOnPolydisc w ρ (rescale v F) t ↔ IsBoundedOnPolydisc w (fun i => w.v (v i) * ρ i) F t := by
  have hP : ∀ d : σ →₀ ℕ, (d.prod fun i n => v i ^ n) ∈ w.R ∧
      w.v (d.prod fun i n => v i ^ n) = radiusPow (fun i => w.v (v i)) d :=
    fun d => toFun_finsuppProd_pow w d v (fun i => (hv i).1)
  have hQ : ∀ d : σ →₀ ℕ, (d.prod fun i n => (v i)⁻¹ ^ n) ∈ w.R :=
    fun d => (toFun_finsuppProd_pow w d (fun i => (v i)⁻¹) (fun i => (hv i).2.2)).1
  have hPQ : ∀ d : σ →₀ ℕ, (d.prod fun i n => (v i)⁻¹ ^ n) * (d.prod fun i n => v i ^ n) = 1 := by
    intro d
    rw [← Finsupp.prod_mul]
    unfold Finsupp.prod
    exact Finset.prod_eq_one (fun i _ => by
      show (v i)⁻¹ ^ d i * v i ^ d i = 1
      rw [← mul_pow, inv_mul_cancel₀ (hv i).2.1, one_pow])
  have e : ∀ d, coeff d F ∈ w.R → w.v (coeff d (rescale v F)) * radiusPow ρ d =
      w.v (coeff d F) * radiusPow (fun i => w.v (v i) * ρ i) d := by
    intro d hd
    rw [coeff_rescale, w.mul _ (hP d).1 _ hd, (hP d).2, radiusPow_mul]
    ring
  constructor
  · rintro ⟨h1, h2⟩
    have hc : ∀ d, coeff d F ∈ w.R := fun d => by
      have := w.R.mul_mem (hQ d) (h1 d)
      rwa [coeff_rescale, ← mul_assoc, hPQ d, one_mul] at this
    exact ⟨hc, fun d => (e d (hc d)) ▸ h2 d⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun d => ?_, fun d => (e d (h1 d)).symm ▸ h2 d⟩
    rw [coeff_rescale]
    exact w.R.mul_mem (hP d).1 (h1 d)

theorem exists_isDeformationMap_rescaleBy (τ : PowerSeriesHom vk K σ) (v : σ → K) (hτ : IsDeformationMap τ) :
    ∃ τ' : PowerSeriesHom vk K σ, IsDeformationMap τ' ∧ ∀ f, τ' f = rescaleBy v τ f := by
  classical
  refine ⟨{ toRingHom := (rescale v).comp τ.toRingHom, commutes' := fun c => ?_ }, fun f => ?_,
    fun f => rfl⟩
  · show rescale v (τ (algebraMap k K c)) = algebraMap k (MvPowerSeries σ K) c
    rw [τ.commutes, MvPowerSeries.algebraMap_apply]
    ext d
    rw [coeff_rescale, coeff_C]
    split_ifs with h
    · rw [h, Finsupp.prod_zero_index, one_mul]
    · rw [mul_zero]
  · show constantCoeff (rescale v (τ f)) = f
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, Finsupp.prod_zero_index, one_mul,
      coeff_zero_eq_constantCoeff_apply]
    exact hτ f

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.WeightedBoundProperties

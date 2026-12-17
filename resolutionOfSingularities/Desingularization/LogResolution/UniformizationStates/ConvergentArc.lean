import Desingularization.LogResolution.UniformizationStates.WeightedCoeffDecay
import Desingularization.LogResolution.UniformizationStates.ConvergentArcs
import Desingularization.LogResolution.UniformizationStates.PBasisWeightedCoeffDecay
open scoped NNReal
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.ConvergentArcs

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]
  {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]

theorem isGaussBoundedBy_of_isConvergentArc (v : Valuation K ℝ≥0) (η : K →ₐ[k] P) (φ : K →ₐ[k] PowerSeries P) (Λ : ℝ)
    (hη : ∀ g, ‖η g‖ = v g) (harc : IsConvergentArc η φ Λ) (h : K) : IsGaussBoundedBy Λ (φ h) (v h) := by
  intro m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [harc.const, hη]
  · by_cases h0 : h = 0
    · simp [h0]
    · rw [← hη]; exact (harc.coeff_mul_pow_degree_lt h h0 m hm).le

theorem weightedCoeffTendstoZero_of_isConvergentArc (η : K →ₐ[k] P) (φ : K →ₐ[k] PowerSeries P) (Λ : ℝ)
    (harc : IsConvergentArc η φ Λ) (h : K) : WeightedCoeffTendstoZero Λ (φ h) := by
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 (harc.conv h)).2 ε hε)
  exact ⟨N, fun m hm => (hN m hm).le⟩

theorem constantCoeff_subst_of_constantCoeff_eq_zero {n : ℕ} (a : Fin n → PowerSeries K)
    (ha0 : ∀ i, PowerSeries.constantCoeff (a i) = 0) (f : MvPowerSeries (Fin n) K) :
    PowerSeries.constantCoeff (subst (S := K) (fun i => (a i : MvPowerSeries Unit K)) f) =
      constantCoeff f := by
  classical
  have ha : HasSubst (fun i => (a i : MvPowerSeries Unit K)) := hasSubst_of_constantCoeff_zero ha0
  change MvPowerSeries.constantCoeff _ = _
  rw [constantCoeff_subst ha, finsum_eq_single _ (0 : Fin n →₀ ℕ)]
  · simp
  · intro d hd
    obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra h; push Not at h; exact hd (Finsupp.ext h)
    rw [Finsupp.prod, map_prod, Finset.prod_eq_zero (i := i) (Finsupp.mem_support_iff.2 hi),
      smul_zero]
    rw [map_pow]
    have : MvPowerSeries.constantCoeff (a i : MvPowerSeries Unit K) = 0 := ha0 i
    rw [this, zero_pow hi]

theorem exists_one_lt_sq_mul_lt_one (c0 : ℝ≥0) (h0 : 0 < c0) (h1 : c0 < 1) : ∃ c : ℝ≥0, 1 < c ∧ c ^ 2 * c0 < 1 := by
  refine ⟨NNReal.sqrt ((1 + c0⁻¹) / 2), ?_, ?_⟩
  · have : 1 < c0⁻¹ := one_lt_inv₀ h0 |>.2 h1
    have h2 : (1 : ℝ≥0) < (1 + c0⁻¹) / 2 := by
      rw [lt_div_iff₀ (by norm_num)]
      calc (1 : ℝ≥0) * 2 = 1 + 1 := by norm_num
        _ < 1 + c0⁻¹ := by gcongr
    calc (1 : ℝ≥0) = NNReal.sqrt 1 := NNReal.sqrt_one.symm
      _ < _ := NNReal.sqrt_lt_sqrt.2 h2
  · rw [NNReal.sq_sqrt, div_mul_eq_mul_div, add_mul, inv_mul_cancel₀ h0.ne', one_mul,
      div_lt_one (by norm_num)]
    calc c0 + 1 < 1 + 1 := by gcongr
      _ = 2 := by norm_num

theorem exists_powerSeries_algHom_approx_arc {p : ℕ} [Fact p.Prime] [CharP k p] (hopb : ExistsOrthoPBasisOfThick k p) (htay : TaylorMapBound k p) (v : Valuation K ℝ≥0)
    (hK : HasFinitePBasis K) (hth : HasBoundedDerivations k v) (η : K →ₐ[k] P)
    (φ : K →ₐ[k] PowerSeries P) (Λ : ℝ) (hη : ∀ g, ‖η g‖ = v g) (harc : IsConvergentArc η φ Λ)
    (hrows : ArcRowsNear η φ Λ (Set.range η)) :
    ∃ (θ : K →ₐ[k] PowerSeries K) (c' : ℝ), 0 ≤ c' ∧ c' < 1 ∧ (∀ g, familyCoeff θ 0 g = g) ∧
      (∀ g m, ‖η (familyCoeff θ m g) - PowerSeries.coeff m (φ g)‖ * Λ ^ m ≤ c' * v g) ∧
      (∀ g, WeightedCoeffTendstoZero Λ (PowerSeries.map (η : K →+* P) (θ g))) ∧
      ∃ (n : ℕ) (τ : Fin n → K), IsSeparatingBasis k τ ∧ ∀ i, ∃ N, ∀ m, N < m → familyCoeff θ m (τ i) = 0 := by
  classical
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have hΛ : 0 < Λ := harc.pos
  obtain ⟨c1, hc1, hrow⟩ := hrows
  set c0 : ℝ≥0 := ⟨max c1 (1 / 2), le_max_of_le_right (by norm_num)⟩ with hc0
  have hc0r : (c0 : ℝ) = max c1 (1 / 2) := rfl
  have hc0pos : 0 < c0 := by
    rw [← NNReal.coe_pos, hc0r]; exact lt_max_of_lt_right (by norm_num)
  have hc0lt : c0 < 1 := by
    rw [← NNReal.coe_lt_coe, hc0r, NNReal.coe_one]; exact max_lt hc1 (by norm_num)
  have hc1c0 : c1 ≤ c0 := by rw [hc0r]; exact le_max_left _ _
  obtain ⟨c, hc1', hcc⟩ := exists_one_lt_sq_mul_lt_one c0 hc0pos hc0lt
  obtain ⟨n, τ, hopbτ, hsepτ⟩ := hopb K v hK hth c hc1'
  obtain ⟨T, hT0, hT1, hTb⟩ := htay K n τ hsepτ
  have hTb' := fun g I => hTb v c hc1'.le hopbτ g I
  have hτ0 : ∀ i, τ i ≠ 0 := fun i => ne_zero_of_isPBasis p hsepτ i
  have hvτ : ∀ i, 0 < (v (τ i) : ℝ) := fun i => by
    rw [NNReal.coe_pos, pos_iff_ne_zero]; exact (Valuation.ne_zero_iff v).2 (hτ0 i)
  have hN : ∀ i, ∃ N, ∀ m, N ≤ m → ‖PowerSeries.coeff m (φ (τ i))‖ * Λ ^ m ≤ c0 * v (τ i) :=
    fun i => weightedCoeffTendstoZero_of_isConvergentArc η φ Λ harc (τ i) _ (mul_pos (by exact_mod_cast hc0pos) (hvτ i))
  choose N hN using hN
  have hsel' : ∀ g m, 0 < m → ∃ y : K,
      ‖PowerSeries.coeff m (φ g) - η y‖ * Λ ^ m ≤ c1 * ‖η g‖ := by
    intro g m hm
    obtain ⟨a, ⟨y, rfl⟩, h⟩ := hrow g m hm
    exact ⟨y, h⟩
  choose! sel hsel using hsel'
  let cf : Fin n → ℕ → K := fun i m => if 0 < m ∧ m < N i then sel (τ i) m else 0
  let a : Fin n → PowerSeries K := fun i => PowerSeries.mk (cf i)
  have ha0 : ∀ i, PowerSeries.constantCoeff (a i) = 0 := fun i => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [a, cf]
  have ha : HasSubst (fun i => (a i : MvPowerSeries Unit K)) := hasSubst_of_constantCoeff_zero ha0
  let θ : K →ₐ[k] PowerSeries K := ((substAlgHom ha).restrictScalars k).comp T
  have hθ : ∀ g, θ g = subst (fun i => (a i : MvPowerSeries Unit K)) (T g) := fun g => by
    simp [θ]
  have hθ0 : ∀ g, familyCoeff θ 0 g = g := fun g => by
    rw [familyCoeff, PowerSeries.coeff_zero_eq_constantCoeff_apply, hθ, constantCoeff_subst_of_constantCoeff_eq_zero a ha0, hT0]
  have hθτ : ∀ i m, 0 < m → familyCoeff θ m (τ i) = cf i m := by
    intro i m hm
    rw [familyCoeff, hθ, hT1, subst_add ha, subst_C, subst_X ha]
    change PowerSeries.coeff m (PowerSeries.C (τ i) + a i) = _
    rw [map_add, PowerSeries.coeff_C, if_neg hm.ne', zero_add]
    simp [a]
  let χ : K →ₐ[k] PowerSeries P := (PowerSeries.mapAlgHom η).comp θ
  have hχm : ∀ g, χ g = PowerSeries.map (η : K →+* P) (θ g) := fun g => rfl
  have hχ : ∀ g m, PowerSeries.coeff m (χ g) = η (familyCoeff θ m g) := fun g m => by
    rw [hχm, PowerSeries.coeff_map]; rfl
  let δ : Fin n → PowerSeries P := fun i => χ (τ i) - φ (τ i)
  have hc0' : ∀ g, PowerSeries.coeff 0 (φ g) = η g := harc.const
  have hδ0 : ∀ i, PowerSeries.constantCoeff (δ i) = 0 := fun i => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [δ, map_sub, hχ, hθ0, hc0', sub_self]
  have hχ0 : ∀ g, PowerSeries.constantCoeff (χ g) = PowerSeries.constantCoeff (φ g) := fun g => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      hχ, hθ0, hc0']
  have hχτ : ∀ i, χ (τ i) = φ (τ i) + δ i := fun i => by simp [δ]
  have hδc : ∀ i m, N i ≤ m → 0 < m → PowerSeries.coeff m (δ i) = -PowerSeries.coeff m (φ (τ i)) := by
    intro i m hm hm0
    simp only [δ, map_sub, hχ, hθτ i m hm0, cf]
    rw [if_neg (by omega), map_zero, zero_sub]
  have hδb : ∀ i, IsGaussBoundedBy Λ (δ i) (c0 * v (τ i)) := by
    intro i m
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hδ0]; simp; positivity
    by_cases hmN : m < N i
    · have : PowerSeries.coeff m (δ i) = η (sel (τ i) m) - PowerSeries.coeff m (φ (τ i)) := by
        simp only [δ, map_sub, hχ, hθτ i m hm0, cf, if_pos (And.intro hm0 hmN)]
      rw [this, norm_sub_rev]
      refine (hsel (τ i) m hm0).trans ?_
      rw [hη]
      exact mul_le_mul_of_nonneg_right hc1c0 (by positivity)
    · rw [hδc i m (not_lt.1 hmN) hm0, norm_neg]
      exact hN i m (not_lt.1 hmN)
  have hδn : ∀ i, WeightedCoeffTendstoZero Λ (δ i) := by
    intro i ε hε
    obtain ⟨M, hM⟩ := weightedCoeffTendstoZero_of_isConvergentArc η φ Λ harc (τ i) ε hε
    refine ⟨max M (max (N i) 1), fun m hm => ?_⟩
    rw [hδc i m (by omega) (by omega), norm_neg]
    exact hM m (by omega)
  have hφb := isGaussBoundedBy_of_isConvergentArc v η φ Λ hη harc
  have hφn := weightedCoeffTendstoZero_of_isConvergentArc η φ Λ harc
  refine ⟨θ, ((c ^ 2 * c0 : ℝ≥0) : ℝ), by positivity, by exact_mod_cast hcc, hθ0, ?_, ?_,
    n, τ, hsepτ, ?_⟩
  · intro g m
    have := norm_coeff_sub_mul_pow_le_of_isPBasis τ p hsepτ T hT0 hT1 φ χ δ hδ0 hχ0 hχτ v hΛ c c0 hcc.le hTb' hφb hδb g m
    rw [hχ] at this
    simpa using this
  · intro g
    rw [← hχm]
    exact weightedCoeffTendstoZero_of_taylor_of_isPBasis τ p hsepτ T hT0 hT1 φ χ δ hδ0 hχ0 hχτ v hΛ c c0 hcc hTb' hφb hδb hφn hδn g
  · intro i
    refine ⟨N i, fun m hm => ?_⟩
    rw [hθτ i m (by omega)]
    simp only [cf]
    rw [if_neg (by omega)]

end Desingularization.LogResolution.AlgClosedValuedFields.ConvergentArcs

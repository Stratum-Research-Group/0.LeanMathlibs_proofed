import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.ExpansionInHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PowerSeriesCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
universe rbu
private theorem Desingularization.SemistableReduction.toFun_algebraMap_coe_integer_le_one {k K : Type rbu} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
    (w : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint vk K) (c : vk.integer) : w.v (algebraMap k K (c : k)) ≤ 1 := by
  rcases w.triv with h | h
  · rw [h]; exact_mod_cast (Valuation.mem_integer_iff _ _).mp c.2
  · by_cases h0 : (c : k) = 0
    · rw [h0, map_zero]
      have h1 := w.mul 0 w.R.zero_mem 0 w.R.zero_mem
      rw [mul_zero] at h1
      nlinarith [w.nonneg 0]
    · exact (h _ h0).le

noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.HenselizationField
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsometricAutomorphisms Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

def unitBall (η : SeminormPoint vk K) (hR : η.R = ⊤) : Subalgebra vk.integer K where
  carrier := {x | η.v x ≤ 1}
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at *
    rw [η.mul x (by rw [hR]; trivial) y (by rw [hR]; trivial)]
    exact mul_le_one₀ hx (η.nonneg _) hy
  one_mem' := by simp only [Set.mem_ofPred_eq]; rw [η.one]
  add_mem' {x y} hx hy := (η.add x (by rw [hR]; trivial) y (by rw [hR]; trivial)).trans (max_le hx hy)
  zero_mem' := by simp only [Set.mem_ofPred_eq]; rw [toFun_zero]; exact zero_le_one
  algebraMap_mem' c := (Desingularization.SemistableReduction.toFun_algebraMap_coe_integer_le_one η c)

def closedBall (η : SeminormPoint vk K) (hR : η.R = ⊤) (t : ℝ) (ht : 0 ≤ t) : Submodule (unitBall η hR) K where
  carrier := {x | η.v x ≤ t}
  add_mem' {x y} hx hy := (η.add x (by rw [hR]; trivial) y (by rw [hR]; trivial)).trans (max_le hx hy)
  zero_mem' := by simp only [Set.mem_ofPred_eq]; rw [toFun_zero]; exact ht
  smul_mem' r x hx := by
    simp only [Set.mem_ofPred_eq] at *
    show η.v ((r : K) * x) ≤ t
    rw [η.mul _ (by rw [hR]; trivial) _ (by rw [hR]; trivial)]
    calc η.v r * η.v x ≤ 1 * t := mul_le_mul r.2 hx (η.nonneg _) zero_le_one
      _ = t := one_mul t

variable {σ : Type} {p : LocalPresentation vk K}

noncomputable def inverseSubst (p : LocalPresentation vk K) : Fin p.N → MvPowerSeries (Fin p.N) K :=
  fun i => if p.ε i then -X i * (1 + C p.T * X i)⁻¹ else -X i

theorem constantCoeff_inverseSubst (p : LocalPresentation vk K) (i : Fin p.N) : constantCoeff (inverseSubst p i) = 0 := by
  unfold inverseSubst; split_ifs <;> simp

theorem hasSubst_inverseSubst (p : LocalPresentation vk K) : HasSubst (inverseSubst p) := hasSubst_of_constantCoeff_zero (constantCoeff_inverseSubst p)

theorem inverseDeformation_eq_subst (p : LocalPresentation vk K) (f : K) : inverseDeformation p f = subst (inverseSubst p) (p.τ f) := rfl

theorem one_add_C_mul_X_mul_inv (T : K) (i : σ) : (1 + C T * X i : MvPowerSeries σ K) * (1 + C T * X i)⁻¹ = 1 :=
  MvPowerSeries.mul_inv_cancel _ (by simp)

theorem hasCoeffsIn_unitBall_inverseSubst {η : SeminormPoint vk K} (hR : η.R = ⊤) {p : LocalPresentation vk K} (hT : η.v p.T ≤ 1) (i : Fin p.N) :
    HasCoeffsIn ((unitBall η hR : Subalgebra vk.integer K) : Set K) (inverseSubst p i) := by
  have hX : HasCoeffsIn ((unitBall η hR : Subalgebra vk.integer K) : Set K) (X i : MvPowerSeries (Fin p.N) K) := by
    intro d; rw [coeff_X]; split_ifs
    · exact (unitBall η hR).one_mem
    · exact (unitBall η hR).zero_mem
  have hCoeffsConstT : HasCoeffsIn ((unitBall η hR : Subalgebra vk.integer K) : Set K) (C p.T : MvPowerSeries (Fin p.N) K) := by
    intro d; rw [coeff_C]; split_ifs
    · exact hT
    · exact (unitBall η hR).zero_mem
  rw [hasCoeffsIn_iff_mem_range_map] at hX hCoeffsConstT ⊢
  unfold inverseSubst; split_ifs
  · have hu : HasCoeffsIn ((unitBall η hR : Subalgebra vk.integer K) : Set K) (1 + C p.T * X i : MvPowerSeries (Fin p.N) K) :=
      (hasCoeffsIn_iff_mem_range_map _ _).2 (add_mem (one_mem _) (mul_mem hCoeffsConstT hX))
    have hinv := (hasCoeffsIn_inv_and_mul_inv_eq_one hu (by simpa using (show IsUnitIn (unitBall η hR) 1 from
      ⟨(unitBall η hR).one_mem, one_ne_zero, by rw [inv_one]; exact (unitBall η hR).one_mem⟩))).1
    exact mul_mem (neg_mem hX) ((hasCoeffsIn_iff_mem_range_map _ _).1 hinv)
  · exact neg_mem hX

theorem toFun_coeff_subst_inverseSubst_le {η : SeminormPoint vk K} (hR : η.R = ⊤) {p : LocalPresentation vk K} (hT : η.v p.T ≤ 1) {F : MvPowerSeries (Fin p.N) K}
    {t : ℝ} (ht : 0 ≤ t) (hF : ∀ d, η.v (coeff d F) ≤ t) (e : Fin p.N →₀ ℕ) :
    η.v (coeff e (subst (inverseSubst p) F)) ≤ t := by
  have hs : HasCoeffsIn (span (unitBall η hR) {x | η.v x ≤ t}) (subst (inverseSubst p) F) :=
    hasCoeffsIn_span_subst_of_hasCoeffsInWithoutConstant (fun i => ⟨hasCoeffsIn_unitBall_inverseSubst hR hT i, constantCoeff_inverseSubst p i⟩) (fun d => Submodule.subset_span (hF d))
  have hle : Submodule.span (unitBall η hR) {x | η.v x ≤ t} ≤ closedBall η hR t ht := Submodule.span_le.2 fun _ h => h
  exact hle (hs e)

theorem subst_neg_of_hasSubst {a : Fin p.N → MvPowerSeries (Fin p.N) K} (ha : HasSubst a) (f : MvPowerSeries (Fin p.N) K) :
    subst a (-f) = -subst a f := by
  rw [← coe_substAlgHom ha, map_neg]

theorem subst_one_of_hasSubst {a : Fin p.N → MvPowerSeries (Fin p.N) K} (ha : HasSubst a) :
    subst a (1 : MvPowerSeries (Fin p.N) K) = 1 := by
  rw [← coe_substAlgHom ha, map_one]

theorem subst_inverseSubst_inverseSubst_apply (p : LocalPresentation vk K) (i : Fin p.N) : subst (inverseSubst p) (inverseSubst p i) = X i := by
  have ha := hasSubst_inverseSubst p
  by_cases he : p.ε i
  · obtain ⟨u, hud⟩ : ∃ u : MvPowerSeries (Fin p.N) K, u = 1 + C p.T * X i := ⟨_, rfl⟩
    have hu : u * u⁻¹ = 1 := by rw [hud]; exact one_add_C_mul_X_mul_inv p.T i
    have hsbi : inverseSubst p i = -X i * u⁻¹ := by simp [inverseSubst, he, hud]
    have hsi : subst (inverseSubst p) (X i : MvPowerSeries (Fin p.N) K) = -X i * u⁻¹ := by rw [subst_X ha, hsbi]
    have hsu' : subst (inverseSubst p) u = u⁻¹ := by
      rw [hud, subst_add ha, subst_mul ha, subst_C, hsi, subst_one_of_hasSubst ha]
      have e2 : u - C p.T * X i - 1 = 0 := by rw [hud]; ring
      have hC : algebraMap K (MvPowerSeries (Fin p.N) K) p.T = C p.T := by
        rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
      rw [← hud]
      try rw [hC]
      linear_combination (-1 : MvPowerSeries (Fin p.N) K) * hu + u⁻¹ * e2
    have hsuinv : subst (inverseSubst p) u⁻¹ = u := by
      have h1 : subst (inverseSubst p) u * subst (inverseSubst p) u⁻¹ = 1 := by
        rw [← subst_mul ha, hu, subst_one_of_hasSubst ha]
      rw [hsu'] at h1
      have h2 : u * (u⁻¹ * subst (inverseSubst p) u⁻¹) = u := by rw [h1, mul_one]
      rw [← mul_assoc, hu, one_mul] at h2
      exact h2
    rw [hsbi, subst_mul ha, subst_neg_of_hasSubst ha, hsi, hsuinv]
    have : -(-X i * u⁻¹) * u = X i * (u * u⁻¹) := by ring
    rw [this, hu, mul_one]
  · have hsbi : inverseSubst p i = -X i := by simp [inverseSubst, he]
    rw [hsbi, subst_neg_of_hasSubst ha, subst_X ha, hsbi, neg_neg]

theorem subst_inverseSubst_subst_inverseSubst (p : LocalPresentation vk K) (F : MvPowerSeries (Fin p.N) K) : subst (inverseSubst p) (subst (inverseSubst p) F) = F := by
  rw [subst_comp_subst_apply (hasSubst_inverseSubst p) (hasSubst_inverseSubst p)]
  have : (fun i => subst (inverseSubst p) (inverseSubst p i)) = X := funext (subst_inverseSubst_inverseSubst_apply p)
  rw [this, subst_self]; rfl

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.HenselizationField

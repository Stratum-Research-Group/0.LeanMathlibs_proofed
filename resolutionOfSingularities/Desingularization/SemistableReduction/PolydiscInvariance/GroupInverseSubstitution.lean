import Desingularization.SemistableReduction.PolydiscInvariance.ExpandHenselization
import Desingularization.SemistableReduction.SeriesFamilies.SeriesSubring
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.Henselization
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.CubeTranslations.GaussNormIsometries Desingularization.SemistableReduction.BallFamilies.FlattenSeries
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def unitBall (η : Desingularization.LogRegularModels.SeminormPoint k K) (hR : η.R = ⊤) : Subalgebra k K where
  carrier := {x | η.v x ≤ 1}
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at *
    rw [η.mul x (by rw [hR]; trivial) y (by rw [hR]; trivial)]
    exact mul_le_one₀ hx (η.nonneg _) hy
  one_mem' := by simp only [Set.mem_ofPred_eq]; rw [η.one]
  add_mem' {x y} hx hy := (η.add x (by rw [hR]; trivial) y (by rw [hR]; trivial)).trans (max_le hx hy)
  zero_mem' := by simp only [Set.mem_ofPred_eq]; rw [toFun_zero]; exact zero_le_one
  algebraMap_mem' c := η.triv c

def ballSubmodule (η : Desingularization.LogRegularModels.SeminormPoint k K) (hR : η.R = ⊤) (t : ℝ) (ht : 0 ≤ t) : Submodule (unitBall η hR) K where
  carrier := {x | η.v x ≤ t}
  add_mem' {x y} hx hy := (η.add x (by rw [hR]; trivial) y (by rw [hR]; trivial)).trans (max_le hx hy)
  zero_mem' := by simp only [Set.mem_ofPred_eq]; rw [toFun_zero]; exact ht
  smul_mem' r x hx := by
    simp only [Set.mem_ofPred_eq] at *
    show η.v ((r : K) * x) ≤ t
    rw [η.mul _ (by rw [hR]; trivial) _ (by rw [hR]; trivial)]
    calc η.v r * η.v x ≤ 1 * t := mul_le_mul r.2 hx (η.nonneg _) zero_le_one
      _ = t := one_mul t

variable {σ : Type} {p : LocalPresentation k K}

noncomputable def groupInverseSubst (p : LocalPresentation k K) : Fin p.N → MvPowerSeries (Fin p.N) K :=
  fun i => if p.ε i then -X i * (1 + C p.T * X i)⁻¹ else -X i

theorem constantCoeff_groupInverseSubst (p : LocalPresentation k K) (i : Fin p.N) : constantCoeff (groupInverseSubst p i) = 0 := by
  unfold groupInverseSubst; split_ifs <;> simp

theorem hasSubst_groupInverseSubst (p : LocalPresentation k K) : HasSubst (groupInverseSubst p) := hasSubst_of_constantCoeff_zero (constantCoeff_groupInverseSubst p)

theorem inverseSeries_eq_subst (p : LocalPresentation k K) (f : K) : inverseSeries p f = subst (groupInverseSubst p) (p.τ f) := rfl

theorem one_add_C_mul_X_mul_inv (T : K) (i : σ) : (1 + C T * X i : MvPowerSeries σ K) * (1 + C T * X i)⁻¹ = 1 :=
  MvPowerSeries.mul_inv_cancel _ (by simp)

theorem hasCoeffsIn_unitBall_groupInverseSubst {η : Desingularization.LogRegularModels.SeminormPoint k K} (hR : η.R = ⊤) {p : LocalPresentation k K} (hT : η.v p.T ≤ 1) (i : Fin p.N) :
    HasCoeffsIn ((unitBall η hR : Subalgebra k K) : Set K) (groupInverseSubst p i) := by
  have hX : HasCoeffsIn ((unitBall η hR : Subalgebra k K) : Set K) (X i : MvPowerSeries (Fin p.N) K) := by
    intro d; rw [coeff_X]; split_ifs
    · exact (unitBall η hR).one_mem
    · exact (unitBall η hR).zero_mem
  have hCoeffsInUnitBall : HasCoeffsIn ((unitBall η hR : Subalgebra k K) : Set K) (C p.T : MvPowerSeries (Fin p.N) K) := by
    intro d; rw [coeff_C]; split_ifs
    · exact hT
    · exact (unitBall η hR).zero_mem
  rw [hasCoeffsIn_iff_mem_seriesSubring] at hX hCoeffsInUnitBall ⊢
  unfold groupInverseSubst; split_ifs
  · have hu : HasCoeffsIn ((unitBall η hR : Subalgebra k K) : Set K) (1 + C p.T * X i : MvPowerSeries (Fin p.N) K) :=
      (hasCoeffsIn_iff_mem_seriesSubring _ _).2 (add_mem (one_mem _) (mul_mem hCoeffsInUnitBall hX))
    have hinv := (hasCoeffsIn_inv_of_isUnit hu (by simpa using (show Desingularization.LogRegularModels.IsUnitIn (unitBall η hR) 1 from
      ⟨(unitBall η hR).one_mem, one_ne_zero, by rw [inv_one]; exact (unitBall η hR).one_mem⟩))).1
    exact mul_mem (neg_mem hX) ((hasCoeffsIn_iff_mem_seriesSubring _ _).1 hinv)
  · exact neg_mem hX

theorem toFun_coeff_subst_groupInverseSubst_le {η : Desingularization.LogRegularModels.SeminormPoint k K} (hR : η.R = ⊤) {p : LocalPresentation k K} (hT : η.v p.T ≤ 1) {F : MvPowerSeries (Fin p.N) K}
    {t : ℝ} (ht : 0 ≤ t) (hF : ∀ d, η.v (coeff d F) ≤ t) (e : Fin p.N →₀ ℕ) :
    η.v (coeff e (subst (groupInverseSubst p) F)) ≤ t := by
  have hs : HasCoeffsIn (Desingularization.LogRegularModels.spanIn (unitBall η hR) {x | η.v x ≤ t}) (subst (groupInverseSubst p) F) :=
    hasCoeffsIn_span_subst (fun i => ⟨hasCoeffsIn_unitBall_groupInverseSubst hR hT i, constantCoeff_groupInverseSubst p i⟩) (fun d => Submodule.subset_span (hF d))
  have hle : Submodule.span (unitBall η hR) {x | η.v x ≤ t} ≤ ballSubmodule η hR t ht := Submodule.span_le.2 fun _ h => h
  exact hle (hs e)

theorem subst_neg_of_hasSubst {a : Fin p.N → MvPowerSeries (Fin p.N) K} (ha : HasSubst a) (f : MvPowerSeries (Fin p.N) K) :
    subst a (-f) = -subst a f := by
  rw [← coe_substAlgHom ha, map_neg]

theorem subst_one_of_hasSubst {a : Fin p.N → MvPowerSeries (Fin p.N) K} (ha : HasSubst a) :
    subst a (1 : MvPowerSeries (Fin p.N) K) = 1 := by
  rw [← coe_substAlgHom ha, map_one]

theorem subst_groupInverseSubst_self (p : LocalPresentation k K) (i : Fin p.N) : subst (groupInverseSubst p) (groupInverseSubst p i) = X i := by
  have ha := hasSubst_groupInverseSubst p
  by_cases he : p.ε i
  · obtain ⟨u, hud⟩ : ∃ u : MvPowerSeries (Fin p.N) K, u = 1 + C p.T * X i := ⟨_, rfl⟩
    have hu : u * u⁻¹ = 1 := by rw [hud]; exact one_add_C_mul_X_mul_inv p.T i
    have hsbi : groupInverseSubst p i = -X i * u⁻¹ := by simp [groupInverseSubst, he, hud]
    have hsi : subst (groupInverseSubst p) (X i : MvPowerSeries (Fin p.N) K) = -X i * u⁻¹ := by rw [subst_X ha, hsbi]
    have hsu' : subst (groupInverseSubst p) u = u⁻¹ := by
      rw [hud, subst_add ha, subst_mul ha, subst_C, hsi, subst_one_of_hasSubst ha]
      have e2 : u - C p.T * X i - 1 = 0 := by rw [hud]; ring
      have hC : algebraMap K (MvPowerSeries (Fin p.N) K) p.T = C p.T := by
        rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
      rw [← hud]
      try rw [hC]
      linear_combination (-1 : MvPowerSeries (Fin p.N) K) * hu + u⁻¹ * e2
    have hsuinv : subst (groupInverseSubst p) u⁻¹ = u := by
      have h1 : subst (groupInverseSubst p) u * subst (groupInverseSubst p) u⁻¹ = 1 := by
        rw [← subst_mul ha, hu, subst_one_of_hasSubst ha]
      rw [hsu'] at h1
      have h2 : u * (u⁻¹ * subst (groupInverseSubst p) u⁻¹) = u := by rw [h1, mul_one]
      rw [← mul_assoc, hu, one_mul] at h2
      exact h2
    rw [hsbi, subst_mul ha, subst_neg_of_hasSubst ha, hsi, hsuinv]
    have : -(-X i * u⁻¹) * u = X i * (u * u⁻¹) := by ring
    rw [this, hu, mul_one]
  · have hsbi : groupInverseSubst p i = -X i := by simp [groupInverseSubst, he]
    rw [hsbi, subst_neg_of_hasSubst ha, subst_X ha, hsbi, neg_neg]

theorem subst_groupInverseSubst_subst (p : LocalPresentation k K) (F : MvPowerSeries (Fin p.N) K) : subst (groupInverseSubst p) (subst (groupInverseSubst p) F) = F := by
  rw [subst_comp_subst_apply (hasSubst_groupInverseSubst p) (hasSubst_groupInverseSubst p)]
  have : (fun i => subst (groupInverseSubst p) (groupInverseSubst p i)) = X := funext (subst_groupInverseSubst_self p)
  rw [this, subst_self]; rfl

end Desingularization.SemistableReduction.CubeTranslations.Henselization

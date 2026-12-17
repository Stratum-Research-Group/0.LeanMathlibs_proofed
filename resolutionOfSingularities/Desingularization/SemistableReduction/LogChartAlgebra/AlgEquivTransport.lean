import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LogChartAlgebra.LogCharts
import Desingularization.SemistableReduction.LogChartAlgebra.UnitMonomialsAndSaturation
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.GoodLocus
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_image_algEquiv_iff (σ : K ≃ₐ[k] K) (S : Set K) (x : K) : x ∈ (σ : K → K) '' S ↔ σ.symm x ∈ S := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨_, h, by simp⟩

theorem apply_mem_map_iff (σ : K ≃ₐ[k] K) (R : Subalgebra k K) (x : K) :
    σ x ∈ R.map (σ : K →ₐ[k] K) ↔ x ∈ R := by
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, h⟩
    have hyx : y = x := by simpa using h
    subst hyx
    exact hy
  · intro h
    exact ⟨x, h, by simp⟩

theorem isU_map_apply_iff (σ : K ≃ₐ[k] K) (R : Subalgebra k K) (x : K) :
    Desingularization.LogRegularModels.IsUnitIn (R.map (σ : K →ₐ[k] K)) (σ x) ↔ Desingularization.LogRegularModels.IsUnitIn R x := by
  have key : ∀ z : K, z ∈ R.map (σ : K →ₐ[k] K) ↔ σ.symm z ∈ R := fun z => by
    have := apply_mem_map_iff σ R (σ.symm z)
    rwa [AlgEquiv.apply_symm_apply] at this
  first
  | (unfold Desingularization.LogRegularModels.IsUnitIn; simp [key])
  | (unfold _root_.Desingularization.LogRegularModels.IsUnitIn; simp [key, map_inv₀])
  | (simp [_root_.Desingularization.LogRegularModels.IsUnitIn, key])
  | (simp [_root_.Desingularization.LogRegularModels.IsUnitIn, key, map_inv₀])

theorem mem_nonU_map_iff (σ : K ≃ₐ[k] K) (R : Subalgebra k K) (x : K) :
    x ∈ Desingularization.LogRegularModels.nonUnits (R.map (σ : K →ₐ[k] K)) ↔ σ.symm x ∈ Desingularization.LogRegularModels.nonUnits R := by
  have h := isU_map_apply_iff σ R (σ.symm x)
  rw [AlgEquiv.apply_symm_apply] at h
  have hm := apply_mem_map_iff σ R (σ.symm x)
  rw [AlgEquiv.apply_symm_apply] at hm
  simp only [Desingularization.LogRegularModels.nonUnits, Set.mem_ofPred_eq]
  rw [hm, h]

theorem apply_mem_spanIn_map (σ : K ≃ₐ[k] K) (R : Subalgebra k K) (S : Set K) (x : K) (hx : x ∈ Desingularization.LogRegularModels.spanIn R S) :
    σ x ∈ Desingularization.LogRegularModels.spanIn (R.map (σ : K →ₐ[k] K)) ((σ : K → K) '' S) := by
  unfold Desingularization.LogRegularModels.spanIn at *
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  | smul a y _ hy =>
    have h1 : σ (a • y) = (⟨σ a, (apply_mem_map_iff σ R a).2 a.2⟩ : R.map (σ : K →ₐ[k] K)) • σ y := by
      show σ ((a : K) * y) = σ a * σ y
      rw [map_mul]
    rw [h1]
    exact Submodule.smul_mem _ _ hy

theorem mem_spanIn_map_iff (σ : K ≃ₐ[k] K) (R : Subalgebra k K) (S : Set K) (x : K) :
    x ∈ Desingularization.LogRegularModels.spanIn (R.map (σ : K →ₐ[k] K)) ((σ : K → K) '' S) ↔ σ.symm x ∈ Desingularization.LogRegularModels.spanIn R S := by
  have key : ∀ (τ : K ≃ₐ[k] K) (R' : Subalgebra k K) (z : K),
      z ∈ R'.map (τ : K →ₐ[k] K) ↔ τ.symm z ∈ R' := fun τ R' z => by
    have := apply_mem_map_iff τ R' (τ.symm z)
    rwa [AlgEquiv.apply_symm_apply] at this
  constructor
  · intro hx
    have h := apply_mem_spanIn_map σ.symm _ _ x hx
    have e1 : (R.map (σ : K →ₐ[k] K)).map (σ.symm : K →ₐ[k] K) = R := by
      ext z
      rw [key, key]
      simp
    have e2 : (σ.symm : K → K) '' ((σ : K → K) '' S) = S := by
      ext z
      rw [mem_image_algEquiv_iff, mem_image_algEquiv_iff]
      simp
    rwa [e1, e2] at h
  · intro hx
    have h := apply_mem_spanIn_map σ R S _ hx
    simpa using h

theorem mem_rad_map_iff (σ : K ≃ₐ[k] K) (R : Subalgebra k K) (S : Set K) (x : K) :
    x ∈ Desingularization.LogRegularModels.radical (R.map (σ : K →ₐ[k] K)) ((σ : K → K) '' S) ↔ σ.symm x ∈ Desingularization.LogRegularModels.radical R S := by
  have key : ∀ z : K, z ∈ R.map (σ : K →ₐ[k] K) ↔ σ.symm z ∈ R := fun z => by
    have := apply_mem_map_iff σ R (σ.symm z)
    rwa [AlgEquiv.apply_symm_apply] at this
  simp only [Desingularization.LogRegularModels.radical, Set.mem_ofPred_eq, mem_spanIn_map_iff, map_pow]
  rw [key]

theorem aeval_algEquiv_comp (σ : K ≃ₐ[k] K) {ι : Type} (W : ι → K) (p : MvPolynomial ι k) :
    MvPolynomial.aeval (fun i => σ (W i)) p = σ (MvPolynomial.aeval W p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

def mapUnits (σ : K ≃ₐ[k] K) {r : ℕ} (e : Fin r → Kˣ) : Fin r → Kˣ := fun i => Units.map (σ : K →* K) (e i)

theorem prod_zpow_mapUnits (σ : K ≃ₐ[k] K) {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) :
    ((∏ i, mapUnits σ e i ^ a i : Kˣ) : K) = σ ((∏ i, e i ^ a i : Kˣ) : K) := by
  have : (∏ i, mapUnits σ e i ^ a i) = Units.map (σ : K →* K) (∏ i, e i ^ a i) := by
    simp [mapUnits, map_prod, map_zpow]
  rw [this, Units.coe_map]
  rfl

end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.GoodLocus

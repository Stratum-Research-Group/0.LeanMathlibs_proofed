import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ScalingSubgroup
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.UnitScalingRadical
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogSubmersiveTaylorSubstitution
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

theorem exists_ne_zero_mem_polytopeMonoid {r m : ℕ} (t : Fin m → Fin r → kˣ) (a : Fin r → ℤ) : ∃ c : k, c ≠ 0 ∧ (c, a) ∈ polytopeMonoid vk t := by
  classical
  let w : Fin m → kˣ := fun s => ∏ i, t s i ^ a i
  let u : Fin m → kˣ := fun s => if 1 < vk (w s : k) then (w s)⁻¹ else 1
  have hu : ∀ s, vk (u s : k) ≤ 1 ∧ vk ((u s : k) * w s) ≤ 1 := by
    intro s
    by_cases h : 1 < vk (w s : k)
    · simp only [u, h, if_true, Units.val_inv_eq_inv_val, map_inv₀, inv_mul_cancel₀ (w s).ne_zero, map_one, le_refl, and_true]
      exact inv_le_one_of_one_le₀ h.le
    · simp only [u, h, if_false, Units.val_one, map_one, le_refl, one_mul, true_and]
      exact not_lt.mp h
  refine ⟨((∏ s, u s : kˣ) : k), Units.ne_zero _, fun s => ?_⟩
  show vk (((∏ s, u s : kˣ) : k) * (w s : k)) ≤ 1
  rw [← Finset.mul_prod_erase Finset.univ u (Finset.mem_univ s), Units.val_mul, mul_comm (u s : k), mul_assoc, map_mul]
  calc _ ≤ 1 * 1 := mul_le_mul' (by rw [Units.coe_prod, map_prod]; exact Finset.prod_le_one' fun s' _ => (hu s').1) (hu s).2
    _ = 1 := one_mul 1

theorem algebraMap_mem_scalingSubgroup (τ : PowerSeriesHom vk K σ) (R : Subalgebra vk.integer K) (hA : CoeffSpanProperties vk) {c : k} (hc : c ≠ 0) :
    Units.mk0 (algebraMap k K c) ((map_ne_zero _).mpr hc) ∈ scalingSubgroup τ R :=
  mem_scalingSubgroup_of_scalesByUnit hA ⟨1, hasCoeffsIn_one R, map_one _, by
    rw [Units.val_mk0, AlgHom.commutes, MvPowerSeries.algebraMap_apply, mul_one]⟩

theorem monomialBase_mem_scalingSubgroup (hA : CoeffSpanProperties vk) (hK : CoeffPreservationProperties vk) (hTermMemMonomialsAndNonUnitIff : TermMemMonomialsAndNonUnitIff vk) [Finite σ] {π : IdealSheaf vk K} {R : Subalgebra vk.integer K}
    (c : LogCoordinates R (π R)) (τ : PowerSeriesHom vk K σ) (hPt : IsPoint R) (hπR : π R ⊆ R) (hne : ∃ f ∈ π R, f ≠ 0)
    (hm : IsDeformationMap τ) (hlev : MapsFieldOfDefinitionToPowerSeries vk ⇑τ) (hk : MapsCoeffsInto τ R) (hπ : ∀ f ∈ π R, HasCoeffsIn (radical R (π R)) (τ f)) (i : Fin c.r) :
    c.e i ∈ scalingSubgroup τ R := by
  obtain ⟨c₀, hc₀, hq⟩ := exists_ne_zero_mem_polytopeMonoid (vk := vk) c.t (Pi.single i 1)
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := hTermMemMonomialsAndNonUnitIff K π R hPt hπR c (c₀, Pi.single i 1) hq hc₀
  obtain ⟨ϖ, hϖ0, hϖ1, hrad⟩ := c.bdry
  have hϖπ : algebraMap k K ϖ ∈ radical R (π R) := by
    rw [hrad]
    exact ChainLiftsToEquivariant.subset_radical (fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact R.algebraMap_mem (⟨ϖ, hϖ1.le⟩ : vk.integer))
      (Set.mem_singleton _)
  have hx := mem_scalingSubgroup_of_scalesByUnit (x := Units.mk0 (algebraMap k K c₀) ((map_ne_zero _).mpr hc₀) * ∏ j, c.e j ^ (Pi.single i (1 : ℤ) : Fin c.r → ℤ) j)
    hA (ScalesByUnit.scalesByUnit_of_subset_radical hK τ hm hlev hPt hk h1 hϖ0 hϖπ h3)
  have he : (∏ j, c.e j ^ (Pi.single i (1 : ℤ) : Fin c.r → ℤ) j) = c.e i := by
    rw [Fintype.prod_eq_single i fun j hj => by rw [Pi.single_eq_of_ne hj, zpow_zero], Pi.single_eq_same, zpow_one]
  rw [he] at hx
  simpa using (scalingSubgroup τ R).mul_mem ((scalingSubgroup τ R).inv_mem (algebraMap_mem_scalingSubgroup τ R hA hc₀)) hx

theorem mapsCoeffsInto_of_isLogTranslation (hTP : TaylorMapExistsUnique vk) {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} (hPt : IsPoint R) (c : LogCoordinates R (π R))
    (τ₀ : PowerSeriesHom vk K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (hm₀ : IsDeformationMap τ₀) (hT : IsLogTranslation c 1 τ₀) : MapsCoeffsInto τ₀ R := by
  obtain ⟨τ₁, hm₁, hT₁, hk₁⟩ := (hTP K π R hPt c).1 1
  have he : τ₀ = τ₁ := (hTP K π R hPt c).2 τ₀ τ₁ hm₀ hm₁ (fun i => (hT.1 i).trans (hT₁.1 i).symm)
    (fun i => (hT.2.1 i).trans (hT₁.2.1 i).symm) (fun i => (hT.2.2 i).trans (hT₁.2.2 i).symm)
  rw [he]
  exact hk₁ R.one_mem

theorem hasCoeffsIn_radical_of_isLogTranslation (hA : CoeffSpanProperties vk) (hK : CoeffPreservationProperties vk) (hTermMemMonomialsAndNonUnitIff : TermMemMonomialsAndNonUnitIff vk) (hTP : TaylorMapExistsUnique vk) {π : IdealSheaf vk K}
    {R : Subalgebra vk.integer K} (hPt : IsPoint R) (hπR : π R ⊆ R) (c : LogCoordinates R (π R))
    (τ₀ : PowerSeriesHom vk K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (hm₀ : IsDeformationMap τ₀) (hT : IsLogTranslation c 1 τ₀) :
    ∀ f ∈ π R, HasCoeffsIn (radical R (π R)) (τ₀ f) := by
  have hk := mapsCoeffsInto_of_isLogTranslation hTP hPt c τ₀ hm₀ hT
  obtain ⟨ϖ, hϖ0, hϖ1, hrad⟩ := c.bdry
  set x₀ : Kˣ := Units.mk0 (algebraMap k K ϖ) ((map_ne_zero _).mpr hϖ0) with hx₀
  have hm0R : (x₀ : K) ∈ R := R.algebraMap_mem (⟨ϖ, hϖ1.le⟩ : vk.integer)
  obtain ⟨U, ⟨hU1, -, -⟩, hU⟩ := algebraMap_mem_scalingSubgroup τ₀ R hA hϖ0
  have hc : ∀ f ∈ ({(x₀ : K)} : Set K), HasCoeffsIn (radical R {(x₀ : K)}) (τ₀ f) := by
    intro f hf d
    rw [Set.mem_singleton_iff] at hf
    subst hf
    rw [hU, coeff_C_mul]
    refine ⟨R.mul_mem hm0R (hU1 d), 1, ?_⟩
    rw [pow_one]
    show _ ∈ Submodule.span R _
    rw [Submodule.mem_span_singleton]
    exact ⟨⟨_, hU1 d⟩, by rw [Algebra.smul_def, mul_comm]; rfl⟩
  have hkr := hK.krad τ₀ hk (Set.singleton_subset_iff.mpr hm0R) hc
  intro f hf
  have hfr : f ∈ radical R (π R) := ⟨hπR hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  rw [hrad] at hfr ⊢
  exact hkr f hfr

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogSubmersiveTaylorSubstitution

import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TaylorMapDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

namespace RescaledTaylorMaps
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem radical_span (R : Subalgebra vk.integer K) (S : Set K) : radical R (span R S) = radical R S := by
  ext x
  simp only [radical, span, Submodule.span_eq]

theorem hasCoeffsIn_of_mul_eq {σ : Type} (R : Subalgebra vk.integer K) (F G H : MvPowerSeries σ K) (hG : HasCoeffsIn R G)
    (hH : HasCoeffsIn R H) (hu : IsUnitIn R (constantCoeff G)) (hFG : F * G = H) : HasCoeffsIn (R : Set K) F := by
  let G' : MvPowerSeries σ R := fun d => ⟨coeff d G, hG d⟩
  let H' : MvPowerSeries σ R := fun d => ⟨coeff d H, hH d⟩
  have hg0 : constantCoeff G ≠ 0 := hu.2.1
  let u : Rˣ := ⟨⟨constantCoeff G, hu.1⟩, ⟨(constantCoeff G)⁻¹, hu.2.2⟩,
    Subtype.ext (by simp [mul_inv_cancel₀ hg0]), Subtype.ext (by simp [inv_mul_cancel₀ hg0])⟩
  have hGc : constantCoeff G' = u := by
    apply Subtype.ext
    rw [← coeff_zero_eq_constantCoeff_apply]
    show coeff 0 G = constantCoeff G
    rw [coeff_zero_eq_constantCoeff_apply]
  have hmG : map R.val.toRingHom G' = G := by
    ext d; rw [coeff_map]; rfl
  have hmH : map R.val.toRingHom H' = H := by
    ext d; rw [coeff_map]; rfl
  have hF : F = map R.val.toRingHom (H' * invOfUnit G' u) := by
    have h1 : G * map R.val.toRingHom (invOfUnit G' u) = 1 := by
      rw [← hmG, ← map_mul, mul_invOfUnit G' u hGc, map_one]
    rw [map_mul, hmH, ← hFG, mul_assoc, h1, mul_one]
  intro d
  rw [hF, coeff_map]
  exact (coeff d (H' * invOfUnit G' u)).2

noncomputable def rescaleTaylorMap {σ : Type} (T : K) (τ : K →ₐ[k] MvPowerSeries σ K) : K →ₐ[k] MvPowerSeries σ K :=
  ((rescaleAlgHom (fun _ : σ => T)).restrictScalars k).comp τ

theorem rescaleTaylorMap_apply {σ : Type} (T : K) (τ : K →ₐ[k] MvPowerSeries σ K) (f : K) :
    rescaleTaylorMap T τ f = rescale (fun _ : σ => T) (τ f) := by
  simp [rescaleTaylorMap, rescaleAlgHom_apply]

theorem rescale_C {σ : Type} (a : σ → K) (x : K) : rescale a (C x) = C x := by
  classical
  ext n
  rw [coeff_rescale, coeff_C]
  split_ifs with h
  · subst h; simp
  · simp

theorem rescale_X {σ : Type} (a : σ → K) (i : σ) : rescale a (X i) = C (a i) * X i := by
  classical
  ext n
  rw [coeff_rescale, coeff_C_mul, coeff_X]
  split_ifs with h
  · subst h; simp [Finsupp.prod_single_index]
  · simp

theorem constantCoeff_rescale {σ : Type} (a : σ → K) (F : MvPowerSeries σ K) :
    constantCoeff (rescale a F) = constantCoeff F := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, ← coeff_zero_eq_constantCoeff_apply]
  simp

theorem hasCoeffsIn_rescale {σ : Type} (R : Subalgebra vk.integer K) (T : K) (hT : T ∈ R) (F : MvPowerSeries σ K)
    (hF : HasCoeffsIn (R : Set K) F) : HasCoeffsIn (R : Set K) (rescale (fun _ : σ => T) F) := by
  intro d
  rw [coeff_rescale]
  exact R.mul_mem (prod_mem fun s _ => pow_mem hT _) (hF d)

end RescaledTaylorMaps

open Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.RescaledTaylorMaps in
theorem taylorMapExistsUnique_of_logChartTaylorExistsUnique (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hG : LogChartNearGoodPoint vk)
    (hT : LogChartTaylorExistsUnique vk) : TaylorMapExistsUnique vk := by
  intro K _ _ π R hR C
  obtain ⟨A, hA, hRA⟩ := hR
  obtain ⟨a₀, ha₀Q, hord, hrad⟩ := C.bdry
  set m : K := algebraMap k K a₀ with hm
  have hmR : m ∈ R := R.algebraMap_mem (⟨a₀, (Valuation.mem_integer_iff _ _).2 hord.le⟩ : vk.integer)
  obtain ⟨f, hfA, hfU, hsub⟩ := hB.spread hRA (Set.finite_singleton m) (Set.singleton_subset_iff.mpr hmR)
  obtain ⟨hA'c, hA'spec⟩ := hB.away_chart hA hfA hfU.2.1
  have hRA' : R ∈ spec (away A f) := by rw [hA'spec]; exact ⟨hRA, hfU⟩
  let π' : IdealSheaf vk K := fun R' => span R' {m}
  let C' : LogCoordinates R (π' R) := { C with bdry := ⟨a₀, ha₀Q, hord, radical_span R {m}⟩ }
  obtain ⟨s, hsA, hsU, a₀', hLC⟩ :=
    hG K π' (away A f) R hA'c hRA' ⟨{m}, Set.finite_singleton m, hsub, fun _ _ => rfl⟩ C'
  obtain ⟨hBc, hBspec⟩ := hB.away_chart hA'c hsA hsU.2.1
  have hRB : R ∈ spec (away (away A f) s) := by rw [hBspec]; exact ⟨hRA', hsU⟩
  obtain ⟨hex, huniq⟩ := hT K π' (away (away A f) s) _ _ _ C.e C.monoid C.y C.W a₀' hLC
  obtain ⟨τ1, ⟨hτc, hτe, hτy, hτW⟩, hτB⟩ := hex 1
  have hloc := (hB.spec_iff.mp hRB).2
  refine ⟨fun T => ⟨rescaleTaylorMap T τ1, ?_, ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro g; rw [rescaleTaylorMap_apply, constantCoeff_rescale, hτc]
  · intro i; rw [rescaleTaylorMap_apply, hτe]; simp [rescale_C, rescale_X]
  · intro i; rw [rescaleTaylorMap_apply, hτy]; simp [rescale_C, rescale_X]
  · intro i; rw [rescaleTaylorMap_apply, hτW]; simp [rescale_C, rescale_X]
  · intro hTR g hg
    obtain ⟨a, haB, b, hbB, hbU, rfl⟩ := hloc.2 g hg
    have hB1 : (1 : K) ∈ away (away A f) s := Subalgebra.one_mem _
    have ha := hτB hB1 a haB
    have hb := hτB hB1 b hbB
    have hcoef : HasCoeffsIn (R : Set K) (τ1 (a / b)) := by
      refine hasCoeffsIn_of_mul_eq R _ (τ1 b) (τ1 a) (fun d => hloc.1 (hb d)) (fun d => hloc.1 (ha d)) ?_ ?_
      · rw [hτc]; exact hbU
      · rw [← map_mul, div_mul_cancel₀ _ hbU.2.1]
    rw [rescaleTaylorMap_apply]
    exact hasCoeffsIn_rescale R T hTR _ hcoef
  · intro σ _ τ τ' h0 h0' he hy hW
    exact huniq τ τ' h0 h0' he hy hW

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts

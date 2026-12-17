import Desingularization.FunctorialResolution.IntegralClosurePowers.BlowupChartData.BlowupChartData
import Desingularization.FunctorialResolution.IntegralClosurePowers.IntegralityOverChartSubring
import Desingularization.FunctorialResolution.IntegralClosurePowers.NormalSchemesAndIntegralEquations
import Desingularization.FunctorialResolution.IntegralClosurePowers.NonZeroDivisorsOfBirationalMaps
import Desingularization.FunctorialResolution.IntegralClosurePowers.QuasiCompactSections
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace Desingularization.FunctorialResolution.IntegralClosurePowers

theorem isIntegral_subring_of_range_le {B' C : Type u} [CommRing B'] [CommRing C] (f : B' →+* C) (Sub : Subring C)
    (hf : ∀ y, f y ∈ Sub) (z : C) (hz : f.IsIntegralElem z) : IsIntegral Sub z := by
  obtain ⟨p, hpm, hpz⟩ := hz
  refine ⟨p.map (f.codRestrict Sub hf), hpm.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hpz

variable {S W B : Scheme.{u}} {b : B ⟶ S} {ν : W ⟶ B} {K : S.IdealSheafData} {U : S.affineOpens}

theorem preimage_chart_le_preimage (DB : BlowupChartData b K U) (a : Γ(S, U)) :
    ν ⁻¹ᵁ DB.chartOpen a ≤ (ν ≫ b) ⁻¹ᵁ (U : S.Opens) := by
  intro x hx
  exact DB.chartOpen_le a hx

def restrictToNormalizedChart (DB : BlowupChartData b K U) (a : Γ(S, U)) :
    Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)) →+* Γ(W, ν ⁻¹ᵁ DB.chartOpen a) :=
  (W.presheaf.map (homOfLE (preimage_chart_le_preimage DB a)).op).hom

theorem restrictToNormalizedChart_app (DB : BlowupChartData b K U) (a k : Γ(S, U)) :
    restrictToNormalizedChart (ν := ν) DB a ((ν ≫ b).app U k) = ν.app (DB.chartOpen a) (b.appLE U (DB.chartOpen a) (DB.chartOpen_le a) k) := by
  have h1 : restrictToNormalizedChart (ν := ν) DB a ((ν ≫ b).app U k) =
      (ν ≫ b).appLE U (ν ⁻¹ᵁ DB.chartOpen a) (preimage_chart_le_preimage DB a) k := rfl
  rw [h1, ν.app_eq_appLE, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]

theorem normalization_blowupChart_conditions [IsFinite ν] (DB : BlowupChartData b K U) (hWn : Desingularization.FunctorialResolution.Ingredients.IsNormalScheme W) (UB : B.Opens)
    (hiso : IsIso (ν ∣_ UB)) (hdense : Dense ((ν ⁻¹ᵁ UB : W.Opens) : Set W))
    [QuasiCompact (ν ≫ b)] [QuasiSeparated (ν ≫ b)] (a : Γ(S, U)) (ha : a ∈ K.ideal U) :
    letI := ((ν ≫ b).app U).hom.toAlgebra
    (restrictToNormalizedChart DB a (algebraMap Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)) a) ∈ nonZeroDivisors Γ(W, ν ⁻¹ᵁ DB.chartOpen a)) ∧
    (∀ k ∈ K.ideal U, ∃ c, restrictToNormalizedChart DB a (algebraMap Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)) a) * c =
      restrictToNormalizedChart DB a (algebraMap Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)) k)) ∧
    (∀ p : Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)), restrictToNormalizedChart DB a p = 0 →
      ∃ m : ℕ, algebraMap Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)) a ^ m * p = 0) ∧
    ∃ d₀ : ℕ, 0 < d₀ ∧ ∀ d ≥ d₀,
      (∀ j : integralClosure Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)),
        IsIntegralOverIdeal ((K.ideal U).map (algebraMap Γ(S, U) (integralClosure Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens))))
          ^ d) j → ∃ c, restrictToNormalizedChart DB a (algebraMap Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)) a) ^ d * c = restrictToNormalizedChart DB a j.1) ∧
      (∀ c : Γ(W, ν ⁻¹ᵁ DB.chartOpen a), c ∈ Subring.closure
        (Set.range (fun r : integralClosure Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)) ↦ restrictToNormalizedChart DB a r.1) ∪
        {c' | ∃ j : integralClosure Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)),
          IsIntegralOverIdeal ((K.ideal U).map (algebraMap Γ(S, U)
            (integralClosure Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens))))  ^ d) j ∧
          restrictToNormalizedChart DB a (algebraMap Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)) a) ^ d * c' = restrictToNormalizedChart DB a j.1})) := by
  letI := ((ν ≫ b).app U).hom.toAlgebra
  have hV : IsAffineOpen (DB.chartOpen a) := DB.isAffineOpen_chartOpen a ha
  have hVW : IsAffineOpen (ν ⁻¹ᵁ DB.chartOpen a) := hV.preimage ν
  have hred : IsReduced W := isReduced_of_isNormalScheme hWn
  have key : ∀ x : Γ(S, U), restrictToNormalizedChart DB a
      (algebraMap Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)) x) =
        ν.app (DB.chartOpen a) (b.appLE U (DB.chartOpen a) (DB.chartOpen_le a) x) :=
    fun x => restrictToNormalizedChart_app DB a x
  have hα : restrictToNormalizedChart DB a (algebraMap Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)) a) ∈
      nonZeroDivisors Γ(W, ν ⁻¹ᵁ DB.chartOpen a) := by
    rw [key]
    exact app_mem_nonZeroDivisors_of_birational ν UB hiso hdense hV _
      (DB.appLE_mem_nonZeroDivisors a ha)
  have h6 : ∀ k ∈ K.ideal U, ∃ c, restrictToNormalizedChart DB a
      (algebraMap Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)) a) * c =
        restrictToNormalizedChart DB a (algebraMap Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)) k) := by
    intro k hk
    obtain ⟨t, ht⟩ := DB.appLE_dvd a ha k hk
    exact ⟨ν.app (DB.chartOpen a) t, by rw [key, key, ← ht, map_mul]⟩
  have hD : W.basicOpen (algebraMap Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)) a) ≤
      ν ⁻¹ᵁ DB.chartOpen a := by
    change W.basicOpen (ν.app (b ⁻¹ᵁ (U : S.Opens)) (b.app U a)) ≤ _
    rw [← Scheme.preimage_basicOpen]
    intro x hx
    exact DB.basicOpen_le_chartOpen a ha hx
  have hc : IsCompact (((ν ≫ b) ⁻¹ᵁ (U : S.Opens) : W.Opens) : Set W) :=
    (ν ≫ b).isCompact_preimage U.2.isCompact
  have hq : IsQuasiSeparated (((ν ≫ b) ⁻¹ᵁ (U : S.Opens) : W.Opens) : Set W) :=
    (ν ≫ b).isQuasiSeparated_preimage U.2.isQuasiSeparated
  obtain ⟨h3, h4⟩ := qcqs_sections_localization_basicOpen hc hq hVW
    (preimage_chart_le_preimage DB a) (algebraMap Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)) a) hD
  have h5 := pow_dvd_of_integral_equation_of_locally_normal
    (isNormal_localization_maximal_sections hWn hVW) _ hα
  have hsub : ∀ y : Γ(B, DB.chartOpen a), ν.app (DB.chartOpen a) y ∈
      chartSubring ((restrictToNormalizedChart DB a).comp
        (algebraMap Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)))) (K.ideal U)
        (restrictToNormalizedChart DB a (algebraMap Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)) a)) := by
    intro y
    obtain ⟨n, r, hr, hy⟩ := DB.exists_pow_mul_eq a ha y
    refine mem_chartSubring_of _ _ _ n r hr ?_
    rw [RingHom.comp_apply, key, key, ← hy, map_mul, map_pow]
  have hfin := ν.finite_app (DB.chartOpen a) hV
  letI alg2 : Algebra Γ(B, DB.chartOpen a) Γ(W, ν ⁻¹ᵁ DB.chartOpen a) :=
    (ν.app (DB.chartOpen a)).hom.toAlgebra
  haveI : Module.Finite Γ(B, DB.chartOpen a) Γ(W, ν ⁻¹ᵁ DB.chartOpen a) := hfin
  obtain ⟨T, hT⟩ := (Module.Finite.fg_top :
    (⊤ : Submodule Γ(B, DB.chartOpen a) Γ(W, ν ⁻¹ᵁ DB.chartOpen a)).FG)
  have hTint : ∀ z ∈ T, IsIntegral (chartSubring ((restrictToNormalizedChart DB a).comp
        (algebraMap Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)))) (K.ideal U)
        (restrictToNormalizedChart DB a (algebraMap Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)) a))) z :=
    fun z _ => isIntegral_subring_of_range_le (ν.app (DB.chartOpen a)).hom _ hsub z
      (hfin.to_isIntegral z)
  have hgen : ∀ c : Γ(W, ν ⁻¹ᵁ DB.chartOpen a), c ∈ Subring.closure
      ((chartSubring ((restrictToNormalizedChart DB a).comp
        (algebraMap Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)))) (K.ideal U)
        (restrictToNormalizedChart DB a (algebraMap Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)) a)) :
          Set Γ(W, ν ⁻¹ᵁ DB.chartOpen a)) ∪ (T : Set Γ(W, ν ⁻¹ᵁ DB.chartOpen a))) := by
    intro c
    have hcT : c ∈ Submodule.span Γ(B, DB.chartOpen a) (T : Set Γ(W, ν ⁻¹ᵁ DB.chartOpen a)) := by
      rw [hT]; trivial
    induction hcT using Submodule.span_induction with
    | mem x hx => exact Subring.subset_closure (Or.inr hx)
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul r x _ hx =>
      rw [Algebra.smul_def]
      exact mul_mem (Subring.subset_closure (Or.inl (hsub r))) hx
  obtain ⟨d₀, hd₀, hd⟩ := integral_over_chartSubring_of_generators (restrictToNormalizedChart DB a)
    (K.ideal U) a ha hα h6 T hTint hgen h3 h4 h5
  exact ⟨hα, h6, h4, d₀, hd₀, hd⟩

end Desingularization.FunctorialResolution.IntegralClosurePowers

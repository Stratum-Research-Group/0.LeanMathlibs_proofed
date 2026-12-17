import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionByBlowup.BlowupChartData
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionByBlowup.IntegralClosureToChart
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionByBlowup.LocallyNormalIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionByBlowup.NonZeroDivisorSections
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionByBlowup.QuasiSeparatedLocalization
open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.BlowupCharts

theorem isIntegral_subring_of_range_le {B' C : Type u} [CommRing B'] [CommRing C] (f : B' →+* C) (Sub : Subring C)
    (hf : ∀ y, f y ∈ Sub) (z : C) (hz : f.IsIntegralElem z) : IsIntegral Sub z := by
  obtain ⟨p, hmon, hp⟩ := hz
  let f' : B' →+* Sub := f.codRestrict Sub hf
  refine ⟨p.map f', hmon.map f', ?_⟩
  rw [Polynomial.eval₂_map]
  have hcomp : (algebraMap Sub C).comp f' = f := by ext y; rfl
  rw [hcomp]
  exact hp

variable {S W B : Scheme.{u}} {b : B ⟶ S} {ν : W ⟶ B} {K : S.IdealSheafData} {U : S.affineOpens}

theorem preimage_chart_le_preimage (DB : BlowupChartData b K U) (a : Γ(S, U)) :
    ν ⁻¹ᵁ DB.Bc a ≤ (ν ≫ b) ⁻¹ᵁ (U : S.Opens) := by
  rw [Scheme.Hom.comp_preimage]
  exact ν.preimage_mono (DB.le a)

def restrictToChart (DB : BlowupChartData b K U) (a : Γ(S, U)) :
    Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)) →+* Γ(W, ν ⁻¹ᵁ DB.Bc a) :=
  (W.presheaf.map (homOfLE (preimage_chart_le_preimage DB a)).op).hom

theorem restrictToChart_app (DB : BlowupChartData b K U) (a k : Γ(S, U)) :
    restrictToChart (ν := ν) DB a ((ν ≫ b).app U k) = ν.app (DB.Bc a) (b.appLE U (DB.Bc a) (DB.le a) k) := by
  have h : (ν ≫ b).appLE U (ν ⁻¹ᵁ DB.Bc a) (preimage_chart_le_preimage DB a) =
      b.appLE U (DB.Bc a) (DB.le a) ≫ ν.app (DB.Bc a) := by
    rw [← ν.appLE_eq_app, Scheme.Hom.appLE_comp_appLE]
  exact congrArg (fun f => f.hom k) h

theorem isIntegralOverIdeal_of_mem_ideal [IsFinite ν] (DB : BlowupChartData b K U) (hWn : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.IntegralClosurePowerBlowup.IsLocallyNormal W) (UB : B.Opens)
    (hiso : IsIso (ν ∣_ UB)) (hdense : Dense ((ν ⁻¹ᵁ UB : W.Opens) : Set W))
    [QuasiCompact (ν ≫ b)] [QuasiSeparated (ν ≫ b)] (a : Γ(S, U)) (ha : a ∈ K.ideal U) :
    letI := ((ν ≫ b).app U).hom.toAlgebra
    (restrictToChart DB a (algebraMap Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)) a) ∈ nonZeroDivisors Γ(W, ν ⁻¹ᵁ DB.Bc a)) ∧
    (∀ k ∈ K.ideal U, ∃ c, restrictToChart DB a (algebraMap Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)) a) * c =
      restrictToChart DB a (algebraMap Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)) k)) ∧
    (∀ p : Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)), restrictToChart DB a p = 0 →
      ∃ m : ℕ, algebraMap Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)) a ^ m * p = 0) ∧
    ∃ d₀ : ℕ, 0 < d₀ ∧ ∀ d ≥ d₀,
      (∀ j : integralClosure Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)),
        IsIntegralOverIdeal ((K.ideal U).map (algebraMap Γ(S, U) (integralClosure Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens))))
          ^ d) j → ∃ c, restrictToChart DB a (algebraMap Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)) a) ^ d * c = restrictToChart DB a j.1) ∧
      (∀ c : Γ(W, ν ⁻¹ᵁ DB.Bc a), c ∈ Subring.closure
        (Set.range (fun r : integralClosure Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)) ↦ restrictToChart DB a r.1) ∪
        {c' | ∃ j : integralClosure Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)),
          IsIntegralOverIdeal ((K.ideal U).map (algebraMap Γ(S, U)
            (integralClosure Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens))))  ^ d) j ∧
          restrictToChart DB a (algebraMap Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)) a) ^ d * c' = restrictToChart DB a j.1})) := by
  letI := ((ν ≫ b).app U).hom.toAlgebra
  have : IsReduced W := isReduced_of_isLocallyNormal hWn
  have hOa : IsAffineOpen (ν ⁻¹ᵁ DB.Bc a) := (DB.aff a ha).preimage ν
  have halg : ∀ k, algebraMap Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)) k = (ν ≫ b).app U k :=
    fun k => rfl
  have hα : restrictToChart DB a (algebraMap Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)) a) ∈
      nonZeroDivisors Γ(W, ν ⁻¹ᵁ DB.Bc a) := by
    rw [halg, restrictToChart_app]
    exact app_mem_nonZeroDivisors ν UB hiso hdense (DB.aff a ha) _ (DB.nzd a ha)
  have h6 : ∀ k ∈ K.ideal U, ∃ c, restrictToChart DB a (algebraMap Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)) a) * c =
      restrictToChart DB a (algebraMap Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)) k) := by
    intro k hk
    obtain ⟨t, ht⟩ := DB.dvd a ha k hk
    refine ⟨ν.app (DB.Bc a) t, ?_⟩
    rw [halg, halg, restrictToChart_app, restrictToChart_app, ← map_mul, ht]
  obtain ⟨h3, h4⟩ := isLocalization_basicOpen_of_isCompact_of_isQuasiSeparated ((ν ≫ b).isCompact_preimage U.2.isCompact)
    ((ν ≫ b).isQuasiSeparated_preimage U.2.isQuasiSeparated) hOa (preimage_chart_le_preimage DB a) ((ν ≫ b).app U a) (by
      show W.basicOpen (ν.app (b ⁻¹ᵁ (U : S.Opens)) (b.app U a)) ≤ _
      rw [← Scheme.preimage_basicOpen]
      exact ν.preimage_mono (DB.bo a ha))
  refine ⟨hα, h6, h4, ?_⟩
  have hfin := IsFinite.finite_app ν (DB.Bc a) (DB.aff a ha)
  letI := (ν.app (DB.Bc a)).hom.toAlgebra
  have : Module.Finite Γ(B, DB.Bc a) Γ(W, ν ⁻¹ᵁ DB.Bc a) := hfin
  obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := Γ(B, DB.Bc a)) (M := Γ(W, ν ⁻¹ᵁ DB.Bc a))
  have hsub : ∀ y : Γ(B, DB.Bc a), ν.app (DB.Bc a) y ∈ chartSubring ((restrictToChart DB a).comp
      (algebraMap Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)))) (K.ideal U)
      (restrictToChart DB a (algebraMap Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)) a)) := by
    intro y
    obtain ⟨n, r, hr, hy⟩ := DB.sub a ha y
    refine mem_chartSubring_of_pow_mul_eq _ _ _ n r hr ?_
    rw [RingHom.comp_apply, halg, halg, restrictToChart_app, restrictToChart_app, ← map_pow, ← map_mul, hy]
  have hT' : ∀ z ∈ T, IsIntegral (chartSubring ((restrictToChart DB a).comp
      (algebraMap Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)))) (K.ideal U)
      (restrictToChart DB a (algebraMap Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)) a))) z := by
    intro z _
    exact isIntegral_subring_of_range_le (ν.app (DB.Bc a)).hom _ hsub z
      (Algebra.IsIntegral.isIntegral (R := Γ(B, DB.Bc a)) z)
  have hgen : ∀ c : Γ(W, ν ⁻¹ᵁ DB.Bc a), c ∈ Subring.closure ((chartSubring ((restrictToChart DB a).comp
      (algebraMap Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)))) (K.ideal U)
      (restrictToChart DB a (algebraMap Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)) a)) : Set _) ∪ T) := by
    intro c
    have hc : c ∈ Submodule.span Γ(B, DB.Bc a) (T : Set Γ(W, ν ⁻¹ᵁ DB.Bc a)) := by
      rw [hT]; trivial
    induction hc using Submodule.span_induction with
    | mem z hz => exact Subring.subset_closure (Or.inr hz)
    | zero => exact Subring.zero_mem _
    | add x y _ _ hx hy => exact Subring.add_mem _ hx hy
    | smul y x _ hx =>
      rw [Algebra.smul_def]
      exact Subring.mul_mem _ (Subring.subset_closure (Or.inl (hsub y))) hx
  exact exists_forall_ge_pow_dvd_and_mem_closure (restrictToChart DB a) (K.ideal U) a ha hα h6 T hT' hgen h3 h4
    (fun c n m bb h => pow_dvd_of_isIntegrallyClosed_localization (isIntegrallyClosed_localization_of_isLocallyNormal hWn hOa) _ hα c n m bb h)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.BlowupCharts

import Desingularization.FunctorialResolution.JetTubes.SmoothRestriction.PolynomialLocalizations
import Desingularization.FunctorialResolution.JetTubes.ChartSubalgebras.NormalLocalizations
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegral
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.JetTubes.SmoothRestriction

open Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallPresentations

noncomputable section

section

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

private theorem le_normalization (C : Subalgebra k L) : C ≤ Desingularization.LogRegularModels.normalization C :=
  fun x hx => Algebra.subset_adjoin (show IsIntegral C x from isIntegral_algebraMap (x := (⟨x, hx⟩ : C)))

private theorem le_normalizedBlowupChart (A : Subalgebra k L) (S : Set L) (s : L) :
    A ≤ Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s :=
  fun _ hx => le_normalization _ (Algebra.subset_adjoin (Or.inl hx))

theorem normalize_le_of_le_normal {C R : Subalgebra k L} (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal R) (h : C ≤ R) : Desingularization.LogRegularModels.normalization C ≤ R := by
  refine Algebra.adjoin_le fun x hx => ?_
  obtain ⟨p, hp, hpx⟩ := (hx : IsIntegral C x)
  exact hR x ⟨p.map (Subalgebra.inclusion h).toRingHom, hp.map _, by rw [Polynomial.eval₂_map]; exact hpx⟩

theorem normalizedBlowupChart_le_of {A R : Subalgebra k L} (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal R) (hA : A ≤ R) {S : Set L} {s : L}
    (hS : ∀ x ∈ S, x / s ∈ R) : Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s ≤ R := by
  refine normalize_le_of_le_normal hR (Algebra.adjoin_le (Set.union_subset hA ?_))
  rintro _ ⟨x, hx, rfl⟩
  exact hS x hx

theorem away_le_of_inv_mem {A R : Subalgebra k L} (hA : A ≤ R) {f : L} (hf : f⁻¹ ∈ R) : Desingularization.SemistableReduction.BirationalAlgebra.away A f ≤ R := by
  exact Algebra.adjoin_le (Set.union_subset hA (Set.singleton_subset_iff.2 hf))

theorem away_eq_away {R P : Subalgebra k L} {σ t : L} (hPR : P ≤ Desingularization.SemistableReduction.BirationalAlgebra.away R σ) (htR : t⁻¹ ∈ Desingularization.SemistableReduction.BirationalAlgebra.away R σ)
    (hRP : R ≤ Desingularization.SemistableReduction.BirationalAlgebra.away P t) (hσ : σ⁻¹ ∈ Desingularization.SemistableReduction.BirationalAlgebra.away P t) : Desingularization.SemistableReduction.BirationalAlgebra.away R σ = Desingularization.SemistableReduction.BirationalAlgebra.away P t := by
  exact le_antisymm (away_le_of_inv_mem hRP hσ) (away_le_of_inv_mem hPR htR)

end

namespace ChartFamilies

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {q m : ℕ} [IsDomain (Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)] {S : Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m}
  {L : Type u} [Field L] [Algebra k L]

theorem base_le_chart (D : S.PatchAtlas) (i : D.ChartIndex) : D.blowupChart i.1 ≤ D.affineChart i := by
  exact (le_normalizedBlowupChart _ _ _).trans (le_away _ _)

theorem blowup_le_chart (D : S.PatchAtlas) (i : D.ChartIndex) : D.secondBlowupChart i ≤ D.affineChart i := by
  exact le_away _ _

theorem chartSubalgebra_le (D : S.PatchAtlas) (Ψ : S.AmbientFunctionField →ₐ[k] L) (X' : Subalgebra k L) (i : D.ChartIndex) {R' : Subalgebra k L}
    (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal R') (hX : X' ≤ R') (hY : ∀ x ∈ D.affineChart i, Ψ x ∈ R') : chartSubalgebra D Ψ X' i ≤ R' := by
  have hB : ∀ {A : Subalgebra k S.AmbientFunctionField} {T : Set S.AmbientFunctionField} {s x : S.AmbientFunctionField},
      x ∈ T → x / s ∈ Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A T s := fun {A T s x} hx =>
    le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩))
  have h2 : D.secondBlowupChart i ≤ D.affineChart i := blowup_le_chart D i
  have h1 : D.blowupChart i.1 ≤ D.affineChart i := base_le_chart D i
  refine away_le_of_inv_mem (normalizedBlowupChart_le_of hR (normalizedBlowupChart_le_of hR hX ?_) ?_) ?_
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [← map_div₀]
    exact hY _ (h1 (hB hx))
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [← map_div₀]
    exact hY _ (h2 (hB hx))
  · rw [← map_inv₀]
    exact hY _ (inv_mem_away _ _)

variable [Desingularization.PerfectBaseField k]

theorem chartSubalgebra_away_smooth {D : S.PatchAtlas} (hG : D.IsAdmissible) (i : D.ChartIndex) (Ψ : S.AmbientFunctionField →ₐ[k] L) {X' : Subalgebra k L}
    (hX' : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField X') (hXX : ∀ x ∈ D.patchRing i.1, Ψ x ∈ X') (hsm : (restrictMap Ψ _ X' hXX).Smooth) {t : L}
    (ht : t ∈ chartSubalgebra D Ψ X' i) (ht0 : t ≠ 0) {B : Type u} [CommRing B] [Algebra k B] (ℓ : B →ₐ[k] L)
    (hℓ : Function.Injective ℓ) (hR : ℓ.range = Desingularization.SemistableReduction.BirationalAlgebra.away (chartSubalgebra D Ψ X' i) t)
    (φ : D.affineChart i →ₐ[k] B) (hφ : ∀ x : D.affineChart i, ℓ (φ x) = Ψ x) :
    letI := φ.toRingHom.toAlgebra; Algebra.Smooth (D.affineChart i) B := by
  obtain ⟨h1, hsm1⟩ := chartSubalgebra_restrict_smooth hG i Ψ hX' hXX hsm
  have hle : chartSubalgebra D Ψ X' i ≤ Desingularization.SemistableReduction.BirationalAlgebra.away (chartSubalgebra D Ψ X' i) t := le_away _ _
  have h2 : ∀ x ∈ D.affineChart i, Ψ x ∈ Desingularization.SemistableReduction.BirationalAlgebra.away (chartSubalgebra D Ψ X' i) t :=
    fun x hx => hle (h1 x hx)
  have hloc := isLocalization_away (chartSubalgebra D Ψ X' i) t ht ht0
  have hinc : (Subalgebra.inclusion hle).toRingHom.Smooth := by
    let _ : Algebra (chartSubalgebra D Ψ X' i) (Desingularization.SemistableReduction.BirationalAlgebra.away (chartSubalgebra D Ψ X' i) t) :=
      (Subalgebra.inclusion hle).toRingHom.toAlgebra
    exact @Algebra.Smooth.of_isLocalization_Away _ _ _ _ _ _ hloc
  have hcomp : (restrictMap Ψ (D.affineChart i) _ h2).Smooth := by
    have heq : restrictMap Ψ (D.affineChart i) _ h2 =
        (Subalgebra.inclusion hle).toRingHom.comp (restrictMap Ψ (D.affineChart i) _ h1) := by
      ext x
      simp [restrictMap_apply]
    rw [heq]
    exact hsm1.comp hinc
  exact smooth_of_restrict_smooth Ψ h2 hcomp ℓ hℓ hR φ.toRingHom hφ

end ChartFamilies

end

end Desingularization.FunctorialResolution.JetTubes.SmoothRestriction

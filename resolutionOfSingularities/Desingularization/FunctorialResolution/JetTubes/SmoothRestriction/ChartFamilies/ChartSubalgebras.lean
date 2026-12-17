import Desingularization.FunctorialResolution.JetTubes.SmoothRestriction.Localizations
import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.IsAdmissible.AdmissibleAtlases
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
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

variable {k K L : Type u} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]

theorem isFrac_mono {A B : Subalgebra k L} (hA : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField A) (h : A ≤ B) : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField B := by
  intro x
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA x
  exact ⟨a, h ha, b, h hb, hb0, rfl⟩

theorem smooth_of_restrict_smooth (Ψ : K →ₐ[k] L) {R : Subalgebra k K} {R' : Subalgebra k L} (h : ∀ x ∈ R, Ψ x ∈ R')
    (hsm : (restrictMap Ψ R R' h).Smooth) {B : Type u} [CommRing B] [Algebra k B] (ℓ : B →ₐ[k] L)
    (hℓ : Function.Injective ℓ) (hR : ℓ.range = R') (φ : R →+* B) (hφ : ∀ x : R, ℓ (φ x) = Ψ x) : φ.Smooth := by
  let g : B ≃ₐ[k] R' := (AlgEquiv.ofInjective ℓ hℓ).trans (Subalgebra.equivOfEq _ _ hR)
  have hg : ∀ b, ((g b : R') : L) = ℓ b := fun b => rfl
  have hcomp : φ = (g.symm : R' ≃+* B).toRingHom.comp (restrictMap Ψ R R' h) := by
    ext x
    apply g.injective
    show g (φ x) = g (g.symm (restrictMap Ψ R R' h x))
    rw [AlgEquiv.apply_symm_apply]
    apply Subtype.ext
    rw [hg, hφ]
    rfl
  rw [hcomp]
  exact RingHom.Smooth.comp hsm (RingHom.Smooth.of_bijective g.symm.bijective)

end

namespace ChartFamilies

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {q m : ℕ} [IsDomain (Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)] {S : Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m}
  {L : Type u} [Field L] [Algebra k L]

def chartSubalgebra (D : S.PatchAtlas) (Ψ : S.AmbientFunctionField →ₐ[k] L) (X' : Subalgebra k L) (i : D.ChartIndex) : Subalgebra k L :=
  Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart X' (Ψ '' D.centerSet i.1) (Ψ (S.tCoordinate ^ S.innerBound))) (Ψ '' D.productSet i.1) (Ψ (D.fittingGenerator i.1 i.2.1 * D.mixedGenerator i.1 i.2.2)))
    (Ψ (D.chartRatio i))

private theorem le_normalizedBlowupChart_self (A : Subalgebra k L) (T : Set L) (s : L) :
    A ≤ Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A T s := by
  intro x hx
  have hx' : x ∈ Algebra.adjoin k ((A : Set L) ∪ (fun f => f / s) '' T) := Algebra.subset_adjoin (Or.inl hx)
  apply Algebra.subset_adjoin
  exact (isIntegral_algebraMap : IsIntegral (Algebra.adjoin k ((A : Set L) ∪ (fun f => f / s) '' T)) (algebraMap _ L ⟨x, hx'⟩))

theorem le_chartSubalgebra (D : S.PatchAtlas) (Ψ : S.AmbientFunctionField →ₐ[k] L) (X' : Subalgebra k L) (i : D.ChartIndex) : X' ≤ chartSubalgebra D Ψ X' i := by
  intro x hx
  exact le_away _ _ (le_normalizedBlowupChart_self _ _ _ (le_normalizedBlowupChart_self _ _ _ hx))

variable [Desingularization.PerfectBaseField k]

theorem chartSubalgebra_restrict_smooth {D : S.PatchAtlas} (hG : D.IsAdmissible) (i : D.ChartIndex) (Ψ : S.AmbientFunctionField →ₐ[k] L) {X' : Subalgebra k L}
    (hX' : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField X') (hXX : ∀ x ∈ D.patchRing i.1, Ψ x ∈ X') (hsm : (restrictMap Ψ _ X' hXX).Smooth) :
    ∃ h : ∀ x ∈ D.affineChart i, Ψ x ∈ chartSubalgebra D Ψ X' i, (restrictMap Ψ _ _ h).Smooth := by
  have hb := hG.isChart_baseChart i.1
  obtain ⟨h1, hs1⟩ := normalizedBlowupChart_restrict_smooth Ψ hb.1.1 hb.1.2.1 hX' hXX hsm
    (hG.center_subset_baseChart i.1) (pow_mem (hG.parameter_mem_baseChart i.1) _) (pow_ne_zero _ S.parameter_ne_zero)
  have hc := hG.isChart_blowupChart i.1
  obtain ⟨h2, hs2⟩ := normalizedBlowupChart_restrict_smooth Ψ (A := D.blowupChart i.1) hc.1 hc.2.1
    (isFrac_mono hX' (le_normalizedBlowupChart_self _ _ _)) h1 hs1
    (hG.product_center_subset_blowupChart i.1) (hG.product_center_subset_blowupChart i.1 (hG.generator_product_mem_product_center i))
    (hG.generator_product_ne_zero i)
  exact ⟨_, away_restrict_smooth Ψ h2 hs2 (hG.unit_mem_chartRing i) (hG.unit_ne_zero i)⟩

end ChartFamilies

end

end Desingularization.FunctorialResolution.JetTubes.SmoothRestriction

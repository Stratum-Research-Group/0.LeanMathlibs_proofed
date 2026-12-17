import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.IsAdmissible.AdmissibleAtlases
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

noncomputable section

namespace NormalTargetMaps

variable {k K L : Type u} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]

theorem map_mem_of_mem_adjoin (Ψ : K →ₐ[k] L) {R : Subalgebra k L} {s : Set K} (h : ∀ x ∈ s, Ψ x ∈ R) :
    ∀ x ∈ Algebra.adjoin k s, Ψ x ∈ R := by
  intro x hx
  have hle : Algebra.adjoin k s ≤ R.comap Ψ := Algebra.adjoin_le (fun y hy => h y hy)
  exact hle hx

theorem map_mem_of_isIntegral (Ψ : K →ₐ[k] L) {A : Subalgebra k K} {R : Subalgebra k L} (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal R)
    (hA : ∀ x ∈ A, Ψ x ∈ R) {x : K} (hx : IsIntegral A x) : Ψ x ∈ R := by
  apply hR
  exact IsIntegral.map_of_comp_eq
    ((Ψ.toRingHom.comp (algebraMap A K)).codRestrict R (fun a => hA a a.2)) Ψ.toRingHom
    (by ext a; rfl) hx

theorem map_mem_of_mem_normalize (Ψ : K →ₐ[k] L) {A : Subalgebra k K} {R : Subalgebra k L} (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal R)
    (hA : ∀ x ∈ A, Ψ x ∈ R) : ∀ x ∈ _root_.Desingularization.LogRegularModels.normalization A, Ψ x ∈ R := by
  intro x hx
  exact map_mem_of_mem_adjoin Ψ (s := {y | IsIntegral A y})
    (fun y hy => map_mem_of_isIntegral Ψ hR hA hy) x hx

theorem map_mem_of_mem_away (Ψ : K →ₐ[k] L) {A : Subalgebra k K} {R : Subalgebra k L} {f : K}
    (hA : ∀ x ∈ A, Ψ x ∈ R) (hf : (Ψ f)⁻¹ ∈ R) : ∀ x ∈ Desingularization.SemistableReduction.BirationalAlgebra.away A f, Ψ x ∈ R := by
  refine map_mem_of_mem_adjoin Ψ ?_
  intro y hy
  rcases hy with hy | hy
  · exact hA y hy
  · rw [Set.mem_singleton_iff.mp hy, map_inv₀]
    exact hf

theorem map_mem_of_mem_normalizedBlowupChart (Ψ : K →ₐ[k] L) {A : Subalgebra k K} {R : Subalgebra k L} (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal R)
    {S : Set K} {s : K}
    (hA : ∀ x ∈ A, Ψ x ∈ R) (hS : ∀ g ∈ S, Ψ g / Ψ s ∈ R) : ∀ x ∈ Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s, Ψ x ∈ R := by
  refine map_mem_of_mem_normalize Ψ hR ?_
  refine map_mem_of_mem_adjoin Ψ ?_
  intro y hy
  rcases hy with hy | ⟨g, hg, rfl⟩
  · exact hA y hy
  · rw [map_div₀]
    exact hS g hg

end NormalTargetMaps

end

end Desingularization.FunctorialResolution.JetTubes

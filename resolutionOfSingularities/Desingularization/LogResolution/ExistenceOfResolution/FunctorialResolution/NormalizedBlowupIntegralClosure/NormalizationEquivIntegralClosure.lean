import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.NormalSchemeSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureUnderRingMaps.IntegralClosureUnderRingMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.DenseOpenIsomorphism
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.InjectiveSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.IntegralEquationSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.NonZeroDivisorIdeal
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.NormalizationSectionsComparison
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupBaseChangeSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationEquivIntegralClosure
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.normalizationEquivIntegralClosure : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.NormalizationEquivIntegralClosure.{u} := by
  intro S X _ _ π _ _ K hK hN U
  obtain ⟨S', hS'd, hXd, happ, hst⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.exists_dense_open_isIso_of_isNormalizedBlowup π K hK hN
  have hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme X := by
    obtain ⟨B, b, ν, -, -, -, hX, -⟩ := hN
    exact hX
  haveI : IsReduced X := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.isReduced_of_isNormalScheme hX
  obtain ⟨a, ha, haS⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.exists_nonZeroDivisor_basicOpen_le U S' hS'd
  letI := (π.app U.1).hom.toAlgebra
  have hnzd : ∀ x ∈ nonZeroDivisors Γ(S, U.1),
      algebraMap Γ(S, U.1) Γ(X, π ⁻¹ᵁ U.1) x ∈ nonZeroDivisors Γ(X, π ⁻¹ᵁ U.1) := by
    intro x hx
    have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.appLE_mem_nonZeroDivisors π S' hXd hst U (π ⁻¹ᵁ U.1) le_rfl x hx
    rw [Scheme.Hom.appLE_eq_app] at h
    exact h
  obtain ⟨e⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.integralClosureEquiv_of_birational (A := Γ(S, U.1)) (B := Γ(X, π ⁻¹ᵁ U.1))
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.app_injective π S' happ U a ha haS) hnzd
    (fun b => by
      obtain ⟨n, c, hc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.exists_mul_eq_app π S' happ U a (hnzd a ha) haS b
      exact ⟨a ^ n, pow_mem ha n, c, hc⟩)
    (fun x hx c m r h => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.exists_eq_app_of_integral_equation π hX S' hXd hst U x hx c m r h)
  refine ⟨(π.normalizationObjIso U.2).commRingCatIsoToRingEquiv.trans e.toRingEquiv, fun x => ?_⟩
  have h2 : (π.fromNormalization.app U.1).hom x = (π.normalizationObjIso U.2).inv.hom
      (algebraMap Γ(S, U.1) (integralClosure Γ(S, U.1) Γ(X, π ⁻¹ᵁ U.1)) x) := by
    rw [Scheme.Hom.fromNormalization_app π U.2]
    rfl
  rw [RingEquiv.trans_apply, h2]
  change e ((π.normalizationObjIso U.2).hom.hom ((π.normalizationObjIso U.2).inv.hom _)) = _
  rw [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply]
  exact e.commutes x

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationEquivIntegralClosure

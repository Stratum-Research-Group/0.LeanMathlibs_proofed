import Desingularization.FunctorialResolution.Ingredients.NormalizationSections
import Desingularization.FunctorialResolution.CanonicalNormalization.IntegralClosureEquivalence
import Desingularization.FunctorialResolution.CanonicalNormalization.IsomorphismOnDenseOpens
import Desingularization.FunctorialResolution.CanonicalNormalization.InjectivityOfSections
import Desingularization.FunctorialResolution.CanonicalNormalization.IntegralEquations
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.FunctorialResolution

theorem normalization_canonical : Desingularization.FunctorialResolution.Ingredients.NormalizationSectionsEqIntegralClosure.{u} := by
  intro S X _ _ π _ _ K hK hπ U
  have hXn : Ingredients.IsNormalScheme X := by
    obtain ⟨_, _, _, _, _, _, h, _⟩ := hπ
    exact h
  haveI : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := fun x => by
    haveI := (hXn x).1
    infer_instance
  haveI : IsReduced X := isReduced_of_isReduced_stalk X
  obtain ⟨S', hS'd, hXd, happ, hst⟩ :=
    CanonicalNormalization.exists_dense_open_isIso_app π K hK hπ
  obtain ⟨a₀, ha₀, ha₀S⟩ := CanonicalNormalization.exists_nonZeroDivisor_basicOpen_le U S' hS'd
  letI : Algebra Γ(S, U.1) Γ(X, π ⁻¹ᵁ U.1) := (π.app U.1).hom.toAlgebra
  have hnzd : ∀ a ∈ nonZeroDivisors Γ(S, U.1),
      algebraMap Γ(S, U.1) Γ(X, π ⁻¹ᵁ U.1) a ∈ nonZeroDivisors Γ(X, π ⁻¹ᵁ U.1) := by
    intro a ha
    have h := CanonicalNormalization.appLE_mem_nonZeroDivisors π S' hXd hst U (π ⁻¹ᵁ U.1) le_rfl a ha
    rwa [← Scheme.Hom.app_eq_appLE] at h
  have hinj : Function.Injective (algebraMap Γ(S, U.1) Γ(X, π ⁻¹ᵁ U.1)) :=
    CanonicalNormalization.app_injective_of_nonZeroDivisor π S' happ U a₀ ha₀ ha₀S
  have hbir : ∀ b : Γ(X, π ⁻¹ᵁ U.1), ∃ a ∈ nonZeroDivisors Γ(S, U.1), ∃ c : Γ(S, U.1),
      algebraMap Γ(S, U.1) Γ(X, π ⁻¹ᵁ U.1) a * b = algebraMap Γ(S, U.1) Γ(X, π ⁻¹ᵁ U.1) c := by
    intro b
    obtain ⟨n, c, hc⟩ := CanonicalNormalization.exists_pow_mul_eq_app π S' happ U a₀ (hnzd a₀ ha₀) ha₀S b
    exact ⟨a₀ ^ n, pow_mem ha₀ n, c, hc⟩
  have hnorm : ∀ a ∈ nonZeroDivisors Γ(S, U.1), ∀ (c : Γ(S, U.1)) (m : ℕ) (r : ℕ → Γ(S, U.1)),
      c ^ m + ∑ i ∈ Finset.range m, r (m - i) * a ^ (m - i) * c ^ i = 0 →
      ∃ b : Γ(X, π ⁻¹ᵁ U.1), algebraMap Γ(S, U.1) Γ(X, π ⁻¹ᵁ U.1) a * b =
        algebraMap Γ(S, U.1) Γ(X, π ⁻¹ᵁ U.1) c :=
    fun a ha c m r h => CanonicalNormalization.exists_of_integral_equation π hXn S' hXd hst U a ha c m r h
  obtain ⟨e⟩ := CanonicalNormalization.exists_integralClosure_equiv hinj hnzd hbir hnorm
  refine ⟨(π.normalizationObjIso U.2).commRingCatIsoToRingEquiv.trans e.toRingEquiv, fun x => ?_⟩
  have h1 : (π.fromNormalization.app U.1).hom x =
      (π.normalizationObjIso U.2).inv.hom (algebraMap Γ(S, U.1) _ x) := by
    rw [Scheme.Hom.fromNormalization_app π U.2]
    rfl
  rw [h1, RingEquiv.trans_apply]
  change e.toRingEquiv ((π.normalizationObjIso U.2).hom.hom
    ((π.normalizationObjIso U.2).inv.hom (algebraMap Γ(S, U.1) _ x))) = _
  rw [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply]
  exact e.commutes x

end Desingularization.FunctorialResolution

import Desingularization.FunctorialResolution.CanonicalNormalization.NonZeroDivisorsOnBasicOpens
import Desingularization.FunctorialResolution.IntegralClosurePowers.QuasiCompactSections
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace Desingularization.FunctorialResolution.CanonicalNormalization

theorem app_map_homOfLE {S X : Scheme.{u}} (π : X ⟶ S) {U V : S.Opens} (h : V ≤ U) (y : Γ(S, U)) :
    π.app V (S.presheaf.map (homOfLE h).op y) =
      X.presheaf.map (homOfLE (π.preimage_mono h)).op (π.app U y) := by
  change (S.presheaf.map (homOfLE h).op ≫ π.app V) y = (π.app U ≫ X.presheaf.map _) y
  rw [π.naturality]
  rfl

theorem app_injective_of_nonZeroDivisor {S X : Scheme.{u}} [IsReduced S] (π : X ⟶ S) (S' : S.Opens)
    (happ : ∀ V : S.Opens, V ≤ S' → IsIso (π.app V)) (U : S.affineOpens) (a : Γ(S, U.1))
    (ha : a ∈ nonZeroDivisors Γ(S, U.1)) (haS : S.basicOpen a ≤ S') :
    Function.Injective (π.app U.1) := by
  have hle : S.basicOpen a ≤ U.1 := S.basicOpen_le a
  have hinj : Function.Injective (π.app (S.basicOpen a)) := by
    have := happ _ haS
    exact (ConcreteCategory.bijective_of_isIso (π.app (S.basicOpen a))).1
  letI := U.2.isLocalization_basicOpen a
  have hloc : Function.Injective (algebraMap Γ(S, U.1) Γ(S, S.basicOpen a)) :=
    IsLocalization.injective (M := Submonoid.powers a) Γ(S, S.basicOpen a)
      (Submonoid.powers_le.mpr ha)
  intro x y hxy
  apply hloc
  apply hinj
  change π.app _ (S.presheaf.map (homOfLE hle).op x) = π.app _ (S.presheaf.map (homOfLE hle).op y)
  rw [app_map_homOfLE, app_map_homOfLE, hxy]

theorem exists_pow_mul_eq_app {S X : Scheme.{u}} (π : X ⟶ S) [QuasiCompact π] [QuasiSeparated π] (S' : S.Opens)
    (happ : ∀ V : S.Opens, V ≤ S' → IsIso (π.app V)) (U : S.affineOpens) (a : Γ(S, U.1))
    (ha' : π.app U.1 a ∈ nonZeroDivisors Γ(X, π ⁻¹ᵁ U.1)) (haS : S.basicOpen a ≤ S')
    (b : Γ(X, π ⁻¹ᵁ U.1)) : ∃ (n : ℕ) (c : Γ(S, U.1)), π.app U.1 (a ^ n) * b = π.app U.1 c := by
  have hiso := happ _ haS
  have hle : S.basicOpen a ≤ U.1 := S.basicOpen_le a
  have hXle : π ⁻¹ᵁ S.basicOpen a ≤ π ⁻¹ᵁ U.1 := π.preimage_mono hle
  obtain ⟨d, hd⟩ : ∃ d, π.app (S.basicOpen a) d = X.presheaf.map (homOfLE hXle).op b :=
    (ConcreteCategory.bijective_of_isIso (π.app (S.basicOpen a))).2 _
  letI := U.2.isLocalization_basicOpen a
  obtain ⟨⟨c, ⟨_, m, rfl⟩⟩, hc⟩ := IsLocalization.surj (Submonoid.powers a) d
  have hc' : d * S.presheaf.map (homOfLE hle).op (a ^ m) = S.presheaf.map (homOfLE hle).op c := hc
  have key : X.presheaf.map (homOfLE hXle).op (π.app U.1 (a ^ m) * b) =
      X.presheaf.map (homOfLE hXle).op (π.app U.1 c) := by
    rw [map_mul, ← app_map_homOfLE π hle, ← app_map_homOfLE π hle, ← hd, ← map_mul, mul_comm, hc']
  have hW : π ⁻¹ᵁ S.basicOpen a = X.basicOpen (π.app U.1 a) := π.preimage_basicOpen a
  have key' : ∀ (W : X.Opens) (hWe : W = X.basicOpen (π.app U.1 a)) (hWle : W ≤ π ⁻¹ᵁ U.1),
      X.presheaf.map (homOfLE hWle).op (π.app U.1 (a ^ m) * b) =
        X.presheaf.map (homOfLE hWle).op (π.app U.1 c) →
      X.presheaf.map (homOfLE (X.basicOpen_le (π.app U.1 a))).op (π.app U.1 (a ^ m) * b) =
        X.presheaf.map (homOfLE (X.basicOpen_le (π.app U.1 a))).op (π.app U.1 c) := by
    rintro W rfl _ h
    exact h
  obtain ⟨k, hk⟩ := exists_of_res_eq_of_qcqs (π.isCompact_preimage U.2.isCompact)
    (π.isQuasiSeparated_preimage U.2.isQuasiSeparated) (key' _ hW hXle key)
  refine ⟨k + m, a ^ k * c, ?_⟩
  simp only [map_mul, map_pow] at hk ⊢
  rw [← hk, pow_add, mul_assoc]

end Desingularization.FunctorialResolution.CanonicalNormalization

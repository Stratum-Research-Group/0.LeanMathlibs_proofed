import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.SectionExtensionQcqs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.NonZeroDivisorIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.InjectiveSections
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.app_presheaf_map {S X : Scheme.{u}} (π : X ⟶ S) {U V : S.Opens} (h : V ≤ U) (y : Γ(S, U)) :
    π.app V (S.presheaf.map (homOfLE h).op y) =
      X.presheaf.map (homOfLE (π.preimage_mono h)).op (π.app U y) := by
  have hnat := π.naturality (homOfLE h).op
  rw [← CommRingCat.comp_apply, hnat, CommRingCat.comp_apply]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.app_injective {S X : Scheme.{u}} [IsReduced S] (π : X ⟶ S) (S' : S.Opens)
    (happ : ∀ V : S.Opens, V ≤ S' → IsIso (π.app V)) (U : S.affineOpens) (a : Γ(S, U.1))
    (ha : a ∈ nonZeroDivisors Γ(S, U.1)) (haS : S.basicOpen a ≤ S') :
    Function.Injective (π.app U.1) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx0
  have hxa : x * a ≠ 0 := fun h => hx0 ((mul_right_mem_nonZeroDivisors_eq_zero_iff ha).mp h)
  have hVS : S.basicOpen (x * a) ≤ S' := by
    rw [Scheme.basicOpen_mul]
    exact inf_le_right.trans haS
  have hne : S.basicOpen (x * a) ≠ ⊥ := (basicOpen_eq_bot_iff _).not.mpr hxa
  have hiso := happ _ hVS
  have hr : π.app (S.basicOpen (x * a))
      (S.presheaf.map (homOfLE (S.basicOpen_le (x * a))).op (x * a)) = 0 := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.app_presheaf_map, map_mul, hx, zero_mul, map_zero]
  have hinj := (asIso (π.app (S.basicOpen (x * a)))).commRingCatIsoToRingEquiv.injective
  have hr0 : S.presheaf.map (homOfLE (S.basicOpen_le (x * a))).op (x * a) = 0 := by
    apply hinj
    change π.app _ _ = π.app _ 0
    rw [hr, map_zero]
  have hres := Scheme.basicOpen_res S (x * a) (homOfLE (S.basicOpen_le (x * a))).op
  rw [hr0, Scheme.basicOpen_zero, inf_idem] at hres
  exact hne hres.symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.exists_mul_eq_app {S X : Scheme.{u}} (π : X ⟶ S) [QuasiCompact π] [QuasiSeparated π] (S' : S.Opens)
    (happ : ∀ V : S.Opens, V ≤ S' → IsIso (π.app V)) (U : S.affineOpens) (a : Γ(S, U.1))
    (ha' : π.app U.1 a ∈ nonZeroDivisors Γ(X, π ⁻¹ᵁ U.1)) (haS : S.basicOpen a ≤ S')
    (b : Γ(X, π ⁻¹ᵁ U.1)) : ∃ (n : ℕ) (c : Γ(S, U.1)), π.app U.1 (a ^ n) * b = π.app U.1 c := by
  have hiso := happ _ haS
  have hle : π ⁻¹ᵁ S.basicOpen a ≤ π ⁻¹ᵁ U.1 := π.preimage_mono (S.basicOpen_le a)
  obtain ⟨t, ht⟩ := (asIso (π.app (S.basicOpen a))).commRingCatIsoToRingEquiv.surjective
    (X.presheaf.map (homOfLE hle).op b)
  change π.app _ t = _ at ht
  have hloc := U.2.isLocalization_basicOpen a
  obtain ⟨⟨c, ⟨_, n, rfl⟩⟩, hc⟩ := IsLocalization.surj (Submonoid.powers a) t
  have hc' : π.app _ t * π.app _ (S.presheaf.map (homOfLE (S.basicOpen_le a)).op (a ^ n)) =
      π.app _ (S.presheaf.map (homOfLE (S.basicOpen_le a)).op c) := by
    rw [← map_mul]
    exact congrArg _ hc
  rw [ht, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.app_presheaf_map, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.app_presheaf_map, ← map_mul] at hc'
  have hz : X.presheaf.map (homOfLE hle).op (π.app U.1 (a ^ n) * b - π.app U.1 c) = 0 := by
    rw [map_sub, mul_comm, hc', sub_self]
  have hb : X.basicOpen (π.app U.1 a) ≤ π ⁻¹ᵁ S.basicOpen a := (Scheme.preimage_basicOpen π a).ge
  have hz' : X.presheaf.map (homOfLE (X.basicOpen_le (π.app U.1 a))).op
      (π.app U.1 (a ^ n) * b - π.app U.1 c) = 0 := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.presheaf_map_map hle hb, hz, map_zero]
  obtain ⟨m, hm⟩ := exists_of_res_zero_of_qcqs (U := π ⁻¹ᵁ U.1)
    (π.isCompact_preimage U.2.isCompact) (π.isQuasiSeparated_preimage U.2.isQuasiSeparated) hz'
  refine ⟨n, c, ?_⟩
  have hfin :=
    (mul_right_mem_nonZeroDivisors_eq_zero_iff (pow_mem ha' m)).mp ((mul_comm _ _).trans hm)
  exact sub_eq_zero.mp hfin

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.InjectiveSections

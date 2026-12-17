import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.NormalSchemeSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.NonZeroDivisorIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.IntegralEquationSections
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.exists_eq_app_of_integral_equation {S X : Scheme.{u}} [IsReduced X] (π : X ⟶ S) (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme X)
    (S' : S.Opens) (hXd : Dense ((π ⁻¹ᵁ S' : X.Opens) : Set X))
    (hst : ∀ x : X, π x ∈ S' → IsIso (π.stalkMap x)) (U : S.affineOpens) (a : Γ(S, U.1))
    (ha : a ∈ nonZeroDivisors Γ(S, U.1)) (c : Γ(S, U.1)) (m : ℕ) (r : ℕ → Γ(S, U.1))
    (h : c ^ m + ∑ i ∈ Finset.range m, r (m - i) * a ^ (m - i) * c ^ i = 0) :
    ∃ b : Γ(X, π ⁻¹ᵁ U.1), π.app U.1 a * b = π.app U.1 c := by
  have loc : ∀ (W : X.affineOpens) (hW : W.1 ≤ π ⁻¹ᵁ U.1),
      ∃ y : Γ(X, W.1), π.appLE U.1 W.1 hW a * y = π.appLE U.1 W.1 hW c := by
    intro W hW
    have hnzd := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.appLE_mem_nonZeroDivisors π S' hXd hst U W.1 hW a ha
    obtain ⟨y, hy⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.dvd_of_integral_equation_of_normal
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.isIntegrallyClosed_localization_sections_of_isNormalScheme hX W.2) (π.appLE U.1 W.1 hW a) hnzd
      (π.appLE U.1 W.1 hW c) 1 m (fun j => π.appLE U.1 W.1 hW (r j)) (by
        have := congrArg (π.appLE U.1 W.1 hW) h
        simpa only [map_add, map_sum, map_mul, map_pow, map_zero, one_mul] using this)
    exact ⟨y, by simpa only [pow_one] using hy⟩
  choose y hy using loc
  let ι := {W : X.affineOpens // W.1 ≤ π ⁻¹ᵁ U.1}
  let Uc : ι → X.Opens := fun i => i.1.1
  have hcover : π ⁻¹ᵁ U.1 ≤ iSup Uc := by
    intro x hx
    obtain ⟨W, hWa, hxW, hWle⟩ := (Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens) hx
    exact Opens.mem_iSup.mpr ⟨⟨⟨W, hWa⟩, hWle⟩, hxW⟩
  have hres : ∀ (V W : X.Opens) (hW : W ≤ π ⁻¹ᵁ U.1) (hVW : V ≤ W) (z : Γ(S, U.1)),
      X.presheaf.map (homOfLE hVW).op (π.appLE U.1 W hW z) = π.appLE U.1 V (hVW.trans hW) z := by
    intro V W hW hVW z
    rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
  have hcompat : TopCat.Presheaf.IsCompatible X.sheaf.1 Uc (fun i => y i.1 i.2) := by
    intro i j
    have hV : Uc i ⊓ Uc j ≤ π ⁻¹ᵁ U.1 := inf_le_left.trans i.2
    have hnzd := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.appLE_mem_nonZeroDivisors π S' hXd hst U (Uc i ⊓ Uc j) hV a ha
    have e1 : π.appLE U.1 (Uc i ⊓ Uc j) hV a *
        X.presheaf.map (homOfLE (inf_le_left : Uc i ⊓ Uc j ≤ Uc i)).op (y i.1 i.2) =
        π.appLE U.1 (Uc i ⊓ Uc j) hV c := by
      rw [← hres _ _ i.2 inf_le_left, ← map_mul, hy, hres]
    have e2 : π.appLE U.1 (Uc i ⊓ Uc j) hV a *
        X.presheaf.map (homOfLE (inf_le_right : Uc i ⊓ Uc j ≤ Uc j)).op (y j.1 j.2) =
        π.appLE U.1 (Uc i ⊓ Uc j) hV c := by
      rw [← hres _ _ j.2 inf_le_right, ← map_mul, hy, hres]
    have hd : π.appLE U.1 (Uc i ⊓ Uc j) hV a *
        (X.presheaf.map (homOfLE (inf_le_left : Uc i ⊓ Uc j ≤ Uc i)).op (y i.1 i.2) -
          X.presheaf.map (homOfLE (inf_le_right : Uc i ⊓ Uc j ≤ Uc j)).op (y j.1 j.2)) = 0 := by
      rw [mul_sub, e1, e2, sub_self]
    have := (mem_nonZeroDivisors_iff.mp hnzd).1 _ hd
    exact sub_eq_zero.mp this
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' X.sheaf Uc (π ⁻¹ᵁ U.1)
    (fun i : ι => homOfLE i.2) hcover (fun i => y i.1 i.2) hcompat
  let s' : Γ(X, π ⁻¹ᵁ U.1) := s
  refine ⟨s', ?_⟩
  apply TopCat.Sheaf.eq_of_locally_eq' X.sheaf Uc (π ⁻¹ᵁ U.1) (fun i : ι => homOfLE i.2) hcover
  intro i
  have hs' := hs i
  change X.presheaf.map (homOfLE i.2).op (π.app U.1 a * s') = X.presheaf.map (homOfLE i.2).op (π.app U.1 c)
  change X.presheaf.map (homOfLE i.2).op s' = y i.1 i.2 at hs'
  rw [map_mul, hs']
  exact hy i.1 i.2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.IntegralEquationSections

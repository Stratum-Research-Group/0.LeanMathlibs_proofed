import Desingularization.FunctorialResolution.CanonicalNormalization.NonZeroDivisorsOnBasicOpens
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace Desingularization.FunctorialResolution.CanonicalNormalization

theorem exists_of_integral_equation {S X : Scheme.{u}} [IsReduced X] (π : X ⟶ S) (hX : Desingularization.FunctorialResolution.Ingredients.IsNormalScheme X)
    (S' : S.Opens) (hXd : Dense ((π ⁻¹ᵁ S' : X.Opens) : Set X))
    (hst : ∀ x : X, π x ∈ S' → IsIso (π.stalkMap x)) (U : S.affineOpens) (a : Γ(S, U.1))
    (ha : a ∈ nonZeroDivisors Γ(S, U.1)) (c : Γ(S, U.1)) (m : ℕ) (r : ℕ → Γ(S, U.1))
    (h : c ^ m + ∑ i ∈ Finset.range m, r (m - i) * a ^ (m - i) * c ^ i = 0) :
    ∃ b : Γ(X, π ⁻¹ᵁ U.1), π.app U.1 a * b = π.app U.1 c := by
  classical
  have key : ∀ (V : X.Opens) (hV : V ≤ π ⁻¹ᵁ U.1), π.appLE U.1 V hV a ∈ nonZeroDivisors Γ(X, V) :=
    fun V hV => appLE_mem_nonZeroDivisors π S' hXd hst U V hV a ha
  have res : ∀ (V V' : X.Opens) (hV : V ≤ π ⁻¹ᵁ U.1) (i : V' ⟶ V) (x : Γ(S, U.1)),
      X.presheaf.map i.op (π.appLE U.1 V hV x) = π.appLE U.1 V' (i.le.trans hV) x := by
    intro V V' hV i x
    rw [← CategoryTheory.comp_apply, Scheme.Hom.appLE_map]
  have loc : ∀ V : X.affineOpens, ∀ hV : (V : X.Opens) ≤ π ⁻¹ᵁ U.1,
      ∃ y : Γ(X, V), π.appLE U.1 V hV a * y = π.appLE U.1 V hV c := by
    intro V hV
    obtain ⟨y, hy⟩ := Desingularization.FunctorialResolution.IntegralClosurePowers.pow_dvd_of_integral_equation_of_locally_normal
      (Desingularization.FunctorialResolution.IntegralClosurePowers.isNormal_localization_maximal_sections hX V.2)
      (π.appLE U.1 V hV a) (key V hV) (π.appLE U.1 V hV c) 1 m (fun k => π.appLE U.1 V hV (r k)) (by
        have := congrArg (π.appLE U.1 V hV) h
        simpa [map_add, map_sum, map_mul, map_pow] using this)
    exact ⟨y, by simpa using hy⟩
  let ι := {V : X.affineOpens // (V : X.Opens) ≤ π ⁻¹ᵁ U.1}
  let Uf : ι → X.Opens := fun i => (i.1 : X.Opens)
  choose y hy using fun i : ι => loc i.1 i.2
  have hcomp : TopCat.Presheaf.IsCompatible X.sheaf.obj Uf y := by
    intro i j
    have hT : Uf i ⊓ Uf j ≤ π ⁻¹ᵁ U.1 := inf_le_left.trans i.2
    apply (mul_cancel_left_mem_nonZeroDivisors (key _ hT)).mp
    calc π.appLE U.1 _ hT a * X.presheaf.map (Opens.infLELeft (Uf i) (Uf j)).op (y i)
        = X.presheaf.map (Opens.infLELeft (Uf i) (Uf j)).op (π.appLE U.1 (Uf i) i.2 a * y i) := by
          rw [map_mul, res]
      _ = π.appLE U.1 _ hT c := by rw [hy i, res]
      _ = X.presheaf.map (Opens.infLERight (Uf i) (Uf j)).op (π.appLE U.1 (Uf j) j.2 a * y j) := by
          rw [hy j, res]
      _ = π.appLE U.1 _ hT a * X.presheaf.map (Opens.infLERight (Uf i) (Uf j)).op (y j) := by
          rw [map_mul, res]
  have hcover : π ⁻¹ᵁ U.1 ≤ iSup Uf := by
    intro x hx
    obtain ⟨V, hVa, hxV, hVW⟩ := (Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens) hx
    exact Opens.mem_iSup.mpr ⟨⟨⟨V, hVa⟩, hVW⟩, hxV⟩
  obtain ⟨b, hb, -⟩ := X.sheaf.existsUnique_gluing' Uf (π ⁻¹ᵁ U.1) (fun i => homOfLE i.2) hcover y hcomp
  refine ⟨b, ?_⟩
  apply X.sheaf.eq_of_locally_eq' Uf (π ⁻¹ᵁ U.1) (fun i => homOfLE i.2) hcover
  intro i
  have e1 := res (π ⁻¹ᵁ U.1) (Uf i) le_rfl (homOfLE i.2) a
  have e2 := res (π ⁻¹ᵁ U.1) (Uf i) le_rfl (homOfLE i.2) c
  rw [← Scheme.Hom.app_eq_appLE] at e1 e2
  have hbi := hb i
  erw [map_mul, e1, e2, hbi]
  exact hy i

end Desingularization.FunctorialResolution.CanonicalNormalization

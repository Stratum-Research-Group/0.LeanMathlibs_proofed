import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ProjNormalScheme
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ProjMapAwayCharts
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ClosedImmersionOfSurjectiveGradedMap
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure

open DirectSum HomogeneousLocalization

section
variable {R P B : Type u} [CommRing R] [CommRing P] [Algebra R P] [CommRing B] [Algebra R B]
  {𝒮 : ℕ → Submodule R P} [GradedAlgebra 𝒮] {𝒜 : ℕ → Submodule R B} [GradedAlgebra 𝒜]
  (φ : P →ₐ[R] B) (hφ : ∀ (n : ℕ) (x : P), x ∈ 𝒮 n → φ x ∈ 𝒜 n)

theorem isIntegral_awayMap_toHomogeneousIntegralClosure {d : ℕ} {s : P} (hs : s ∈ 𝒮 d) :
    (Away.map (toHomogeneousIntegralClosure φ hφ) s).IsIntegral := by
  refine isIntegral_awayMap_of_homogeneous_equation (toHomogeneousIntegralClosure φ hφ) hs fun n y hy => ?_
  obtain ⟨k, q, hq, he⟩ := exists_homogeneous_integral_equation φ hφ hy.1 hy.2
  refine ⟨k, q, hq, Subtype.ext ?_⟩
  simpa [coe_toHomogeneousIntegralClosure] using he

set_option backward.isDefEq.respectTransparency.types false in
theorem isIntegralHom_map_toHomogeneousIntegralClosure :
    IsIntegralHom (ProjMap.map (toHomogeneousIntegralClosure φ hφ) (irrelevant_le_radical_map_irrelevant φ hφ)) := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsIntegralHom.{u})
    (fun k : (Σ i : PNat, 𝒮 i) => Proj.basicOpen 𝒮 (k.2 : P))
    ProjectiveBlowup.iSup_basicOpen_pos_degree_eq_top fun k => ?_
  obtain ⟨i, s, hs'⟩ := k
  have hi : 0 < (i : ℕ) := i.2
  simp only at hs' ⊢
  set f := ProjMap.map (toHomogeneousIntegralClosure φ hφ) (irrelevant_le_radical_map_irrelevant φ hφ)
  have hpre : f ⁻¹ᵁ Proj.basicOpen 𝒮 s = Proj.basicOpen (homogeneousIntegralClosureGrading 𝒜 φ.range) (toHomogeneousIntegralClosure φ hφ s) := by
    first
    | rfl
    | (ext x; rfl)
  have : IsAffine (f ⁻¹ᵁ Proj.basicOpen 𝒮 s).toScheme :=
    (Proj.isAffineOpen_basicOpen (homogeneousIntegralClosureGrading 𝒜 φ.range) (toHomogeneousIntegralClosure φ hφ s) ((toHomogeneousIntegralClosure φ hφ).2 hs') hi : _)
  have : IsAffine (Proj.basicOpen 𝒮 s).toScheme := Proj.isAffineOpen_basicOpen 𝒮 s hs' hi
  rw [HasAffineProperty.iff_of_isAffine (P := @IsIntegralHom)]
  refine ⟨inferInstance, ?_⟩
  rw [morphismRestrict_app']
  refine (Scheme.Hom.appLE_congr _ _ (Scheme.Opens.ι_image_top _)
    (show (f ⁻¹ᵁ Proj.basicOpen 𝒮 s).ι ''ᵁ ((f ∣_ Proj.basicOpen 𝒮 s) ⁻¹ᵁ ⊤)
      = Proj.basicOpen (homogeneousIntegralClosureGrading 𝒜 φ.range) (toHomogeneousIntegralClosure φ hφ s) by simp [f]; exact hpre)
    (fun ψ => ψ.hom.IsIntegral)).mpr ?_
  have h := ProjMap.awayToSection_comp_appLE (toHomogeneousIntegralClosure φ hφ) (irrelevant_le_radical_map_irrelevant φ hφ) hs'
  have hA : IsIso (Proj.awayToSection 𝒮 s) := (Proj.basicOpenIsoAway 𝒮 s hs' hi).isIso_hom
  rw [(IsIso.eq_inv_comp _).mpr h]
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom]
  have hB : IsIso (Proj.awayToSection (homogeneousIntegralClosureGrading 𝒜 φ.range) (toHomogeneousIntegralClosure φ hφ s)) :=
    (Proj.basicOpenIsoAway (homogeneousIntegralClosureGrading 𝒜 φ.range) (toHomogeneousIntegralClosure φ hφ s) ((toHomogeneousIntegralClosure φ hφ).2 hs') hi).isIso_hom
  have sA : Function.Surjective (inv (Proj.awayToSection 𝒮 s)).hom :=
    (ConcreteCategory.bijective_of_isIso _).2
  have sB : Function.Surjective (Proj.awayToSection (homogeneousIntegralClosureGrading 𝒜 φ.range) (toHomogeneousIntegralClosure φ hφ s)).hom :=
    (ConcreteCategory.bijective_of_isIso _).2
  exact RingHom.IsIntegral.trans _ _ (RingHom.isIntegral_of_surjective _ sA)
    (RingHom.IsIntegral.trans _ _ (isIntegral_awayMap_toHomogeneousIntegralClosure φ hφ hs') (RingHom.isIntegral_of_surjective _ sB))

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure

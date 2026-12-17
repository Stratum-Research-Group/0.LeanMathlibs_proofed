import Mathlib
universe u_1 u_2 u_4 u_5

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure

variable {A : Type u_1} {B : Type u_2} {σ : Type u_4} {τ : Type u_5}
  [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
  (f : GradedRingHom 𝒜 ℬ)
  (hf : (HomogeneousIdeal.irrelevant ℬ).toIdeal ≤ ((HomogeneousIdeal.irrelevant 𝒜).map f).toIdeal.radical)

@[simps]
def ProjSpectrumComap.comapFun (p : ProjectiveSpectrum ℬ) : ProjectiveSpectrum 𝒜 where
  asHomogeneousIdeal := p.1.comap f
  isPrime := p.2.comap f
  not_irrelevant_le le := by
    apply p.not_irrelevant_le
    have key : (HomogeneousIdeal.irrelevant ℬ).toIdeal ≤ p.asHomogeneousIdeal.toIdeal := by
      refine hf.trans ?_
      rw [p.isPrime.radical_le_iff, HomogeneousIdeal.toIdeal_map, Ideal.map_le_iff_le_comap]
      exact fun x hx => le hx
    exact fun x hx => key hx

noncomputable def ProjSpectrumComap.comap : C(ProjectiveSpectrum ℬ, ProjectiveSpectrum 𝒜) :=
  { toFun := Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure.ProjSpectrumComap.comapFun f hf
    continuous_toFun := by
      rw [(ProjectiveSpectrum.isTopologicalBasis_basic_opens 𝒜).continuous_iff]
      rintro _ ⟨a, rfl⟩
      have e : Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure.ProjSpectrumComap.comapFun f hf ⁻¹'
          (ProjectiveSpectrum.basicOpen 𝒜 a : Set (ProjectiveSpectrum 𝒜)) =
          (ProjectiveSpectrum.basicOpen ℬ (f a) : Set (ProjectiveSpectrum ℬ)) := by
        ext p
        rfl
      rw [e]
      exact ProjectiveSpectrum.isOpen_basicOpen ℬ }

noncomputable def ProjMap.comapStructureSheafFun (U : TopologicalSpace.Opens (ProjectiveSpectrum 𝒜))
    (V : TopologicalSpace.Opens (ProjectiveSpectrum ℬ)) (hUV : V.carrier ≤ ProjSpectrumComap.comap f hf ⁻¹' U.carrier)
    (s : (x : U) → HomogeneousLocalization.AtPrime 𝒜 (HomogeneousSubmodule.toSubmodule x.1.asHomogeneousIdeal))
    (y : V) : HomogeneousLocalization.AtPrime ℬ (HomogeneousSubmodule.toSubmodule y.1.asHomogeneousIdeal) :=
  HomogeneousLocalization.localRingHom f _ y.1.1.1 rfl <|
    s ⟨Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure.ProjSpectrumComap.comap f hf y.1, hUV y.2⟩

set_option backward.isDefEq.respectTransparency false in
theorem ProjMap.isLocallyFraction_comapStructureSheafFun (U : TopologicalSpace.Opens (ProjectiveSpectrum 𝒜))
    (V : TopologicalSpace.Opens (ProjectiveSpectrum ℬ)) (hUV : V.carrier ≤ ProjSpectrumComap.comap f hf ⁻¹' U.carrier)
    (s : (x : U) → HomogeneousLocalization.AtPrime 𝒜 (HomogeneousSubmodule.toSubmodule x.1.asHomogeneousIdeal))
    (hs : (AlgebraicGeometry.ProjectiveSpectrum.StructureSheaf.isLocallyFraction 𝒜).pred s) :
    (AlgebraicGeometry.ProjectiveSpectrum.StructureSheaf.isLocallyFraction ℬ).pred
      (ProjMap.comapStructureSheafFun f hf U V hUV s) := by
  rintro ⟨p, hpV⟩
  rcases hs ⟨Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure.ProjSpectrumComap.comap f hf p, hUV hpV⟩ with ⟨W, m, iWU, i, a, b, hb, h_frac⟩
  refine ⟨W.comap (Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure.ProjSpectrumComap.comap f hf) ⊓ V, ⟨m, hpV⟩,
    TopologicalSpace.Opens.infLERight _ _, i,
    f.gradedAddHom i a, f.gradedAddHom i b, fun ⟨q, ⟨hqW, hqV⟩⟩ ↦ hb ⟨_, hqW⟩,
    fun ⟨q, ⟨hqW, hqV⟩⟩ ↦ ?_⟩
  ext
  specialize h_frac ⟨_, hqW⟩
  simp_all [Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure.ProjMap.comapStructureSheafFun]

set_option backward.isDefEq.respectTransparency false in
noncomputable def ProjMap.comapStructureSheaf (U : TopologicalSpace.Opens (ProjectiveSpectrum 𝒜))
    (V : TopologicalSpace.Opens (ProjectiveSpectrum ℬ)) (hUV : V.carrier ≤ ProjSpectrumComap.comap f hf ⁻¹' U.carrier) :
    (AlgebraicGeometry.ProjectiveSpectrum.Proj.structureSheaf 𝒜).obj.obj (Opposite.op U) →+*
      (AlgebraicGeometry.ProjectiveSpectrum.Proj.structureSheaf ℬ).obj.obj (Opposite.op V) where
  toFun s := ⟨Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure.ProjMap.comapStructureSheafFun _ _ _ _ hUV s.1,
      Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure.ProjMap.isLocallyFraction_comapStructureSheafFun _ _ _ _ hUV _ s.2⟩
  map_one' := by ext; simp [Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure.ProjMap.comapStructureSheafFun]
  map_zero' := by ext; simp [Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure.ProjMap.comapStructureSheafFun]
  map_add' x y := by ext; simp [Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure.ProjMap.comapStructureSheafFun]
  map_mul' x y := by ext; simp [Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure.ProjMap.comapStructureSheafFun]

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure

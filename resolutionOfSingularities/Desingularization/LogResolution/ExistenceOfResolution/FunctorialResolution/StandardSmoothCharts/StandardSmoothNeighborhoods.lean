import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.Smooth.Locus
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.StandardSmoothNeighborhoods
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.exists_standardSmooth_open_nhds {Y : Scheme.{u}} {R : Type u} [CommRing R] (h : Y ⟶ Spec (CommRingCat.of R)) [Smooth h]
    {A : Type u} [CommRing A] [IsLocalRing A] (z : Spec (CommRingCat.of A) ⟶ Y) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B) (_ : Algebra.IsStandardSmooth R B)
      (ιB : Spec (CommRingCat.of B) ⟶ Y) (β : B →+* A),
      IsOpenImmersion ιB ∧ ιB ≫ h = Spec.map (CommRingCat.ofHom (algebraMap R B)) ∧
      Spec.map (CommRingCat.ofHom β) ≫ ιB = z := by
  classical
  obtain ⟨W, hW, hxW, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens)
    (show z.base (IsLocalRing.closedPoint A) ∈ (⊤ : Y.Opens) from trivial)
  have hW' : IsAffineOpen W := hW
  have hrange : Set.range z ⊆ Set.range hW'.fromSpec := by
    rw [hW'.range_fromSpec]
    rintro _ ⟨y, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint y).map z.base.hom.continuous).mem_open W.isOpen hxW
  let z' := IsOpenImmersion.lift hW'.fromSpec z hrange
  have hz' : z' ≫ hW'.fromSpec = z := IsOpenImmersion.lift_fac _ _ _
  let β₀ := Spec.preimage z'
  have hβ₀ : Spec.map β₀ = z' := Spec.map_preimage z'
  let ρ := Spec.preimage (hW'.fromSpec ≫ h)
  have hρ : Spec.map ρ = hW'.fromSpec ≫ h := Spec.map_preimage _
  have hsm : ρ.hom.Smooth := by
    have : Smooth (Spec.map ρ) := by rw [hρ]; infer_instance
    exact HasRingHomProperty.Spec_iff.1 this
  algebraize [ρ.hom]
  let q := (IsLocalRing.maximalIdeal A).comap β₀.hom
  have : q.IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨g, hgq, hstd⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth R q
  have hβg : IsUnit (β₀.hom g) := by
    by_contra hc
    exact hgq ((IsLocalRing.mem_maximalIdeal _).mpr hc)
  refine ⟨Localization.Away g, inferInstance, inferInstance, hstd,
    Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, W) (Localization.Away g))) ≫ hW'.fromSpec,
    IsLocalization.Away.lift g hβg, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, ← hρ, ← Spec.map_comp]
    congr 1
  · rw [← Category.assoc, ← Spec.map_comp, ← hz', ← hβ₀]
    congr 2
    ext a
    simp [IsLocalization.Away.lift]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StandardSmoothCharts.StandardSmoothNeighborhoods

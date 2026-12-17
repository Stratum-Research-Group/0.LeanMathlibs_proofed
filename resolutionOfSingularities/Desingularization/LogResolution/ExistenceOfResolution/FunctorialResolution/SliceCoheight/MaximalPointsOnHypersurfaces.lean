import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.SlicingData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.CoheightConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.EtaleInvariance
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.Hypersurfaces
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.MaximalityTransfer
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.SpecHypersurfaces
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.MaximalPointsOnHypersurfaces
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial Order

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.coheight_le_of_maximal_on_hypersurface : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.CoheightBoundOnMaximalHypersurfacePoints.{u} := by
  intro S _ n _ i g _ w hw hmax
  obtain ⟨R, f, hf, hsub, -⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (show (AffineSpace n S ↘ S) w ∈ ⊤ from trivial)
  obtain ⟨v₀, hv₀⟩ := hsub
  have : IsLocallyNoetherian (Spec R) := isLocallyNoetherian_of_isOpenImmersion f
  have : IsNoetherianRing R := isLocallyNoetherian_Spec.mp inferInstance
  let M := AffineSpace.map n f
  have hP := AffineSpace.isPullback_map (n := n) f
  have : IsOpenImmersion M := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hP.flip hf
  obtain ⟨z, hz1, -⟩ :=
    Scheme.Pullback.exists_preimage_pullback (f := AffineSpace n S ↘ S) (g := f) w v₀ hv₀.symm
  let u := hP.isoPullback.inv z
  have hu : M u = w := by
    rw [← hz1, ← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst]
  have hπ : ∀ x, (AffineSpace n S ↘ S) (M x) = f ((AffineSpace n (Spec R) ↘ Spec R) x) :=
    fun x => by
      rw [← Scheme.Hom.comp_apply, AffineSpace.map_over, Scheme.Hom.comp_apply]
  have hD : ∀ x, M x ∈ (AffineSpace n S).basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial (AffineSpace.coord S i) g) ↔
      x ∈ (AffineSpace n (Spec R)).basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial (AffineSpace.coord (Spec R) i) g) :=
    fun x => by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.mem_basicOpen_evalIntPolynomial_iff, AffineSpace.map_appTop_coord]
  have key := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.coheight_le_on_hypersurface_spec R n i g u (fun h => hw (hu ▸ (hD u).mpr h)) (fun w' h1 h2 h3 => by
    have h4 := hmax (M w') (by rw [hπ, h1, ← hπ, hu]) (fun h => h2 ((hD w').mp h))
      (hu ▸ h3.map M.continuous)
    exact M.isOpenEmbedding.injective (h4.trans hu.symm))
  rw [← hu, coheight_eq_of_isOpenImmersion M, hπ, coheight_eq_of_isOpenImmersion f]
  exact key

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.slice_maximality_transfers : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.SliceMaximalityTransfers.{u} := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.sliceMaximalityTransfers_of_coheight _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.coheight_eq_of_etale _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.coheight_add_one_le_on_hypersurface _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.coheight_le_of_maximal_on_hypersurface

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.MaximalPointsOnHypersurfaces

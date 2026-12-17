import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.Basic
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.NaturalAtlasOfParts
universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycentric_atlas_natural (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.BarycenterIsFaceWitness.{u}) (h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.UniqueDecomposition.{u}) (h3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.AtlasWellFormed.{u}) (h4 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.AtlasProjective.{u}) (h5 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.DecompositionIsoInvariant.{u})
    (h6 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.DecompositionFaceQuotientInvariant.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.IsNaturalBarycentric.{u} _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycentricAtlas := by
  refine ⟨fun M _ hM => ⟨h3 M hM _ (h1 M hM) (h2 M hM _ (h1 M hM)), h4 M hM _ (h1 M hM) (h2 M hM _ (h1 M hM))⟩,
    fun M M' _ _ hM hM' e u' => h5 M M' hM hM' (h2 M hM _ (h1 M hM)) (h2 M' hM' _ (h1 M' hM')) e u',
    fun M M' _ _ hM hM' q hq u' => h6 M M' hM hM' (h2 M hM _ (h1 M hM)) (h2 M' hM' _ (h1 M' hM')) q hq u'⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.exists_natural_barycentric_atlas_of_parts (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.BarycenterIsFaceWitness.{u}) (h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.UniqueDecomposition.{u}) (h3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.AtlasWellFormed.{u}) (h4 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.AtlasProjective.{u}) (h5 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.DecompositionIsoInvariant.{u})
    (h6 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.DecompositionFaceQuotientInvariant.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.ExistsNaturalBarycentricAtlas.{u} := by
  have H := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycentric_atlas_natural h1 h2 h3 h4 h5 h6
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycentricAtlas, fun M _ hM => ⟨⟨(H.1 M hM).1, fun s hs => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.card_chainCone hM.2.2.1 _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycenter hs⟩, (H.1 M hM).2⟩, H.2.1, H.2.2⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.NaturalAtlasOfParts

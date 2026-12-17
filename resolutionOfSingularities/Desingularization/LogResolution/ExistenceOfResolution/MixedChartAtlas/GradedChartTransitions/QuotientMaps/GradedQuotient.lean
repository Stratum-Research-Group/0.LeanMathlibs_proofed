import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRegularityDefs
import Mathlib.Algebra.Order.Group.PiLex
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientMaps.GradedQuotient
section

open DirectSum

section
variable {ι : Type*} [DecidableEq ι] [AddMonoid ι] {R : Type*} [CommRing R] (𝒜 : ι → AddSubgroup R) [GradedRing 𝒜]
  (I : Ideal R)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientMaps.quotientPiece (c : ι) : AddSubgroup (R ⧸ I) := (𝒜 c).map (Ideal.Quotient.mk I).toAddMonoidHom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientMaps.mk_mem_quotientPiece {c : ι} {x : R} (hx : x ∈ 𝒜 c) : Ideal.Quotient.mk I x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientMaps.quotientPiece 𝒜 I c := ⟨x, hx, rfl⟩

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientMaps.instGradedMonoidQuotientPiece : SetLike.GradedMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientMaps.quotientPiece 𝒜 I) where
  one_mem := ⟨1, SetLike.GradedOne.one_mem, show Ideal.Quotient.mk I 1 = 1 from map_one _⟩
  mul_mem := by
    rintro i j _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x * y, SetLike.GradedMul.mul_mem hx hy, show Ideal.Quotient.mk I (x * y) = _ from map_mul _ _ _⟩

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientMaps.quotientDecompose : R →+ ⨁ c, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientMaps.quotientPiece 𝒜 I c :=
  (DFinsupp.mapRange.addMonoidHom (fun c => ((Ideal.Quotient.mk I).toAddMonoidHom.comp (𝒜 c).subtype).codRestrict
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientMaps.quotientPiece 𝒜 I c) (fun y => _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientMaps.mk_mem_quotientPiece 𝒜 I y.2))).comp (decomposeAddEquiv 𝒜).toAddMonoidHom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientMaps.quotientDecompose_apply (z : R) (c : ι) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientMaps.quotientDecompose 𝒜 I z c : R ⧸ I) = Ideal.Quotient.mk I (decompose 𝒜 z c : R) := rfl

end

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientMaps.GradedQuotient

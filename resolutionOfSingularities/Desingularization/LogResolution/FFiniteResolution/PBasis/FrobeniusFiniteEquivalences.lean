import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis
import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
import Desingularization.LogResolution.FFiniteResolution.FrobeniusFinite.FrobeniusFinite
namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

universe u

theorem isPBasis_iff_isPBasis (p : ℕ) {R : Type u} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → R) :
    Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t ↔ IsPBasis p t := Iff.rfl

theorem isFFinite_iff_isFrobeniusFinite (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    Desingularization.LogResolution.ThickLocalUniformization.IsFFinite k p ↔ IsFrobeniusFinite p k := Iff.rfl

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

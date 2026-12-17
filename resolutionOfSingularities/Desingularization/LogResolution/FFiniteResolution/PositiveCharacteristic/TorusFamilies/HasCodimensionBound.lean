import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CodimensionUnderBlowup
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RestrictionWords
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealSheafAndIntegralClosureProperties
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CongruenceModNonUnits
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

theorem isOpenIn_self {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} (h : IsNormalSeparatedVariety W) : IsOpenIn W W := by
  refine ⟨le_rfl, fun R hR => ?_⟩
  obtain ⟨⟨s, -, -, hch, hW⟩, -⟩ := h
  rw [hW] at hR
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
  exact ⟨A, hch A hA, hRA, fun R' hR' => hW ▸ Set.mem_iUnion₂.2 ⟨A, hA, hR'⟩⟩

theorem exists_mem_presentationsAt {K : Type u} [Field K] [Algebra k K] {V : BirationalSpace k K} (M : PresentationFamily V) {z : Subalgebra k K}
    (hz : z ∈ V) : ∃ p, p ∈ M.presentationsAt z := by
  obtain ⟨i, hi⟩ := M.cover z hz
  exact ⟨M.p i, i, rfl, z, hi, le_rfl, le_rfl⟩

theorem hasCodimLE_of_isUnitIn (hM : BirationalSubalgebras.ModelProperties k) (hCodimZeroOfUnitRadius : CodimZeroOfUnitRadius k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {V : BirationalSpace k A.K}
    {C : TorusVarietyWithBoundary k B.K B.j} {c c' : PresentationChain C C.X} (happ : AppendsBallFamily (A := A) i T V c c') (m : ℕ)
    (u : SeminormPoint k B.K) (hu : u ∈ C.tube C.X) (z : Subalgebra k B.K) (hz : z ∈ C.X) (hcz : u.HasCenterOn z) (hT : IsUnitIn z T) :
    c'.HasCodimLE C.X u m := by
  obtain ⟨mb, hM', hball⟩ := happ
  obtain ⟨p, hp⟩ := exists_mem_presentationsAt mb hz
  have hpT : p.T = T := ((hball z hz p hp).1.choose_spec.2).1
  have hmem : mb ∈ c'.M := by rw [hM']; simp
  exact Or.inl ⟨z, hz, hcz, mb, hmem, p, hp, hpT ▸ hT⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CongruenceModNonUnits

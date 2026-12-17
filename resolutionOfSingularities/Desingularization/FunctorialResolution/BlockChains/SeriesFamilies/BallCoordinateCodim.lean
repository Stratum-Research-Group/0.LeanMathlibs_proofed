import Desingularization.SemistableReduction.SeriesFamilies.BallCoordinateCodim
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.RankAndRestrictionConditions
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.StableBlowupCodimConditions
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.BallCodimension
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallCodimension.codimLE_mono {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V} (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V) (W : Desingularization.LogRegularModels.Model k K)
    (w : Desingularization.LogRegularModels.SeminormPoint k K) {m m' : ℕ} (h : c.CodimLE W w m) (hm : m ≤ m') : c.CodimLE W w m' := by
  obtain ⟨R, hR, hc, l, hl, η, hη, ξ, hξ, hηc, ρ, n, d, a, b, htr, hi, hL⟩ := h
  exact ⟨R, hR, hc, l, hl, η, hη, ξ, hξ, hηc, ρ, n, d, a, b,
    le_trans htr (by exact_mod_cast Nat.add_le_add_left hm ρ), hi, hL⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallCodimension.codimLE_of_isUnit_ballCoordinate (hM : BirationalAlgebra.NormalizedBlowupModelProperties k) (hCodimZeroOfUnitRadius : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodimZeroOfUnitRadius k) {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {V : Desingularization.LogRegularModels.Model k A.K}
    {C : Desingularization.LogRegularModels.TorusInvariantPair k B.K B.j} {c c' : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain C C.X} (happ : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.AppendsBallFamily (A := A) i T V c c') (m : ℕ)
    (u : Desingularization.LogRegularModels.SeminormPoint k B.K) (hu : u ∈ C.tube C.X) (z : Subalgebra k B.K) (hz : z ∈ C.X) (hcz : u.HasCenter z) (hT : Desingularization.LogRegularModels.IsUnitIn z T) :
    c'.CodimLE C.X u m := by
  obtain ⟨mb, hM', hball⟩ := happ
  obtain ⟨p, hp⟩ := exists_mem_presentationsAt mb hz
  have hpT : p.T = T := ((hball z hz p hp).1.choose_spec.2).1
  have hmem : mb ∈ c'.M := by rw [hM']; simp
  have h0 := (hCodimZeroOfUnitRadius B.K B.j C C.X C.X c' (hM.self C).1 (isOpenIn_self C.var) C.inv u hu z hz hcz
    ⟨mb, hmem, p, hp, hpT ▸ hT⟩).1
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallCodimension.codimLE_mono c' C.X u h0 (Nat.zero_le m)

end Desingularization.SemistableReduction.BallFamilies.BallCodimension

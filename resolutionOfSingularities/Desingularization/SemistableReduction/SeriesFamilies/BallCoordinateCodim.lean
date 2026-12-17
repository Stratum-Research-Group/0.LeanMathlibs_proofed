import Desingularization.SemistableReduction.SeriesFamilies.StableBlowupCodimConditions
import Desingularization.SemistableReduction.SeriesFamilies.RankAndRestrictionConditions
import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosureAndIdealSheaves
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.BallCodimension
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k]

theorem isOpenIn_self {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} (h : Desingularization.LogRegularModels.IsNormalVariety W) : Desingularization.LogRegularModels.IsOpenSubspace W W := by
  refine ⟨le_rfl, fun R hR => ?_⟩
  obtain ⟨⟨s, -, -, hch, hW⟩, -⟩ := h
  rw [hW] at hR
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
  exact ⟨A, hch A hA, hRA, fun R' hR' => hW ▸ Set.mem_iUnion₂.2 ⟨A, hA, hR'⟩⟩

theorem codimLE_mono {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V} (c : PresentationChain F V) (W : Desingularization.LogRegularModels.Model k K)
    (w : Desingularization.LogRegularModels.SeminormPoint k K) {m m' : ℕ} (h : c.CodimLE W w m) (hm : m ≤ m') : c.CodimLE W w m' := by
  obtain ⟨R, hR, hc, l, hl, η, hη, ξ, hξ, hηc, ρ, n, d, a, b, htr, hi, hL⟩ := h
  exact ⟨R, hR, hc, l, hl, η, hη, ξ, hξ, hηc, ρ, n, d, a, b,
    le_trans htr (by exact_mod_cast Nat.add_le_add_left hm ρ), hi, hL⟩

theorem exists_mem_presentationsAt {K : Type u} [Field K] [Algebra k K] {V : Desingularization.LogRegularModels.Model k K} (M : PresentationFamily V) {z : Subalgebra k K}
    (hz : z ∈ V) : ∃ p, p ∈ M.presentationsAt z := by
  obtain ⟨i, hi⟩ := M.cover z hz
  exact ⟨M.p i, i, rfl, z, hi, le_rfl, le_rfl⟩

theorem codimLE_of_isUnit_ballCoordinate (hM : BirationalAlgebra.NormalizedBlowupModelProperties k) (hCodimZeroOfUnitRadius : CodimZeroOfUnitRadius k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {V : Desingularization.LogRegularModels.Model k A.K}
    {C : Desingularization.LogRegularModels.TorusInvariantPair k B.K B.j} {c c' : PresentationChain C C.X} (happ : AppendsBallFamily (A := A) i T V c c') (m : ℕ)
    (u : Desingularization.LogRegularModels.SeminormPoint k B.K) (hu : u ∈ C.tube C.X) (z : Subalgebra k B.K) (hz : z ∈ C.X) (hcz : u.HasCenter z) (hT : Desingularization.LogRegularModels.IsUnitIn z T) :
    c'.CodimLE C.X u m := by
  obtain ⟨mb, hM', hball⟩ := happ
  obtain ⟨p, hp⟩ := exists_mem_presentationsAt mb hz
  have hpT : p.T = T := ((hball z hz p hp).1.choose_spec.2).1
  have hmem : mb ∈ c'.M := by rw [hM']; simp
  have h0 := (hCodimZeroOfUnitRadius B.K B.j C C.X C.X c' (hM.self C).1 (isOpenIn_self C.var) C.inv u hu z hz hcz
    ⟨mb, hmem, p, hp, hpT ▸ hT⟩).1
  exact codimLE_mono c' C.X u h0 (Nat.zero_le m)

end Desingularization.SemistableReduction.BallFamilies.BallCodimension

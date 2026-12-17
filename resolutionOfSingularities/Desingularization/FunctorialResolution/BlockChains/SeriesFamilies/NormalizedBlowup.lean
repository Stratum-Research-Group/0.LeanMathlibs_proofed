import Desingularization.SemistableReduction.SeriesFamilies.NormalizedBlowup
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.BallPresentations
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.ScalingMoves
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K]

end

variable {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : Desingularization.LogRegularModels.IdealSheaf k A.K} {V : Desingularization.LogRegularModels.Model k A.K}
  {C : Desingularization.LogRegularModels.TorusInvariantPair k B.K B.j} {c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain C C.X} {J' : Desingularization.LogRegularModels.IdealSheaf k B.K}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ScalingMoves.isNormalVariety_normalizedBlowup (hN : NormalizedBlowupChartDescription k) (hS : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsBallLocalization A B i T N s V C c J') : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup A.space s) :=
  (hN.var A.F.var hS.st.1.1).1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ScalingMoves.exists_unique_point_under_of_dominates (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hS : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsBallLocalization A B i T N s V C c J') {z : Subalgebra k B.K}
    (hz : z ∈ C.X) {y : Subalgebra k A.K} (hy : y ∈ V) (hzy : Desingularization.LogRegularModels.Dominates z (y.map i)) :
    ∃ R0 ∈ B.space, ∃ RA ∈ A.space, Desingularization.LogRegularModels.Dominates z R0 ∧ Desingularization.LogRegularModels.Dominates R0 (RA.map i) ∧ Desingularization.LogRegularModels.Dominates y RA ∧
      ∀ R ∈ A.space, Desingularization.LogRegularModels.Dominates R0 (R.map i) → R = RA := by
  obtain ⟨R0, hR0, -, -, -, -, -, -, hzR0⟩ := hS.loc.op.1 hz
  have hR0' := hR0
  rw [hS.cube.X_eq] at hR0'
  obtain ⟨RA, hRA, hR0RA, -⟩ := hR0'
  obtain ⟨Ry, hRy, -, -, -, -, -, -, hyRy⟩ := hS.op.1 hy
  have hzl : BirationalAlgebra.IsLocalSubalgebra z := isLocalSubalgebra_of_mem_variety hB hV C.var hz
  have hSl := isLocalSubalgebra_comap i hzl
  have key : ∀ R ∈ A.space, Desingularization.LogRegularModels.Dominates R0 (R.map i) → R = Ry := fun R hR hd =>
    hV.dom_eq A.F.var hR hRy hSl (dominates_comap_of_dominates_map i (dominates_trans hzR0 hd)) (dominates_trans (dominates_comap_of_dominates_map i hzy) hyRy)
  have hE := key RA hRA hR0RA
  subst hE
  exact ⟨R0, hR0, RA, hRA, hzR0, hR0RA, hyRy, key⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ScalingMoves.exists_principal_generator_of_dominates (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) (hCF : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeProperties k)
    (hS : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsBallLocalization A B i T N s V C c J') {z : Subalgebra k B.K}
    (hz : z ∈ C.X) {y : Subalgebra k A.K} (hy : y ∈ V) (hzy : Desingularization.LogRegularModels.Dominates z (y.map i)) :
    ∃ g0 : A.K, g0 ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal y ∧ A.uniformizerIdeal y = Desingularization.LogRegularModels.spanIn y {g0} ∧ Desingularization.LogRegularModels.pullback C.X C.π z = Desingularization.LogRegularModels.spanIn z {i g0} ∧
      T ∈ z ∧ T ≠ 0 ∧ (∃ n : ℕ, i g0 ^ n ∈ Desingularization.LogRegularModels.spanIn z {T}) ∧
      ∃ R0 ∈ B.space, ∃ RA ∈ A.space, Desingularization.LogRegularModels.Dominates z R0 ∧ Desingularization.LogRegularModels.Dominates R0 (RA.map i) ∧ Desingularization.LogRegularModels.Dominates y RA ∧
        A.F.π RA = Desingularization.LogRegularModels.spanIn RA {g0} := by
  obtain ⟨R0, hR0, RA, hRA, hzR0, hR0RA, hyRA, key⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ScalingMoves.exists_unique_point_under_of_dominates hB hV hS hz hy hzy
  obtain ⟨g0, hg0⟩ := A.pp RA hRA
  obtain ⟨hg0ne, hg0RA⟩ := generator_ne_zero_and_mem hV hI A.F.var A.F.idl hRA hg0
  have hyl : BirationalAlgebra.IsLocalSubalgebra y := isLocalSubalgebra_of_mem_variety hB hV (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ScalingMoves.isNormalVariety_normalizedBlowup hN hS) (hS.op.1 hy)
  have hzl : BirationalAlgebra.IsLocalSubalgebra z := isLocalSubalgebra_of_mem_variety hB hV C.var hz
  have hAy : A.uniformizerIdeal y = Desingularization.LogRegularModels.spanIn y {g0} := by
    show Desingularization.LogRegularModels.pullback A.F.X A.F.π y = _
    rw [hI.pull_at A.F.var hRA hyl hyRA, hg0, spanIn_spanIn_of_le hyRA.1]
  have hg0y : g0 ∈ y := hyRA.1 hg0RA
  have hmem : i g0 ∈ pullAlong i A.space A.F.π R0 :=
    subset_spanIn ⟨RA, hRA, hR0RA, g0, by rw [hg0]; exact subset_spanIn rfl, rfl⟩
  have hC : Desingularization.LogRegularModels.pullback C.X C.π z = Desingularization.LogRegularModels.spanIn z {i g0} := by
    rw [hI.pull_self C.var C.idl hz, hS.loc.π_eq z hz, hI.pull_at B.F.var hR0 hzl hzR0, hS.cube.π_eq R0 hR0]
    show Desingularization.LogRegularModels.spanIn z (Desingularization.LogRegularModels.spanIn R0 _) = _
    rw [spanIn_spanIn_of_le hzR0.1]
    apply spanIn_eq_singleton_of_mem_of_subset
    · exact ⟨RA, hRA, hR0RA, g0, by rw [hg0]; exact subset_spanIn rfl, rfl⟩
    · rintro g ⟨R, hR, hd, f, hf, rfl⟩
      obtain rfl := key R hR hd
      rw [hg0] at hf
      obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hf
      exact mem_spanIn_singleton_iff.2 ⟨i r, hzR0.1 (hR0RA.1 (Subalgebra.mem_map.2 ⟨r, hr, rfl⟩)), by rw [map_mul]⟩
  obtain ⟨-, -, -, -, -, h6, -⟩ := hCF A B i Unit (fun _ => T) (fun _ => N) hS.cube
  obtain ⟨hT0, hTne, hπT⟩ := (h6 ()).2 R0 hR0
  have hg0π : i g0 ∈ B.F.π R0 := by rw [hS.cube.π_eq R0 hR0]; exact hmem
  obtain ⟨-, n, hn⟩ := hπT hg0π
  refine ⟨g0, ⟨hg0y, hg0ne, ?_⟩, hAy, hC, hzR0.1 hT0, hTne, ⟨n, spanIn_subset_spanIn_of_le hzR0.1 subset_spanIn hn⟩,
    R0, hR0, RA, hRA, hzR0, hR0RA, hyRA, hg0⟩
  rw [hAy]
  intro x hx
  obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hx
  exact ⟨y.mul_mem hr hg0y, 1, by rw [pow_one]; exact mem_spanIn_singleton_iff.2 ⟨r, hr, rfl⟩⟩
end Desingularization.SemistableReduction.BallFamilies.ScalingMoves

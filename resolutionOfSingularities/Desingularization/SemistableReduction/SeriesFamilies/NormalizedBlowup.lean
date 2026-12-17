import Desingularization.SemistableReduction.SeriesFamilies.InducedPresentationCoeffs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.ScalingMoves
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K]

theorem spanIn_spanIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') (S : Set K) : Desingularization.LogRegularModels.spanIn R' (Desingularization.LogRegularModels.spanIn R S) = Desingularization.LogRegularModels.spanIn R' S :=
  Set.Subset.antisymm (spanIn_subset_spanIn_of_le le_rfl (spanIn_subset_spanIn_of_le h subset_spanIn))
    (spanIn_subset_spanIn_of_le le_rfl (fun x hx => subset_spanIn (subset_spanIn hx)))

theorem isOpenSubspace_self_of_isNormalVariety (hV : NormalVarietyProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) : Desingularization.LogRegularModels.IsOpenSubspace W W :=
  ⟨subset_rfl, fun R hR => by
    obtain ⟨A, hA, hRA, hAW⟩ := hV.pt hW hR
    exact ⟨A, hA, hRA, hAW⟩⟩

theorem isPoint_of_mem_variety (hV : NormalVarietyProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) : IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := hV.pt hW hR
  exact ⟨A, hA, hRA⟩

theorem isLocalSubalgebra_of_mem_variety (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    BirationalAlgebra.IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := hV.pt hW hR
  exact (hB.spec_iff.1 hRA).1

theorem generator_ne_zero_and_mem (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J)
    {R : Subalgebra k K} (hR : R ∈ W) {g : K} (hg : J R = Desingularization.LogRegularModels.spanIn R {g}) : g ≠ 0 ∧ g ∈ R := by
  obtain ⟨hsub, -, S, -, ⟨f, hfS, hf0⟩, hJS⟩ := hI.at_pt (isOpenSubspace_self_of_isNormalVariety hV hW) hJ hR
  have hgJ : g ∈ J R := by rw [hg]; exact subset_spanIn rfl
  refine ⟨?_, hsub hgJ⟩
  rintro rfl
  have hfJ : f ∈ J R := by rw [hJS]; exact subset_spanIn hfS
  rw [hg] at hfJ
  obtain ⟨r, -, rfl⟩ := mem_spanIn_singleton_iff.1 hfJ
  exact hf0 (mul_zero r)
end

variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : Desingularization.LogRegularModels.IdealSheaf k A.K} {V : Desingularization.LogRegularModels.Model k A.K}
  {C : Desingularization.LogRegularModels.TorusInvariantPair k B.K B.j} {c : PresentationChain C C.X} {J' : Desingularization.LogRegularModels.IdealSheaf k B.K}

theorem isNormalVariety_normalizedBlowup (hN : NormalizedBlowupChartDescription k) (hS : IsBallLocalization A B i T N s V C c J') : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup A.space s) :=
  (hN.var A.F.var hS.st.1.1).1

theorem exists_unique_point_under_of_dominates (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hS : IsBallLocalization A B i T N s V C c J') {z : Subalgebra k B.K}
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

theorem exists_principal_generator_of_dominates (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) (hCF : Cubes.CubeProperties k)
    (hS : IsBallLocalization A B i T N s V C c J') {z : Subalgebra k B.K}
    (hz : z ∈ C.X) {y : Subalgebra k A.K} (hy : y ∈ V) (hzy : Desingularization.LogRegularModels.Dominates z (y.map i)) :
    ∃ g0 : A.K, g0 ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal y ∧ A.uniformizerIdeal y = Desingularization.LogRegularModels.spanIn y {g0} ∧ Desingularization.LogRegularModels.pullback C.X C.π z = Desingularization.LogRegularModels.spanIn z {i g0} ∧
      T ∈ z ∧ T ≠ 0 ∧ (∃ n : ℕ, i g0 ^ n ∈ Desingularization.LogRegularModels.spanIn z {T}) ∧
      ∃ R0 ∈ B.space, ∃ RA ∈ A.space, Desingularization.LogRegularModels.Dominates z R0 ∧ Desingularization.LogRegularModels.Dominates R0 (RA.map i) ∧ Desingularization.LogRegularModels.Dominates y RA ∧
        A.F.π RA = Desingularization.LogRegularModels.spanIn RA {g0} := by
  obtain ⟨R0, hR0, RA, hRA, hzR0, hR0RA, hyRA, key⟩ := exists_unique_point_under_of_dominates hB hV hS hz hy hzy
  obtain ⟨g0, hg0⟩ := A.pp RA hRA
  obtain ⟨hg0ne, hg0RA⟩ := generator_ne_zero_and_mem hV hI A.F.var A.F.idl hRA hg0
  have hyl : BirationalAlgebra.IsLocalSubalgebra y := isLocalSubalgebra_of_mem_variety hB hV (isNormalVariety_normalizedBlowup hN hS) (hS.op.1 hy)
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

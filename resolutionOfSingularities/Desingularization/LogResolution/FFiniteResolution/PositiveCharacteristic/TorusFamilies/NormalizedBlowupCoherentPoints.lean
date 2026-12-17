import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ExpansionUnitMultiples
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallPresentationExpansions
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K]

theorem spanIn_spanIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') (S : Set K) : spanIn R' (spanIn R S) = spanIn R' S :=
  Set.Subset.antisymm (spanIn_subset_spanIn_of_le le_rfl (spanIn_subset_spanIn_of_le h subset_spanIn))
    (spanIn_subset_spanIn_of_le le_rfl (fun x hx => subset_spanIn (subset_spanIn hx)))

theorem isOpenIn_self (hV : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) : IsOpenIn W W :=
  ⟨subset_rfl, fun R hR => by
    obtain ⟨A, hA, hRA, hAW⟩ := hV.pt hW hR
    exact ⟨A, hA, hRA, hAW⟩⟩

theorem isPoint_of_mem_of_isNormalSeparatedVariety (hV : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {R : Subalgebra k K} (hR : R ∈ W) : IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := hV.pt hW hR
  exact ⟨A, hA, hRA⟩

theorem isLocalSubalgebra_of_mem_of_isNormalSeparatedVariety (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    BirationalSubalgebras.IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := hV.pt hW hR
  exact (hB.spec_iff.1 hRA).1

theorem generator_ne_zero_and_mem_of_isCoherentIdeal (hV : VarietyProperties k) (hI : IdealSheafProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J)
    {R : Subalgebra k K} (hR : R ∈ W) {g : K} (hg : J R = spanIn R {g}) : g ≠ 0 ∧ g ∈ R := by
  obtain ⟨hsub, -, S, -, ⟨f, hfS, hf0⟩, hJS⟩ := hI.at_pt (isOpenIn_self hV hW) hJ hR
  have hgJ : g ∈ J R := by rw [hg]; exact subset_spanIn rfl
  refine ⟨?_, hsub hgJ⟩
  rintro rfl
  have hfJ : f ∈ J R := by rw [hJS]; exact subset_spanIn hfS
  rw [hg] at hfJ
  obtain ⟨r, -, rfl⟩ := mem_spanIn_singleton_iff.1 hfJ
  exact hf0 (mul_zero r)
end

variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : IdealSheaf k A.K} {V : BirationalSpace k A.K}
  {C : TorusVarietyWithBoundary k B.K B.j} {c : PresentationChain C C.X} {J' : IdealSheaf k B.K}

theorem isNormalSeparatedVariety_normalizedBlowup (hN : NormalizedBlowupProperties k) (hS : IsBallLocalization A B i T N s V C c J') : IsNormalSeparatedVariety (normalizedBlowup A.space s) :=
  (hN.var A.F.var hS.st.1.1).1

theorem exists_unique_points_under_of_dominates (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hS : IsBallLocalization A B i T N s V C c J') {z : Subalgebra k B.K}
    (hz : z ∈ C.X) {y : Subalgebra k A.K} (hy : y ∈ V) (hzy : Dominates z (y.map i)) :
    ∃ R0 ∈ B.space, ∃ RA ∈ A.space, Dominates z R0 ∧ Dominates R0 (RA.map i) ∧ Dominates y RA ∧
      ∀ R ∈ A.space, Dominates R0 (R.map i) → R = RA := by
  obtain ⟨R0, hR0, -, -, -, -, -, -, hzR0⟩ := hS.loc.op.1 hz
  have hR0' := hR0
  rw [hS.cube.X_eq] at hR0'
  obtain ⟨RA, hRA, hR0RA, -⟩ := hR0'
  obtain ⟨Ry, hRy, -, -, -, -, -, -, hyRy⟩ := hS.op.1 hy
  have hzl : BirationalSubalgebras.IsLocalSubalgebra z := isLocalSubalgebra_of_mem_of_isNormalSeparatedVariety hB hV C.var hz
  have hSl := isLocalSubalgebra_comap i hzl
  have key : ∀ R ∈ A.space, Dominates R0 (R.map i) → R = Ry := fun R hR hd =>
    hV.dom_eq A.F.var hR hRy hSl (dominates_comap_of_dominates_map i (dominates_trans hzR0 hd)) (dominates_trans (dominates_comap_of_dominates_map i hzy) hyRy)
  have hE := key RA hRA hR0RA
  subst hE
  exact ⟨R0, hR0, RA, hRA, hzR0, hR0RA, hyRy, key⟩

theorem exists_boundaryIdeal_generator_of_dominates (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hCF : BallAppending.CubeProperties k)
    (hS : IsBallLocalization A B i T N s V C c J') {z : Subalgebra k B.K}
    (hz : z ∈ C.X) {y : Subalgebra k A.K} (hy : y ∈ V) (hzy : Dominates z (y.map i)) :
    ∃ g0 : A.K, g0 ∈ monomials A.boundaryIdeal y ∧ A.boundaryIdeal y = spanIn y {g0} ∧ pullback C.X C.π z = spanIn z {i g0} ∧
      T ∈ z ∧ T ≠ 0 ∧ (∃ n : ℕ, i g0 ^ n ∈ spanIn z {T}) ∧
      ∃ R0 ∈ B.space, ∃ RA ∈ A.space, Dominates z R0 ∧ Dominates R0 (RA.map i) ∧ Dominates y RA ∧
        A.F.π RA = spanIn RA {g0} := by
  obtain ⟨R0, hR0, RA, hRA, hzR0, hR0RA, hyRA, key⟩ := exists_unique_points_under_of_dominates hB hV hS hz hy hzy
  obtain ⟨g0, hg0⟩ := A.pp RA hRA
  obtain ⟨hg0ne, hg0RA⟩ := generator_ne_zero_and_mem_of_isCoherentIdeal hV hI A.F.var A.F.idl hRA hg0
  have hyl : BirationalSubalgebras.IsLocalSubalgebra y := isLocalSubalgebra_of_mem_of_isNormalSeparatedVariety hB hV (isNormalSeparatedVariety_normalizedBlowup hN hS) (hS.op.1 hy)
  have hzl : BirationalSubalgebras.IsLocalSubalgebra z := isLocalSubalgebra_of_mem_of_isNormalSeparatedVariety hB hV C.var hz
  have hAy : A.boundaryIdeal y = spanIn y {g0} := by
    show pullback A.F.X A.F.π y = _
    rw [hI.pull_at A.F.var hRA hyl hyRA, hg0, spanIn_spanIn_of_le hyRA.1]
  have hg0y : g0 ∈ y := hyRA.1 hg0RA
  have hmem : i g0 ∈ pullbackIdeal i A.space A.F.π R0 :=
    subset_spanIn ⟨RA, hRA, hR0RA, g0, by rw [hg0]; exact subset_spanIn rfl, rfl⟩
  have hC : pullback C.X C.π z = spanIn z {i g0} := by
    rw [hI.pull_self C.var C.idl hz, hS.loc.π_eq z hz, hI.pull_at B.F.var hR0 hzl hzR0, hS.cube.π_eq R0 hR0]
    show spanIn z (spanIn R0 _) = _
    rw [spanIn_spanIn_of_le hzR0.1]
    apply spanIn_eq_spanIn_singleton_of_subset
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
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallPresentationExpansions

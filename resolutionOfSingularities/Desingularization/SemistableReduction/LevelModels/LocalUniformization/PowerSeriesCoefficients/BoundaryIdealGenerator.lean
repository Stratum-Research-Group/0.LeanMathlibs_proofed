import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.InducedPresentationScaling
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.AdmissibleMoves
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

section
variable {K : Type u} [Field K] [Algebra k K]

theorem span_span_of_le {R R' : Subalgebra vk.integer K} (h : R ≤ R') (S : Set K) : span R' (span R S) = span R' S :=
  Set.Subset.antisymm (span_subset_span_of_le le_rfl (span_subset_span_of_le h subset_span))
    (span_subset_span_of_le le_rfl (fun x hx => subset_span (subset_span hx)))

theorem isOpenSubspace_self (hV : VarietyProperties vk) {W : ModelSpace vk K} (hW : IsSeparatedVariety W) : IsOpenSubspace W W :=
  ⟨subset_rfl, fun R hR => by
    obtain ⟨A, hA, hRA, hAW⟩ := hV.pt hW hR
    exact ⟨A, hA, hRA, hAW⟩⟩

theorem isPoint_of_mem_isSeparatedVariety (hV : VarietyProperties vk) {W : ModelSpace vk K} (hW : IsSeparatedVariety W) {R : Subalgebra vk.integer K} (hR : R ∈ W) : IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := hV.pt hW hR
  exact ⟨A, hA, hRA⟩

theorem isLocalSubalgebra_of_mem_isSeparatedVariety (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) {W : ModelSpace vk K} (hW : IsSeparatedVariety W) {R : Subalgebra vk.integer K} (hR : R ∈ W) :
    CommutativeAlgebra.IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := hV.pt hW hR
  exact (hB.spec_iff.1 hRA).1

theorem generator_ne_zero_and_mem_of_isCoherentIdealSheaf (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) {W : ModelSpace vk K} (hW : IsSeparatedVariety W) {J : IdealSheaf vk K} (hJ : IsCoherentIdealSheaf W J)
    {R : Subalgebra vk.integer K} (hR : R ∈ W) {g : K} (hg : J R = span R {g}) : g ≠ 0 ∧ g ∈ R := by
  obtain ⟨hsub, -, S, -, ⟨f, hfS, hf0⟩, hJS⟩ := hI.at_pt (isOpenSubspace_self hV hW) hJ hR
  have hgJ : g ∈ J R := by rw [hg]; exact subset_span rfl
  refine ⟨?_, hsub hgJ⟩
  rintro rfl
  have hfJ : f ∈ J R := by rw [hJS]; exact subset_span hfS
  rw [hg] at hfJ
  obtain ⟨r, -, rfl⟩ := mem_span_singleton_iff.1 hfJ
  exact hf0 (mul_zero r)
end

variable {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : IdealSheaf vk A.K} {V : ModelSpace vk A.K}
  {C : EquivariantVarietyWithBoundary vk B.K B.j} {c : PresentationChain C C.X} {J' : IdealSheaf vk B.K}

theorem isSeparatedVariety_normalizedBlowup (hN : NormalizedBlowupProperties vk) (hS : IsBallLocalization A B i T N s V C c J') : IsSeparatedVariety (normalizedBlowup A.variety s) :=
  (hN.var A.F.var hS.st.1.1).1

theorem exists_unique_points_below_of_dominates (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hS : IsBallLocalization A B i T N s V C c J') {z : Subalgebra vk.integer B.K}
    (hz : z ∈ C.X) {y : Subalgebra vk.integer A.K} (hy : y ∈ V) (hzy : Dominates z (y.map (i.restrictScalars vk.integer))) :
    ∃ R0 ∈ B.variety, ∃ RA ∈ A.variety, Dominates z R0 ∧ Dominates R0 (RA.map (i.restrictScalars vk.integer)) ∧ Dominates y RA ∧
      ∀ R ∈ A.variety, Dominates R0 (R.map (i.restrictScalars vk.integer)) → R = RA := by
  obtain ⟨R0, hR0, -, -, -, -, -, -, hzR0⟩ := hS.loc.op.1 hz
  have hR0' := hR0
  rw [hS.cube.X_eq] at hR0'
  obtain ⟨RA, hRA, hR0RA, -⟩ := hR0'
  obtain ⟨Ry, hRy, -, -, -, -, -, -, hyRy⟩ := hS.op.1 hy
  have hzl : CommutativeAlgebra.IsLocalSubalgebra z := isLocalSubalgebra_of_mem_isSeparatedVariety hB hV C.var hz
  have hSl := isLocalSubalgebra_comap i hzl
  have key : ∀ R ∈ A.variety, Dominates R0 (R.map (i.restrictScalars vk.integer)) → R = Ry := fun R hR hd =>
    hV.dom_eq A.F.var hR hRy hSl (dominates_comap_of_dominates_map i (dominates_trans hzR0 hd)) (dominates_trans (dominates_comap_of_dominates_map i hzy) hyRy)
  have hE := key RA hRA hR0RA
  subst hE
  exact ⟨R0, hR0, RA, hRA, hzR0, hR0RA, hyRy, key⟩

theorem exists_boundaryIdeal_generator_of_dominates (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hN : NormalizedBlowupProperties vk) (hCF : CubeTowers.CubeProperties vk)
    (hS : IsBallLocalization A B i T N s V C c J') {z : Subalgebra vk.integer B.K}
    (hz : z ∈ C.X) {y : Subalgebra vk.integer A.K} (hy : y ∈ V) (hzy : Dominates z (y.map (i.restrictScalars vk.integer))) :
    ∃ g0 : A.K, g0 ∈ monomials A.boundaryIdeal y ∧ A.boundaryIdeal y = span y {g0} ∧ pullback C.X C.π z = span z {i g0} ∧
      T ∈ z ∧ T ≠ 0 ∧ (∃ n : ℕ, i g0 ^ n ∈ span z {T}) ∧
      ∃ R0 ∈ B.variety, ∃ RA ∈ A.variety, Dominates z R0 ∧ Dominates R0 (RA.map (i.restrictScalars vk.integer)) ∧ Dominates y RA ∧
        A.F.π RA = span RA {g0} := by
  obtain ⟨R0, hR0, RA, hRA, hzR0, hR0RA, hyRA, key⟩ := exists_unique_points_below_of_dominates hB hV hS hz hy hzy
  obtain ⟨g0, hg0⟩ := A.pp RA hRA
  obtain ⟨hg0ne, hg0RA⟩ := generator_ne_zero_and_mem_of_isCoherentIdealSheaf hV hI A.F.var A.F.idl hRA hg0
  have hyl : CommutativeAlgebra.IsLocalSubalgebra y := isLocalSubalgebra_of_mem_isSeparatedVariety hB hV (isSeparatedVariety_normalizedBlowup hN hS) (hS.op.1 hy)
  have hzl : CommutativeAlgebra.IsLocalSubalgebra z := isLocalSubalgebra_of_mem_isSeparatedVariety hB hV C.var hz
  have hAy : A.boundaryIdeal y = span y {g0} := by
    show pullback A.F.X A.F.π y = _
    rw [hI.pull_at A.F.var hRA hyl hyRA, hg0, span_span_of_le hyRA.1]
  have hg0y : g0 ∈ y := hyRA.1 hg0RA
  have hmem : i g0 ∈ pullbackIdeal i A.variety A.F.π R0 :=
    subset_span ⟨RA, hRA, hR0RA, g0, by rw [hg0]; exact subset_span rfl, rfl⟩
  have hC : pullback C.X C.π z = span z {i g0} := by
    rw [hI.pull_self C.var C.idl hz, hS.loc.π_eq z hz, hI.pull_at B.F.var hR0 hzl hzR0, hS.cube.π_eq R0 hR0]
    show span z (span R0 _) = _
    rw [span_span_of_le hzR0.1]
    apply span_eq_span_singleton_of_subset
    · exact ⟨RA, hRA, hR0RA, g0, by rw [hg0]; exact subset_span rfl, rfl⟩
    · rintro g ⟨R, hR, hd, f, hf, rfl⟩
      obtain rfl := key R hR hd
      rw [hg0] at hf
      obtain ⟨r, hr, rfl⟩ := mem_span_singleton_iff.1 hf
      exact mem_span_singleton_iff.2 ⟨i r, hzR0.1 (hR0RA.1 (Subalgebra.mem_map.2 ⟨r, hr, rfl⟩)), by rw [map_mul]⟩
  obtain ⟨-, -, -, -, -, h6, -⟩ := hCF A B i Unit (fun _ => T) (fun _ => N) hS.cube
  obtain ⟨hT0, hTne, hπT⟩ := (h6 ()).2 R0 hR0
  have hg0π : i g0 ∈ B.F.π R0 := by rw [hS.cube.π_eq R0 hR0]; exact hmem
  obtain ⟨-, n, hn⟩ := hπT hg0π
  refine ⟨g0, ⟨hg0y, hg0ne, ?_⟩, hAy, hC, hzR0.1 hT0, hTne, ⟨n, span_subset_span_of_le hzR0.1 subset_span hn⟩,
    R0, hR0, RA, hRA, hzR0, hR0RA, hyRA, hg0⟩
  rw [hAy]
  intro x hx
  obtain ⟨r, hr, rfl⟩ := mem_span_singleton_iff.1 hx
  exact ⟨y.mul_mem hr hg0y, 1, by rw [pow_one]; exact mem_span_singleton_iff.2 ⟨r, hr, rfl⟩⟩
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.AdmissibleMoves

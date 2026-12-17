import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.FamilyProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BallPresentation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.MaxUpTo
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsLambdaRadius
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

lemma hasCenter_of_dominates {K : Type u} [Field K] [Algebra k K] {w : SeminormPoint vk K} {R y : Subalgebra vk.integer K} (hw : w.HasCenter R)
    (hd : Dominates R y) : w.HasCenter y := by
  refine ⟨hd.1.trans hw.1, fun f hf => ⟨(hw.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hw.2 f (hd.1 hf)).2]
  constructor
  · intro h hu
    exact h ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · intro h
    exact (hd.2 ⟨hf, h⟩).2

lemma isOpenSubspace_self {K : Type u} [Field K] [Algebra k K] {X : ModelSpace vk K} (hX : IsSeparatedVariety X) : IsOpenSubspace X X := by
  refine ⟨le_rfl, fun R hR => ?_⟩
  obtain ⟨⟨s, -, -, hch, hXe⟩, -⟩ := hX
  have hR' := hR
  rw [hXe] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  refine ⟨A, hch A hA, hRA, ?_⟩
  rw [hXe]
  exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA

lemma idealNorm_idealMul_idealAdd_idealPow (L : AlgebraicLemmas vk) {A : LocalizedFrame vk} {I J : IdealSheaf vk A.K} (hI : A.IsStableIdeal I) (hJ : A.IsStableIdeal J) {w : A.Point} (hw : w ∈ A.F.tube A.variety) :
    A.idealNorm (idealMul I J) w = A.idealNorm I w * A.idealNorm J w ∧ A.idealNorm (idealAdd I J) w = max (A.idealNorm I w) (A.idealNorm J w) ∧
    (∀ n, A.idealNorm (idealPow I n) w = A.idealNorm I w ^ n) ∧ A.idealNorm (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal I) w = A.idealNorm I w :=
  let h := L.valuation_point.norm_ops A.F.var hI.1.1 hJ.1.1 hw.2.2
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

lemma supNormOnBall_eq_idealNorm_of_boundsIdealAt (C : LogTaylorCalculus vk) {A : LocalizedFrame vk} {s J : IdealSheaf vk A.K} (hs : A.IsStableIdeal s) (hJ : A.IsStableIdeal J) {w : A.Point} (hw : w ∈ A.F.tube A.variety)
    (hsee : A.BoundsIdealAt s J w) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : supNormOnBall A.F s J r w = A.idealNorm J w := by
  have N := C.num A.K A.j A.F s J hs.1 hJ.1 w hw
  have hG := N.1.1 hsee
  obtain ⟨_, _, _, _, _, hB0, _, hmono, _, _⟩ := N.2 hG.1
  apply le_antisymm
  · exact (hmono r 1 h0 h1 le_rfl).trans hG.2
  · show idealNorm A.F.X J w ≤ _
    rw [← hB0]
    exact hmono 0 r le_rfl h0 h1

lemma exists_idealNorm_eq_supNormOnBall (C : LogTaylorCalculus vk) {A : LocalizedFrame vk} {s : IdealSheaf vk A.K} (hs : A.IsStableIdeal s) {w : A.Point} (hw : w ∈ A.F.tube A.variety) (hG : HasLogCoordinatesAtCenter A.F s w)
    {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : ∃ η ∈ A.F.tube A.variety, HasLogCoordinatesAtCenter A.F s η ∧ ∀ J, A.F.IsAdmissibleIdeal A.variety J →
      A.idealNorm J η = supNormOnBall A.F s J r w ∧ ∀ r', 0 ≤ r' → r' ≤ 1 → supNormOnBall A.F s J r' η = supNormOnBall A.F s J (max r r') w := by
  obtain ⟨R, hR, hgood⟩ := hG
  obtain ⟨η, hη, R', hR', -, hg', -, -, hJ⟩ := C.ballPt A.K A.j A.F s A.pp hs.1 w hw R hR hgood r h0 h1
  exact ⟨η, hη, ⟨R', hR', hg'⟩, hJ⟩

lemma isStableIdeal_integralClosureIdeal (L : AlgebraicLemmas vk) (FC : FamilyLemmas vk) {A : LocalizedFrame vk} {W : IdealSheaf vk A.K} (hW : A.IsStableIdeal W) : A.IsStableIdeal (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal W) ∧ BallFamilies.IsStrictlyStable A.c A.variety (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal W) := by
  have hInv : BallFamilies.IsStable A.c A.variety W := ⟨hW.1.1, hW.1.2.1, hW.2⟩
  have hE : BallFamilies.IsEquivariant A.c A.variety := (FC.chainProperties.isEquivariant_and_isEquivariant_blowup A.c A.F.var A.F.inv hInv).1
  have hS := (FC.stability.icl_rad A.c A.F.var A.F.inv hE hInv).1
  have hI := ((FC.stability.sinv A.c A.F.var A.F.inv).1 hS).1
  have hQ := (L.model.qops (L.model.self A.F).1 (isOpenSubspace_self A.F.var) hW.1 hW.1).2.2.2
  exact ⟨⟨hQ, hI.2.2⟩, hS⟩

lemma supNormOnBall_integralClosureIdeal (L : AlgebraicLemmas vk) (C : LogTaylorCalculus vk) (FC : FamilyLemmas vk) {A : LocalizedFrame vk} {s W : IdealSheaf vk A.K} (hs : A.IsStableIdeal s) (hW : A.IsStableIdeal W) {w : A.Point} (hw : w ∈ A.F.tube A.variety)
    (hG : HasLogCoordinatesAtCenter A.F s w) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : supNormOnBall A.F s (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal W) r w = supNormOnBall A.F s W r w := by
  obtain ⟨η, hη, -, hJ⟩ := exists_idealNorm_eq_supNormOnBall C hs hw hG h0 h1
  rw [← (hJ _ (isStableIdeal_integralClosureIdeal L FC hW).1.1).1, ← (hJ _ hW.1).1]
  exact (idealNorm_idealMul_idealAdd_idealPow L hW hW hη).2.2.2

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsLambdaRadius

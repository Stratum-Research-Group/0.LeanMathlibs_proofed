import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LocalDominatingModels.FamilyResults
import Desingularization.SemistableReduction.SeriesFamilies.BallPresentations
import Desingularization.SemistableReduction.LocalDominatingModels.MaxOfRange
namespace Desingularization.SemistableReduction.Cubes.ExistsLambdaRadius
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

lemma hasCenter_of_dominates {K : Type u} [Field K] [Algebra k K] {w : Desingularization.LogRegularModels.SeminormPoint k K} {R y : Subalgebra k K} (hw : w.HasCenter R)
    (hd : Desingularization.LogRegularModels.Dominates R y) : w.HasCenter y := by
  refine ⟨hd.1.trans hw.1, fun f hf => ⟨(hw.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hw.2 f (hd.1 hf)).2]
  constructor
  · intro h hu
    exact h ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · intro h
    exact (hd.2 ⟨hf, h⟩).2

lemma isOpenSubspace_self {K : Type u} [Field K] [Algebra k K] {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) : Desingularization.LogRegularModels.IsOpenSubspace X X := by
  refine ⟨le_rfl, fun R hR => ?_⟩
  obtain ⟨⟨s, -, -, hch, hXe⟩, -⟩ := hX
  have hR' := hR
  rw [hXe] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  refine ⟨A, hch A hA, hRA, ?_⟩
  rw [hXe]
  exact Set.subset_biUnion_of_mem (u := fun A => Desingularization.LogRegularModels.spec A) hA

lemma idealNorm_mul_add_pow_integralClosure (L : LocalAlgebraInputs k) {A : LocalizedFrame k} {I J : Desingularization.LogRegularModels.IdealSheaf k A.K} (hI : A.IsStable I) (hJ : A.IsStable J) {w : A.Point} (hw : w ∈ A.F.tube A.space) :
    A.idealNorm (mulIdeal I J) w = A.idealNorm I w * A.idealNorm J w ∧ A.idealNorm (addIdeal I J) w = max (A.idealNorm I w) (A.idealNorm J w) ∧
    (∀ n, A.idealNorm (powIdeal I n) w = A.idealNorm I w ^ n) ∧ A.idealNorm (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal I) w = A.idealNorm I w :=
  let h := L.valuation_point.norm_ops A.F.var hI.1.1 hJ.1.1 hw.2.2
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

lemma ballSup_eq_idealNorm_of_modelBoundsTaylorNorm (C : NormCalculus k) {A : LocalizedFrame k} {s J : Desingularization.LogRegularModels.IdealSheaf k A.K} (hs : A.IsStable s) (hJ : A.IsStable J) {w : A.Point} (hw : w ∈ A.F.tube A.space)
    (hsee : A.ModelBoundsTaylorNorm s J w) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : ballSup A.F s J r w = A.idealNorm J w := by
  have N := C.num A.K A.j A.F s J hs.1 hJ.1 w hw
  have hG := N.1.1 hsee
  obtain ⟨_, _, _, _, _, hB0, _, hmono, _, _⟩ := N.2 hG.1
  apply le_antisymm
  · exact (hmono r 1 h0 h1 le_rfl).trans hG.2
  · show Desingularization.LogRegularModels.idealNorm A.F.X J w ≤ _
    rw [← hB0]
    exact hmono 0 r le_rfl h0 h1

lemma exists_point_idealNorm_eq_ballSup (C : NormCalculus k) {A : LocalizedFrame k} {s : Desingularization.LogRegularModels.IdealSheaf k A.K} (hs : A.IsStable s) {w : A.Point} (hw : w ∈ A.F.tube A.space) (hG : IsLogRegularAtCenterOnBlowup A.F s w)
    {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : ∃ η ∈ A.F.tube A.space, IsLogRegularAtCenterOnBlowup A.F s η ∧ ∀ J, A.F.IsAdmissibleIdeal A.space J →
      A.idealNorm J η = ballSup A.F s J r w ∧ ∀ r', 0 ≤ r' → r' ≤ 1 → ballSup A.F s J r' η = ballSup A.F s J (max r r') w := by
  obtain ⟨R, hR, hgood⟩ := hG
  obtain ⟨η, hη, R', hR', -, hg', -, -, hJ⟩ := C.ballPt A.K A.j A.F s A.pp hs.1 w hw R hR hgood r h0 h1
  exact ⟨η, hη, ⟨R', hR', hg'⟩, hJ⟩

lemma isStable_and_isStrictlyStable_integralClosureIdeal (L : LocalAlgebraInputs k) (FC : FamilyResults k) {A : LocalizedFrame k} {W : Desingularization.LogRegularModels.IdealSheaf k A.K} (hW : A.IsStable W) : A.IsStable (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal W) ∧ BallFamilies.IsStrictlyStable A.c A.space (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal W) := by
  have hInv : BallFamilies.IsStable A.c A.space W := ⟨hW.1.1, hW.1.2.1, hW.2⟩
  have hE : BallFamilies.IsEquivariant A.c A.space := (FC.chainProperties.eqv_of_inv_blowup A.c A.F.var A.F.inv hInv).1
  have hS := (FC.stability.icl_rad A.c A.F.var A.F.inv hE hInv).1
  have hI := ((FC.stability.sinv A.c A.F.var A.F.inv).1 hS).1
  have hQ := (L.model.qops (L.model.self A.F).1 (isOpenSubspace_self A.F.var) hW.1 hW.1).2.2.2.1
  exact ⟨⟨hQ, hI.2.2⟩, hS⟩

lemma ballSup_integralClosureIdeal (L : LocalAlgebraInputs k) (C : NormCalculus k) (FC : FamilyResults k) {A : LocalizedFrame k} {s W : Desingularization.LogRegularModels.IdealSheaf k A.K} (hs : A.IsStable s) (hW : A.IsStable W) {w : A.Point} (hw : w ∈ A.F.tube A.space)
    (hG : IsLogRegularAtCenterOnBlowup A.F s w) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : ballSup A.F s (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal W) r w = ballSup A.F s W r w := by
  obtain ⟨η, hη, -, hJ⟩ := exists_point_idealNorm_eq_ballSup C hs hw hG h0 h1
  rw [← (hJ _ (isStable_and_isStrictlyStable_integralClosureIdeal L FC hW).1.1).1, ← (hJ _ hW.1).1]
  exact (idealNorm_mul_add_pow_integralClosure L hW hW hη).2.2.2

end Desingularization.SemistableReduction.Cubes.ExistsLambdaRadius

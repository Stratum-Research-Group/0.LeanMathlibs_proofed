import Desingularization.SemistableReduction.LocalDominatingModels.MutualBoundsOfLocalizations
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.TaylorNormBoundsOnLinks
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes.ModelTaylorBounds
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.boundsMutually_of_isFrameLocalization (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (LF : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizationProperties k) {A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {I₀ s₁ e I I' : Desingularization.LogRegularModels.IdealSheaf k A.K} {d : ℕ}
    (h₀ : A.IsStable I₀) (h₁ : A.IsStable s₁) (he : A.IsStable e) (hI : A.IsStable I) {F' : Desingularization.LogRegularModels.TorusInvariantPair k A.K A.j} {c' : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F' F'.X}
    (hl : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsFrameLocalization A.F F' A.c c' (mulIdeal s₁ e)) (pp : IsPrincipalUniformizer F') (hI' : c'.IsStable F'.X I')
    (hext : ∀ w ∈ F'.tube F'.X, A.idealNorm I w = A.idealNorm (mulIdeal s₁ e) w ^ d * Desingularization.LogRegularModels.idealNorm F'.X I' w ∧
      ∀ R, IsCenterOnNormalizedBlowup F' I' w R ↔ IsCenterOnNormalizedBlowup A.F I w R)
    {w : A.Point} (hw : w ∈ F'.link) {R : Subalgebra k A.K} (c₂ : IsCenterOnNormalizedBlowup A.F (mulIdeal s₁ e) w R) (c₁ : IsCenterOnNormalizedBlowup A.F s₁ w R)
    (g : Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal R) (hR : R ∈ F'.X) (eq₀ : A.BoundsMutually I₀ s₁ w) (se : A.ModelBoundsTaylorNorm I₀ e w)
    (peq : BoundsMutually F' I' (fun R => (R : Set A.K)) w) : A.BoundsMutually I I₀ w := by
  obtain ⟨-, lf2, lf3, -, -, lf6, -⟩ := LF A _ F' c' hl
  have h₂ := ((C.see.st A).2.2 s₁ e h₁ he).1
  have hw' := hw
  rw [lf3] at hw
  have hwT := hw.2
  have hwA : w ∈ A.F.tube A.space := hw.1.1
  let B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k := ⟨A.K, A.j, F', c', pp⟩
  have cOne : ∀ R', IsCenterOnNormalizedBlowup F' (fun R => (R : Set A.K)) w R' ↔ IsCenterOnNormalizedBlowup A.F (mulIdeal s₁ e) w R' :=
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.isModelCenter_iff_of_isModelCenter C (isAdmissibleIdeal_top (F := F')) hwT h₂.1 hwA (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.isModelCenter_one_of_hasCenter L hR c₂.2) c₂
  have gd2 : IsLogRegularAtCenterOnBlowup A.F (mulIdeal s₁ e) w := ⟨R, c₂, g⟩
  have s22 : A.ModelBoundsTaylorNorm (mulIdeal s₁ e) (mulIdeal s₁ e) w :=
    ((C.see.ops A _ _ _ h₂.1 h₂.1 h₂.1 w hwA).2.2.2.2.2 gd2).1
  have q2 := lf6 _ h₂.1
  have qI := lf6 _ hI.1
  have t1 : ModelBoundsTaylorNorm F' (fun R => (R : Set A.K)) (Desingularization.LogRegularModels.pullback A.space (mulIdeal s₁ e)) w :=
    (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.modelBoundsTaylorNorm_iff_of_isFrameLocalization L LF hl hwT cOne h₂.1).2 s22
  have sB := C.see.st B
  have t2 : ModelBoundsTaylorNorm F' I' (Desingularization.LogRegularModels.pullback A.space (mulIdeal s₁ e)) w :=
    C.see.trans B I' B.unitIdeal (Desingularization.LogRegularModels.pullback A.space (mulIdeal s₁ e)) hI' sB.1 (q2.2.1 h₂) w hwT peq.1 t1
  have t3 : A.ModelBoundsTaylorNorm I (mulIdeal s₁ e) w := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.modelBoundsTaylorNorm_iff_of_isFrameLocalization L LF hl hwT (hext w hwT).2 h₂.1).1 t2
  have gdB : IsLogRegularAtCenterOnBlowup F' (fun R => (R : Set A.K)) w :=
    (C.see.ops B B.unitIdeal (Desingularization.LogRegularModels.pullback A.space (mulIdeal s₁ e)) (Desingularization.LogRegularModels.pullback A.space (mulIdeal s₁ e)) (isAdmissibleIdeal_top (F := F'))
      q2.1 q2.1 w hwT).2.2.2.2.1 t1
  obtain ⟨η, hη, hg⟩ := C.see.gauss B B.unitIdeal (isAdmissibleIdeal_top (F := F')) w hw' gdB
  have ηT : η ∈ F'.tube F'.X := by
    have : η ∈ F'.link := hη
    rw [lf3] at this
    exact this.2
  have n1 : Desingularization.LogRegularModels.idealNorm F'.X (Desingularization.LogRegularModels.pullback A.space (mulIdeal s₁ e)) η = Desingularization.LogRegularModels.idealNorm F'.X (Desingularization.LogRegularModels.pullback A.space (mulIdeal s₁ e)) w :=
    (hg _ q2.1).1 t1
  have n2 : Desingularization.LogRegularModels.idealNorm F'.X I' η = Desingularization.LogRegularModels.idealNorm F'.X I' w := (hg I' hI'.1).1 peq.2
  have t4 : ModelBoundsTaylorNorm F' (fun R => (R : Set A.K)) (Desingularization.LogRegularModels.pullback A.space I) w := by
    refine (hg _ qI.1).2 ?_
    show Desingularization.LogRegularModels.idealNorm F'.X (Desingularization.LogRegularModels.pullback A.space I) η = Desingularization.LogRegularModels.idealNorm F'.X (Desingularization.LogRegularModels.pullback A.space I) w
    rw [(qI.2.2 η ηT).1, (qI.2.2 w hwT).1, (hext η ηT).1, (hext w hwT).1, n2, ← (q2.2.2 η ηT).1,
      ← (q2.2.2 w hwT).1, n1]
  have t5 : A.ModelBoundsTaylorNorm (mulIdeal s₁ e) I w := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.modelBoundsTaylorNorm_iff_of_isFrameLocalization L LF hl hwT cOne hI.1).1 t4
  have c12 : ∀ R', IsCenterOnNormalizedBlowup A.F s₁ w R' ↔ IsCenterOnNormalizedBlowup A.F (mulIdeal s₁ e) w R' := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.isModelCenter_iff_of_isModelCenter C h₁.1 hwA h₂.1 hwA c₁ c₂
  have t6 : A.ModelBoundsTaylorNorm (mulIdeal s₁ e) I₀ w := (modelBoundsTaylorNorm_congr_of_isModelCenter_iff c12).1 eq₀.2
  have t7 : A.ModelBoundsTaylorNorm I₀ (mulIdeal s₁ e) w := ((C.see.ops A I₀ s₁ e h₀.1 h₁.1 he.1 w hwA).1).2 ⟨eq₀.1, se⟩
  exact ⟨C.see.trans A I _ I₀ hI h₂ h₀ w hwA t3 t6, C.see.trans A I₀ _ I h₀ h₂ hI w hwA t7 t5⟩

end Desingularization.SemistableReduction.Cubes.ModelTaylorBounds

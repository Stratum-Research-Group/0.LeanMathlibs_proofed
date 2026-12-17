import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.ModelControlsIdealNear
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IdealControl
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isEquivalentAt_of_seeEachOther (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) (LF : LocalizationProperties k) {A : LocalizedFrame k} {I₀ s₁ e I I' : IdealSheaf k A.K} {d : ℕ}
    (h₀ : A.IsStable I₀) (h₁ : A.IsStable s₁) (he : A.IsStable e) (hI : A.IsStable I) {F' : TorusVarietyWithBoundary k A.K A.j} {c' : PresentationChain F' F'.X}
    (hl : IsLocalization A.F F' A.c c' (mulIdeal s₁ e)) (pp : BoundaryIdealPrincipal F') (hI' : c'.IsStableIdeal F'.X I')
    (hext : ∀ w ∈ F'.tube F'.X, A.idealNorm I w = A.idealNorm (mulIdeal s₁ e) w ^ d * idealNorm F'.X I' w ∧
      ∀ R, IsCenterOnBlowup F' I' w R ↔ IsCenterOnBlowup A.F I w R)
    {w : A.Point} (hw : w ∈ F'.normalizedTube) {R : Subalgebra k A.K} (c₂ : IsCenterOnBlowup A.F (mulIdeal s₁ e) w R) (c₁ : IsCenterOnBlowup A.F s₁ w R)
    (g : IsLogRegular A.boundaryIdeal R) (hR : R ∈ F'.X) (eq₀ : A.IsEquivalentAt I₀ s₁ w) (se : A.IsDominatedAt I₀ e w)
    (peq : SeeEachOther F' I' (fun R => (R : Set A.K)) w) : A.IsEquivalentAt I I₀ w := by
  obtain ⟨-, lf2, lf3, -, -, lf6, -⟩ := LF A _ F' c' hl
  have h₂ := ((C.see.st A).2.2 s₁ e h₁ he).1
  have hw' := hw
  rw [lf3] at hw
  have hwT := hw.2
  have hwA : w ∈ A.F.tube A.space := hw.1.1
  let B : LocalizedFrame k := ⟨A.K, A.j, F', c', pp⟩
  have cOne : ∀ R', IsCenterOnBlowup F' (fun R => (R : Set A.K)) w R' ↔ IsCenterOnBlowup A.F (mulIdeal s₁ e) w R' :=
    isCenterOnModel_congr_of_isCenterOnModel C (isAdmissibleIdeal_top (F := F')) hwT h₂.1 hwA (isCenterOnModel_one_of_hasCenter L hR c₂.2) c₂
  have gd2 : IsLogRegularAtCenter A.F (mulIdeal s₁ e) w := ⟨R, c₂, g⟩
  have s22 : A.IsDominatedAt (mulIdeal s₁ e) (mulIdeal s₁ e) w :=
    ((C.see.ops A _ _ _ h₂.1 h₂.1 h₂.1 w hwA).2.2.2.2.2 gd2).1
  have q2 := lf6 _ h₂.1
  have qI := lf6 _ hI.1
  have t1 : ModelControlsIdealAt F' (fun R => (R : Set A.K)) (pullback A.space (mulIdeal s₁ e)) w :=
    (modelControlsIdealAt_iff_isDominatedAt_of_isLocalization L LF hl hwT cOne h₂.1).2 s22
  have sB := C.see.st B
  have t2 : ModelControlsIdealAt F' I' (pullback A.space (mulIdeal s₁ e)) w :=
    C.see.trans B I' B.oneIdeal (pullback A.space (mulIdeal s₁ e)) hI' sB.1 (q2.2.1 h₂) w hwT peq.1 t1
  have t3 : A.IsDominatedAt I (mulIdeal s₁ e) w := (modelControlsIdealAt_iff_isDominatedAt_of_isLocalization L LF hl hwT (hext w hwT).2 h₂.1).1 t2
  have gdB : IsLogRegularAtCenter F' (fun R => (R : Set A.K)) w :=
    (C.see.ops B B.oneIdeal (pullback A.space (mulIdeal s₁ e)) (pullback A.space (mulIdeal s₁ e)) (isAdmissibleIdeal_top (F := F')) q2.1 q2.1 w
      hwT).2.2.2.2.1 t1
  obtain ⟨η, hη, hg⟩ := C.see.gauss B B.oneIdeal (isAdmissibleIdeal_top (F := F')) w hw' gdB
  have ηT : η ∈ F'.tube F'.X := by
    have : η ∈ F'.normalizedTube := hη
    rw [lf3] at this
    exact this.2
  have n1 : idealNorm F'.X (pullback A.space (mulIdeal s₁ e)) η = idealNorm F'.X (pullback A.space (mulIdeal s₁ e)) w :=
    (hg _ q2.1).1 t1
  have n2 : idealNorm F'.X I' η = idealNorm F'.X I' w := (hg I' hI'.1).1 peq.2
  have t4 : ModelControlsIdealAt F' (fun R => (R : Set A.K)) (pullback A.space I) w := by
    refine (hg _ qI.1).2 ?_
    show idealNorm F'.X (pullback A.space I) η = idealNorm F'.X (pullback A.space I) w
    rw [(qI.2.2 η ηT).1, (qI.2.2 w hwT).1, (hext η ηT).1, (hext w hwT).1, n2, ← (q2.2.2 η ηT).1,
      ← (q2.2.2 w hwT).1, n1]
  have t5 : A.IsDominatedAt (mulIdeal s₁ e) I w := (modelControlsIdealAt_iff_isDominatedAt_of_isLocalization L LF hl hwT cOne hI.1).1 t4
  have c12 : ∀ R', IsCenterOnBlowup A.F s₁ w R' ↔ IsCenterOnBlowup A.F (mulIdeal s₁ e) w R' := isCenterOnModel_congr_of_isCenterOnModel C h₁.1 hwA h₂.1 hwA c₁ c₂
  have t6 : A.IsDominatedAt (mulIdeal s₁ e) I₀ w := (modelControlsIdealAt_congr c12).1 eq₀.2
  have t7 : A.IsDominatedAt I₀ (mulIdeal s₁ e) w := ((C.see.ops A I₀ s₁ e h₀.1 h₁.1 he.1 w hwA).1).2 ⟨eq₀.1, se⟩
  exact ⟨C.see.trans A I _ I₀ hI h₂ h₀ w hwA t3 t6, C.see.trans A I₀ _ I h₀ h₂ hI w hwA t7 t5⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IdealControl

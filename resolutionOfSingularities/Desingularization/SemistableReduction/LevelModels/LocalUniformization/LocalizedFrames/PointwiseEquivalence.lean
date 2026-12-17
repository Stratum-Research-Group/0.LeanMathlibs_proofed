import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.NormalizedTubeNeighborhood
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ModelBoundsIdeal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem equivalentAt_of_pointwiseEquivalent (L : AlgebraicLemmas vk) (C : LogTaylorCalculus vk) (LF : LocalizationProperties vk) {A : LocalizedFrame vk} {I₀ s₁ e I I' : IdealSheaf vk A.K} {d : ℕ}
    (h₀ : A.IsStableIdeal I₀) (h₁ : A.IsStableIdeal s₁) (he : A.IsStableIdeal e) (hI : A.IsStableIdeal I) {F' : EquivariantVarietyWithBoundary vk A.K A.j} {c' : PresentationChain F' F'.X}
    (hl : IsLocalization A.F F' A.c c' (idealMul s₁ e)) (pp : BoundaryIdealIsPrincipal F') (hI' : c'.IsStableIdeal F'.X I')
    (hext : ∀ w ∈ F'.tube F'.X, A.idealNorm I w = A.idealNorm (idealMul s₁ e) w ^ d * idealNorm F'.X I' w ∧
      ∀ R, IsCenterOnModel F' I' w R ↔ IsCenterOnModel A.F I w R)
    {w : A.Point} (hw : w ∈ F'.normalizedTube) {R : Subalgebra vk.integer A.K} (c₂ : IsCenterOnModel A.F (idealMul s₁ e) w R) (c₁ : IsCenterOnModel A.F s₁ w R)
    (g : HasLogCoordinates A.boundaryIdeal R) (hR : R ∈ F'.X) (eq₀ : A.EquivalentAt I₀ s₁ w) (se : A.BoundsIdealAt I₀ e w)
    (peq : PointwiseEquivalent F' I' (fun R => (R : Set A.K)) w) : A.EquivalentAt I I₀ w := by
  obtain ⟨-, lf2, lf3, -, -, lf6, -⟩ := LF A _ F' c' hl
  have h₂ := ((C.see.st A).2.2 s₁ e h₁ he).1
  have hw' := hw
  rw [lf3] at hw
  have hwT := hw.2
  have hwA : w ∈ A.F.tube A.variety := hw.1.1
  let B : LocalizedFrame vk := ⟨A.K, A.j, F', c', pp⟩
  have cOne : ∀ R', IsCenterOnModel F' (fun R => (R : Set A.K)) w R' ↔ IsCenterOnModel A.F (idealMul s₁ e) w R' :=
    isCenterOnModel_iff_of_mem_tube C (isAdmissibleIdeal_top (F := F')) hwT h₂.1 hwA (isCenterOnModel_one_of_hasCenter L hR c₂.2) c₂
  have gd2 : HasLogCoordinatesAtCenter A.F (idealMul s₁ e) w := ⟨R, c₂, g⟩
  have s22 : A.BoundsIdealAt (idealMul s₁ e) (idealMul s₁ e) w :=
    ((C.see.ops A _ _ _ h₂.1 h₂.1 h₂.1 w hwA).2.2.2.2.2 gd2).1
  have q2 := lf6 _ h₂.1
  have qI := lf6 _ hI.1
  have t1 : ModelBoundsIdealAt F' (fun R => (R : Set A.K)) (pullback A.variety (idealMul s₁ e)) w :=
    (modelBoundsIdealAt_pullback_iff_boundsIdealAt L LF hl hwT cOne h₂.1).2 s22
  have sB := C.see.st B
  have t2 : ModelBoundsIdealAt F' I' (pullback A.variety (idealMul s₁ e)) w :=
    C.see.trans B I' B.unitIdeal (pullback A.variety (idealMul s₁ e)) hI' sB.1 (q2.2.1 h₂) w hwT peq.1 t1
  have t3 : A.BoundsIdealAt I (idealMul s₁ e) w := (modelBoundsIdealAt_pullback_iff_boundsIdealAt L LF hl hwT (hext w hwT).2 h₂.1).1 t2
  have gdB : HasLogCoordinatesAtCenter F' (fun R => (R : Set A.K)) w :=
    (C.see.ops B B.unitIdeal (pullback A.variety (idealMul s₁ e)) (pullback A.variety (idealMul s₁ e)) (isAdmissibleIdeal_top (F := F')) q2.1 q2.1 w
      hwT).2.2.2.2.1 t1
  obtain ⟨η, hη, hg⟩ := C.see.gauss B B.unitIdeal (isAdmissibleIdeal_top (F := F')) w hw' gdB
  have ηT : η ∈ F'.tube F'.X := by
    have : η ∈ F'.normalizedTube := hη
    rw [lf3] at this
    exact this.2
  have n1 : idealNorm F'.X (pullback A.variety (idealMul s₁ e)) η = idealNorm F'.X (pullback A.variety (idealMul s₁ e)) w :=
    (hg _ q2.1).1 t1
  have n2 : idealNorm F'.X I' η = idealNorm F'.X I' w := (hg I' hI'.1).1 peq.2
  have t4 : ModelBoundsIdealAt F' (fun R => (R : Set A.K)) (pullback A.variety I) w := by
    refine (hg _ qI.1).2 ?_
    show idealNorm F'.X (pullback A.variety I) η = idealNorm F'.X (pullback A.variety I) w
    rw [(qI.2.2 η ηT).1, (qI.2.2 w hwT).1, (hext η ηT).1, (hext w hwT).1, n2, ← (q2.2.2 η ηT).1,
      ← (q2.2.2 w hwT).1, n1]
  have t5 : A.BoundsIdealAt (idealMul s₁ e) I w := (modelBoundsIdealAt_pullback_iff_boundsIdealAt L LF hl hwT cOne hI.1).1 t4
  have c12 : ∀ R', IsCenterOnModel A.F s₁ w R' ↔ IsCenterOnModel A.F (idealMul s₁ e) w R' := isCenterOnModel_iff_of_mem_tube C h₁.1 hwA h₂.1 hwA c₁ c₂
  have t6 : A.BoundsIdealAt (idealMul s₁ e) I₀ w := (modelBoundsIdealAt_congr c12).1 eq₀.2
  have t7 : A.BoundsIdealAt I₀ (idealMul s₁ e) w := ((C.see.ops A I₀ s₁ e h₀.1 h₁.1 he.1 w hwA).1).2 ⟨eq₀.1, se⟩
  exact ⟨C.see.trans A I _ I₀ hI h₂ h₀ w hwA t3 t6, C.see.trans A I₀ _ I h₀ h₂ hI w hwA t7 t5⟩

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ModelBoundsIdeal

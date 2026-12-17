import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.StableIdealDescent
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.PointwiseEquivalence
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ModelBoundsIdeal
universe u
variable {k : Type u} [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem stableIdealDescendsFromModel_of_localizationProperties (L : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.AlgebraicLemmas vk) (C : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogTaylorCalculus vk) (LF : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizationProperties vk) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.StableIdealDescendsFromModel vk := by
  intro A J F' c' hl hX I' hI'
  obtain ⟨lf1, -, lf3, lf4, -, lf6, lf7⟩ := LF A J F' c' hl
  obtain ⟨I, d, hI, hext⟩ := lf7 I' hI'
  have h₂ : A.IsStableIdeal J := hl.st
  have mod : A.F.IsAdmissibleBlowup (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety J) := ⟨J, h₂.1, rfl⟩
  have htube : A.F.tube (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety J) = A.F.tube A.F.X := (L.model.var mod).2.2.2.2.1
  have pp : Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.BoundaryIdealIsPrincipal F' := by
    intro R hR
    obtain ⟨R₀, hR₀, hd⟩ := (L.normalizedBlowup_properties.var A.F.var h₂.1.1).2.1.1 R (hl.op.1 hR)
    obtain ⟨g, hg⟩ := A.pp R₀ hR₀
    have hRl : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R := by
      obtain ⟨A₀, -, hA₀, -⟩ := L.var.pt F'.var hR
      exact (L.base.spec_iff.1 hA₀).1
    refine ⟨g, ?_⟩
    rw [hl.π_eq R hR, L.idls.pull_at A.F.var hR₀ hRl hd, hg]
    show ((Submodule.span R ((Submodule.span R₀ {g} : Submodule R₀ A.K) : Set A.K) : Submodule R A.K) : Set A.K) = (Submodule.span R {g} : Submodule R A.K)
    congr 1
    apply le_antisymm
    · refine Submodule.span_le.2 fun x hx => ?_
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
      exact Submodule.mem_span_singleton.2 ⟨⟨a, hd.1 a.2⟩, rfl⟩
    · exact Submodule.span_mono (Set.singleton_subset_iff.2 (Submodule.mem_span_singleton_self g))
  refine ⟨I, hI, fun w hwL => ?_⟩
  have hwA : w ∈ A.F.tube A.variety := hwL.1
  have hwT : w ∈ F'.tube F'.X := by rw [lf1, hX, htube]; exact hwA
  have hw' : w ∈ F'.normalizedTube := by rw [lf3]; exact ⟨hwL, hwT⟩
  refine ⟨(hext w hwT).2, fun peq => ?_⟩
  obtain ⟨R, hRm, hRc⟩ := (L.model.centre mod hwA).exists
  have c₂ : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsCenterOnModel A.F J w R := ⟨hRm, hRc⟩
  have hR : R ∈ F'.X := by rw [hX]; exact hRm
  let B : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame vk := ⟨A.K, A.j, F', c', pp⟩
  have cOne : ∀ R', Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsCenterOnModel F' (fun R => (R : Set A.K)) w R' ↔ Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsCenterOnModel A.F J w R' :=
    Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ModelBoundsIdeal.isCenterOnModel_iff_of_mem_tube C (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.isAdmissibleIdeal_top (F := F')) hwT h₂.1 hwA (Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ModelBoundsIdeal.isCenterOnModel_one_of_hasCenter L hR c₂.2) c₂
  have q2 := lf6 _ h₂.1
  have qI := lf6 _ hI.1
  have sB := C.see.st B
  have gdB : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.HasLogCoordinatesAtCenter F' (fun R => (R : Set A.K)) w :=
    (C.see.ops B B.unitIdeal I' I' (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.isAdmissibleIdeal_top (F := F')) hI'.1 hI'.1 w hwT).2.2.2.2.1 peq.2
  have gd2 : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.HasLogCoordinatesAtCenter A.F J w := by
    obtain ⟨R', hc', hg'⟩ := gdB
    have hcA := (cOne R').1 hc'
    refine ⟨R', hcA, ?_⟩
    have e1 := (lf4 R' (L.valuation_point.cen_loc hcA.2) ⟨R', by rw [hX]; exact hcA.1, le_rfl, subset_rfl⟩).1
    unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates at hg' ⊢
    rw [e1] at hg'
    exact hg'
  have s22 : A.BoundsIdealAt J J w := ((C.see.ops A _ _ _ h₂.1 h₂.1 h₂.1 w hwA).2.2.2.2.2 gd2).1
  have t1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.ModelBoundsIdealAt F' (fun R => (R : Set A.K)) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.variety J) w := (Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ModelBoundsIdeal.modelBoundsIdealAt_pullback_iff_boundsIdealAt L LF hl hwT cOne h₂.1).2 s22
  have t2 : Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.ModelBoundsIdealAt F' I' (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.variety J) w := C.see.trans B I' B.unitIdeal (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.variety J) hI' sB.1 (q2.2.1 h₂) w hwT peq.1 t1
  have t3 : A.BoundsIdealAt I J w := (Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ModelBoundsIdeal.modelBoundsIdealAt_pullback_iff_boundsIdealAt L LF hl hwT (hext w hwT).2 h₂.1).1 t2
  obtain ⟨η, hη, hg⟩ := C.see.gauss B B.unitIdeal (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.isAdmissibleIdeal_top (F := F')) w hw' gdB
  have ηT : η ∈ F'.tube F'.X := by
    have : η ∈ F'.normalizedTube := hη
    rw [lf3] at this
    exact this.2
  have n1 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealNorm F'.X (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.variety J) η = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealNorm F'.X (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.variety J) w := (hg _ q2.1).1 t1
  have n2 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealNorm F'.X I' η = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealNorm F'.X I' w := (hg I' hI'.1).1 peq.2
  have t4 : Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.ModelBoundsIdealAt F' (fun R => (R : Set A.K)) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.variety I) w := by
    refine (hg _ qI.1).2 ?_
    show Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealNorm F'.X (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.variety I) η = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealNorm F'.X (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.variety I) w
    rw [(qI.2.2 η ηT).1, (qI.2.2 w hwT).1, (hext η ηT).1, (hext w hwT).1, n2, ← (q2.2.2 η ηT).1,
      ← (q2.2.2 w hwT).1, n1]
  have t5 : A.BoundsIdealAt J I w := (Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ModelBoundsIdeal.modelBoundsIdealAt_pullback_iff_boundsIdealAt L LF hl hwT cOne hI.1).1 t4
  exact ⟨t3, t5⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

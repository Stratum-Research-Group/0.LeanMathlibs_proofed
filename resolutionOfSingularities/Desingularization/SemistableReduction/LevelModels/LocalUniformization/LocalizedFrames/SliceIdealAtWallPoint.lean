import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.PointwisePrincipalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

namespace ExistsSliceIdealAtWallPoint

theorem hasLogCoordinatesAtCenter_of_boundsIdealAt (C : LogTaylorCalculus vk) {A : LocalizedFrame vk} {s a : IdealSheaf vk A.K} {w : A.Point} (hs : A.IsStableIdeal s) (ha : A.IsStableIdeal a)
    (hw : w ∈ A.F.tube A.variety) (h : A.BoundsIdealAt s a w) : HasLogCoordinatesAtCenter A.F s w :=
  (C.see.ops A s a a hs.1 ha.1 ha.1 w hw).2.2.2.2.1 h

theorem equivalentAt_symm {A : LocalizedFrame vk} {s t : IdealSheaf vk A.K} {w : A.Point} (h : A.EquivalentAt s t w) : A.EquivalentAt t s w := ⟨h.2, h.1⟩

theorem equivalentAt_trans (C : LogTaylorCalculus vk) {A : LocalizedFrame vk} {r s t : IdealSheaf vk A.K} {w : A.Point} (hr : A.IsStableIdeal r) (hs : A.IsStableIdeal s)
    (ht : A.IsStableIdeal t) (hw : w ∈ A.F.tube A.variety) (h1 : A.EquivalentAt r s w) (h2 : A.EquivalentAt s t w) : A.EquivalentAt r t w :=
  ⟨C.see.trans A r s t hr hs ht w hw h1.1 h2.1, C.see.trans A t s r ht hs hr w hw h2.2 h1.2⟩

end ExistsSliceIdealAtWallPoint

open Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsSliceIdealAtWallPoint in
theorem existsSliceIdealAtWallPoint_of_existsSimultaneousSlices (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) (h2 : ExistsSimultaneousSlices vk) : ExistsSliceIdealAtWallPoint vk := by
  intro A B i μ N M a b s₁ s₂ Ξ hc hM ha hb hs₁ hs₂ hΞ
  have pst : ∀ J, A.IsStableIdeal J → B.IsStableIdeal (pullbackIdeal i A.variety J) := (Fm.cube_properties A B i Unit _ _ hc).2.2.2.1
  obtain ⟨r₀, r, h0, hl⟩ := h2 A B i μ N M 2 a b Ξ (fun _ => a) (fun _ => b)
    ![pullbackIdeal i A.variety s₁, pullbackIdeal i A.variety s₂] hc hM ha hb hΞ
    (fun l => ⟨ha, hb, by fin_cases l <;> simp [pst _ hs₁, pst _ hs₂]⟩)
  refine ⟨r₀, h0.1, fun u w hW => ⟨?_, ?_⟩⟩
  · intro J hJ hsee
    have hu := hW.1.1
    have hw := hW.1.2.1
    have hres := hW.1.2.2.1
    obtain ⟨hra, -, hrΞ, -⟩ := h0.2 u w hW
    have : B.BoundsIdealAt (pullbackIdeal i A.variety r₀) (pullbackIdeal i A.variety J) u :=
      C.see.trans B _ _ _ (pst _ h0.1) hΞ (pst _ hJ) u hu hrΞ hsee
    exact (C.see.up A B i Unit _ _ hc r₀ J h0.1.1 hJ.1 u hu w hres (hasLogCoordinatesAtCenter_of_boundsIdealAt C h0.1 ha hw hra)).1 this
  · have hu := hW.1.1
    have hw := hW.1.2.1
    have hres := hW.1.2.2.1
    have key : ∀ (l : Fin 2) (s : IdealSheaf vk A.K), A.IsStableIdeal s →
        (![pullbackIdeal i A.variety s₁, pullbackIdeal i A.variety s₂] : Fin 2 → IdealSheaf vk B.K) l = pullbackIdeal i A.variety s →
        HasLogCoordinatesAtCenter A.F s w → B.EquivalentAt Ξ (pullbackIdeal i A.variety s) u → A.EquivalentAt r₀ s w := by
      intro l s hs hX hgd heq
      have hWl : WallDetectedByIdeal A B i μ M a b ((![pullbackIdeal i A.variety s₁, pullbackIdeal i A.variety s₂] : Fin 2 → IdealSheaf vk B.K) l) u w := by
        rw [hX]
        exact ⟨hW.1, C.see.trans B _ _ _ (pst _ hs) hΞ (pst _ ha) u hu heq.2 hW.2.1,
          C.see.trans B _ _ _ (pst _ hs) hΞ (pst _ hb) u hu heq.2 hW.2.2⟩
      have hE : B.EquivalentAt ((![pullbackIdeal i A.variety s₁, pullbackIdeal i A.variety s₂] : Fin 2 → IdealSheaf vk B.K) l) Ξ u := by
        rw [hX]; exact equivalentAt_symm heq
      have hrl : A.EquivalentAt (r l) r₀ w := (hl l).2 u w hW hWl hE
      have hSl := (hl l).1
      obtain ⟨hra, -, hrs, hsr⟩ := hSl.2 u w hWl
      rw [hX] at hrs hsr
      have hsr' := hsr (Or.inr ⟨s, hs, rfl, hgd⟩)
      have e1 : A.BoundsIdealAt (r l) s w :=
        (C.see.up A B i Unit _ _ hc (r l) s hSl.1.1 hs.1 u hu w hres (hasLogCoordinatesAtCenter_of_boundsIdealAt C hSl.1 ha hw hra)).1 hrs
      have e2 : A.BoundsIdealAt s (r l) w :=
        (C.see.up A B i Unit _ _ hc s (r l) hs.1 hSl.1.1 u hu w hres hgd).1 hsr'
      exact equivalentAt_trans C h0.1 hSl.1 hs hw (equivalentAt_symm hrl) ⟨e1, e2⟩
    rintro s (rfl | rfl) hgd heq
    · exact key 0 _ hs₁ rfl hgd heq
    · exact key 1 _ hs₂ rfl hgd heq

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers

import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RadiusFunction
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

namespace ExistsSliceAtWallPoint

theorem isLogRegularAtCenter_of_isDominatedAt (C : OrderCalculus k) {A : LocalizedFrame k} {s a : IdealSheaf k A.K} {w : A.Point} (hs : A.IsStable s) (ha : A.IsStable a)
    (hw : w ∈ A.F.tube A.space) (h : A.IsDominatedAt s a w) : IsLogRegularAtCenter A.F s w :=
  (C.see.ops A s a a hs.1 ha.1 ha.1 w hw).2.2.2.2.1 h

theorem isEquivalentAt_symm {A : LocalizedFrame k} {s t : IdealSheaf k A.K} {w : A.Point} (h : A.IsEquivalentAt s t w) : A.IsEquivalentAt t s w :=
  ⟨h.2, h.1⟩

theorem isEquivalentAt_trans (C : OrderCalculus k) {A : LocalizedFrame k} {r s t : IdealSheaf k A.K} {w : A.Point} (hr : A.IsStable r) (hs : A.IsStable s)
    (ht : A.IsStable t) (hw : w ∈ A.F.tube A.space) (h1 : A.IsEquivalentAt r s w) (h2 : A.IsEquivalentAt s t w) : A.IsEquivalentAt r t w :=
  ⟨C.see.trans A r s t hr hs ht w hw h1.1 h2.1, C.see.trans A t s r ht hs hr w hw h2.2 h1.2⟩

end ExistsSliceAtWallPoint

open Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsSliceAtWallPoint in
theorem existsSliceAtWallPoint_of_existsSimultaneousSlices (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (h2 : ExistsSimultaneousSlices k) : ExistsSliceAtWallPoint k := by
  intro A B i μ N M a b s₁ s₂ Ξ hc hM ha hb hs₁ hs₂ hΞ
  have pst : ∀ J, A.IsStable J → B.IsStable (pullbackIdeal i A.space J) := (Fm.cubeProperties A B i Unit _ _ hc).2.2.2.1
  obtain ⟨r₀, r, h0, hl⟩ := h2 A B i μ N M 2 a b Ξ (fun _ => a) (fun _ => b)
    ![pullbackIdeal i A.space s₁, pullbackIdeal i A.space s₂] hc hM ha hb hΞ
    (fun l => ⟨ha, hb, by fin_cases l <;> simp [pst _ hs₁, pst _ hs₂]⟩)
  refine ⟨r₀, h0.1, fun u w hW => ⟨?_, ?_⟩⟩
  · intro J hJ hsee
    have hu := hW.1.1
    have hw := hW.1.2.1
    have hres := hW.1.2.2.1
    obtain ⟨hra, -, hrΞ, -⟩ := h0.2 u w hW
    have hB : B.IsDominatedAt (pullbackIdeal i A.space r₀) (pullbackIdeal i A.space J) u :=
      C.see.trans B _ _ _ (pst _ h0.1) hΞ (pst _ hJ) u hu hrΞ hsee
    exact (C.see.up A B i Unit _ _ hc r₀ J h0.1.1 hJ.1 u hu w hres
      (isLogRegularAtCenter_of_isDominatedAt C h0.1 ha hw hra)).1 hB
  · have hu := hW.1.1
    have hw := hW.1.2.1
    have hres := hW.1.2.2.1
    have key : ∀ (l : Fin 2) (s : IdealSheaf k A.K), A.IsStable s →
        (![pullbackIdeal i A.space s₁, pullbackIdeal i A.space s₂] : Fin 2 → IdealSheaf k B.K) l = pullbackIdeal i A.space s →
        IsLogRegularAtCenter A.F s w → B.IsEquivalentAt Ξ (pullbackIdeal i A.space s) u → A.IsEquivalentAt r₀ s w := by
      intro l s hs hX hgd heq
      have hWl : IsWallSeen A B i μ M a b
          ((![pullbackIdeal i A.space s₁, pullbackIdeal i A.space s₂] : Fin 2 → IdealSheaf k B.K) l) u w := by
        rw [hX]
        exact ⟨hW.1, C.see.trans B _ _ _ (pst _ hs) hΞ (pst _ ha) u hu heq.2 hW.2.1,
          C.see.trans B _ _ _ (pst _ hs) hΞ (pst _ hb) u hu heq.2 hW.2.2⟩
      have hE : B.IsEquivalentAt ((![pullbackIdeal i A.space s₁, pullbackIdeal i A.space s₂] : Fin 2 → IdealSheaf k B.K) l) Ξ u := by
        rw [hX]; exact isEquivalentAt_symm heq
      have hrl : A.IsEquivalentAt (r l) r₀ w := (hl l).2 u w hW hWl hE
      have hSl := (hl l).1
      obtain ⟨hra, -, hrs, hsr⟩ := hSl.2 u w hWl
      rw [hX] at hrs hsr
      have hsr' := hsr (Or.inr ⟨s, hs, rfl, hgd⟩)
      have e1 : A.IsDominatedAt (r l) s w :=
        (C.see.up A B i Unit _ _ hc (r l) s hSl.1.1 hs.1 u hu w hres
          (isLogRegularAtCenter_of_isDominatedAt C hSl.1 ha hw hra)).1 hrs
      have e2 : A.IsDominatedAt s (r l) w :=
        (C.see.up A B i Unit _ _ hc s (r l) hs.1 hSl.1.1 u hu w hres hgd).1 hsr'
      exact isEquivalentAt_trans C h0.1 hSl.1 hs hw (isEquivalentAt_symm hrl) ⟨e1, e2⟩
    rintro s (rfl | rfl) hgd heq
    · exact key 0 _ hs₁ rfl hgd heq
    · exact key 1 _ hs₂ rfl hgd heq

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

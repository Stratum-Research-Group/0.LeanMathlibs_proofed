import Desingularization.SemistableReduction.LocalDominatingModels.SlicingBound
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.PointwiseOrderReduction
open scoped BigOperators
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

namespace ExistsSliceAtWallPoint

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSliceAtWallPoint.isGoodAtCenter_of_modelBoundsTaylorNorm (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) {A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {s a : Desingularization.LogRegularModels.IdealSheaf k A.K} {w : A.Point} (hs : A.IsStable s) (ha : A.IsStable a)
    (hw : w ∈ A.F.tube A.space) (h : A.ModelBoundsTaylorNorm s a w) : IsLogRegularAtCenterOnBlowup A.F s w :=
  (C.see.ops A s a a hs.1 ha.1 ha.1 w hw).2.2.2.2.1 h

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSliceAtWallPoint.boundsMutually_symm {A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {s t : Desingularization.LogRegularModels.IdealSheaf k A.K} {w : A.Point} (h : A.BoundsMutually s t w) : A.BoundsMutually t s w :=
  ⟨h.2, h.1⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSliceAtWallPoint.boundsMutually_trans (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) {A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {r s t : Desingularization.LogRegularModels.IdealSheaf k A.K} {w : A.Point} (hr : A.IsStable r) (hs : A.IsStable s)
    (ht : A.IsStable t) (hw : w ∈ A.F.tube A.space) (h1 : A.BoundsMutually r s w) (h2 : A.BoundsMutually s t w) : A.BoundsMutually r t w :=
  ⟨C.see.trans A r s t hr hs ht w hw h1.1 h2.1, C.see.trans A t s r ht hs hr w hw h2.2 h1.2⟩

end ExistsSliceAtWallPoint

open Desingularization.SemistableReduction.Cubes.ExistsSliceAtWallPoint in
theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.slicingBound_of_slicing (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (h2 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices k) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSliceAtWallPoint k := by
  intro A B i μ N M a b s₁ s₂ Ξ hc hM ha hb hs₁ hs₂ hΞ
  have pst : ∀ J, A.IsStable J → B.IsStable (pullAlong i A.space J) := (Fm.cubeProperties A B i Unit _ _ hc).2.2.2.1
  obtain ⟨r₀, r, h0, hl⟩ := h2 A B i μ N M 2 a b Ξ (fun _ => a) (fun _ => b)
    ![pullAlong i A.space s₁, pullAlong i A.space s₂] hc hM ha hb hΞ
    (fun l => ⟨ha, hb, by fin_cases l <;> simp [pst _ hs₁, pst _ hs₂]⟩)
  refine ⟨r₀, h0.1, fun u w hW => ⟨?_, ?_⟩⟩
  · intro J hJ hsee
    have hu := hW.1.1
    have hw := hW.1.2.1
    have hres := hW.1.2.2.1
    obtain ⟨hra, -, hrΞ, -⟩ := h0.2 u w hW
    have hB : B.ModelBoundsTaylorNorm (pullAlong i A.space r₀) (pullAlong i A.space J) u :=
      C.see.trans B _ _ _ (pst _ h0.1) hΞ (pst _ hJ) u hu hrΞ hsee
    exact (C.see.up A B i Unit _ _ hc r₀ J h0.1.1 hJ.1 u hu w hres
      (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSliceAtWallPoint.isGoodAtCenter_of_modelBoundsTaylorNorm C h0.1 ha hw hra)).1 hB
  · have hu := hW.1.1
    have hw := hW.1.2.1
    have hres := hW.1.2.2.1
    have key : ∀ (l : Fin 2) (s : Desingularization.LogRegularModels.IdealSheaf k A.K), A.IsStable s →
        (![pullAlong i A.space s₁, pullAlong i A.space s₂] : Fin 2 → Desingularization.LogRegularModels.IdealSheaf k B.K) l = pullAlong i A.space s →
        IsLogRegularAtCenterOnBlowup A.F s w → B.BoundsMutually Ξ (pullAlong i A.space s) u → A.BoundsMutually r₀ s w := by
      intro l s hs hX hgd heq
      have hWl : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOverWallDominatingIdeals A B i μ M a b
          ((![pullAlong i A.space s₁, pullAlong i A.space s₂] : Fin 2 → Desingularization.LogRegularModels.IdealSheaf k B.K) l) u w := by
        rw [hX]
        exact ⟨hW.1, C.see.trans B _ _ _ (pst _ hs) hΞ (pst _ ha) u hu heq.2 hW.2.1,
          C.see.trans B _ _ _ (pst _ hs) hΞ (pst _ hb) u hu heq.2 hW.2.2⟩
      have hE : B.BoundsMutually ((![pullAlong i A.space s₁, pullAlong i A.space s₂] : Fin 2 → Desingularization.LogRegularModels.IdealSheaf k B.K) l) Ξ u := by
        rw [hX]; exact _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSliceAtWallPoint.boundsMutually_symm heq
      have hrl : A.BoundsMutually (r l) r₀ w := (hl l).2 u w hW hWl hE
      have hSl := (hl l).1
      obtain ⟨hra, -, hrs, hsr⟩ := hSl.2 u w hWl
      rw [hX] at hrs hsr
      have hsr' := hsr (Or.inr ⟨s, hs, rfl, hgd⟩)
      have e1 : A.ModelBoundsTaylorNorm (r l) s w :=
        (C.see.up A B i Unit _ _ hc (r l) s hSl.1.1 hs.1 u hu w hres
          (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSliceAtWallPoint.isGoodAtCenter_of_modelBoundsTaylorNorm C hSl.1 ha hw hra)).1 hrs
      have e2 : A.ModelBoundsTaylorNorm s (r l) w :=
        (C.see.up A B i Unit _ _ hc s (r l) hs.1 hSl.1.1 u hu w hres hgd).1 hsr'
      exact _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSliceAtWallPoint.boundsMutually_trans C h0.1 hSl.1 hs hw (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSliceAtWallPoint.boundsMutually_symm hrl) ⟨e1, e2⟩
    rintro s (rfl | rfl) hgd heq
    · exact key 0 _ hs₁ rfl hgd heq
    · exact key 1 _ hs₂ rfl hgd heq

end Desingularization.SemistableReduction.Cubes

import Foliation.AllRanks.Global.Stages.ChartTransformsJoin
import Foliation.AllRanks.Global.Stages.UnitRootTransforms

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

namespace Foliation.AllRanks.Global.Stages

open Resolution Polynomial

theorem isUnit_of_isRootAdjoinTransform {T T1 : Type u} [CommRing T] [IsLocalRing T] [CommRing T1] (ι : T →+* T1) {n0 : ℕ}
    {v : List ℚ} {w N : ℕ} {D : PointedDatum.{u, u} T} {y : T1} {D1 : PointedDatum.{u, u} T1} (hw : 1 ≤ w) (hN : 1 ≤ N)
    (ht : IsRootAdjoinTransform ι n0 v w N D y D1) : IsUnit y := by
  obtain ⟨-, h, Dh, -, -, -, F, hF, D1o, ε, hr, -, -, -, -, hs⟩ := ht
  have hn : 1 ≤ w * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  rw [← hs]
  exact ((Foliation.AllRanks.Global.Stages.isUnit_adjoinedRoot (w * N) F hF hn).map (ε : RootAdjoinedRing (w * N) F →+* D1.M)).map D1.π

theorem baseChangeMoveTransformsJoin : BaseChangeMoveTransformsJoin.{u} := by
  intro T T1 _ _ _ _ _ ι hι n0 v w N hw hN D D' hD hD' hm y y' z hz hyz hy D1 D1' hD1 hD1' ht ht'
  by_cases hyu : IsUnit y
  · have hyu' : IsUnit y' := by rw [hyz]; exact hz.mul hyu
    exact zigzag_trans' (zigzag_pushNode_of_isNodeTransform_unit ι hD hD1 hyu ht)
      (MoveZigzag.head (pushNode_ok ι hD) (Or.inl (isBaseChangeMove_pushNode ι hm)) (zigzag_symm' (zigzag_pushNode_of_isNodeTransform_unit ι hD' hD1' hyu' ht')))
  · rcases ht with ht | ht
    · rcases ht' with ht' | ht'
      · exact moveZigzag_of_chartTransforms_of_baseChangeMove ι n0 v w N D D' hD hD' hm y y' z hz hyz hy D1 D1' hD1 hD1' ht ht'
      · exfalso
        apply hyu
        have hu' := isUnit_of_isRootAdjoinTransform ι hw hN ht'
        rw [hyz] at hu'
        exact isUnit_of_mul_isUnit_right hu'
    · exact absurd (isUnit_of_isRootAdjoinTransform ι hw hN ht) hyu

end Foliation.AllRanks.Global.Stages

end

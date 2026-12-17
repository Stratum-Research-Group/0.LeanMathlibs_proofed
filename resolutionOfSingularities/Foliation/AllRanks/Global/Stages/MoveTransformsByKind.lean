import Foliation.AllRanks.Global.Stages.ZigzagNextAssembly

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Compat.Torification Resolution Polynomial

universe u

def BaseChangeMoveTransformsJoin : Prop :=
  ∀ {T T1 : Type u} [CommRing T] [IsLocalRing T] [CommRing T1] [IsDomain T1] [IsLocalRing T1] (ι : T →+* T1),
    IsLocalHom ι → ∀ (n0 : ℕ) (v : List ℚ) (w N : ℕ), 1 ≤ w → 1 ≤ N →
    ∀ D D' : PointedDatum.{u, u} T, D.IsDatumWithIdealInKer → D'.IsDatumWithIdealInKer → IsBaseChangeMove D D' →
    ∀ (y y' z : T1), IsUnit z → y' = z * y → y ≠ 0 →
    ∀ D1 D1' : PointedDatum.{u, u} T1, D1.IsDatumWithIdealInKer → D1'.IsDatumWithIdealInKer → IsNodeTransform ι n0 v w N D y D1 → IsNodeTransform ι n0 v w N D' y' D1' →
      MoveZigzag D1 D1'

def RestrictionMoveTransformsJoin : Prop :=
  ∀ {T T1 : Type u} [CommRing T] [IsLocalRing T] [CommRing T1] [IsDomain T1] [IsLocalRing T1] (ι : T →+* T1),
    IsLocalHom ι → ∀ (n0 : ℕ) (v : List ℚ) (w N : ℕ), 1 ≤ w → 1 ≤ N →
    ∀ D D' : PointedDatum.{u, u} T, D.IsDatumWithIdealInKer → D'.IsDatumWithIdealInKer → IsRestrictionMove D D' →
    ∀ (y y' z : T1), IsUnit z → y' = z * y → y ≠ 0 →
    ∀ D1 D1' : PointedDatum.{u, u} T1, D1.IsDatumWithIdealInKer → D1'.IsDatumWithIdealInKer → IsNodeTransform ι n0 v w N D y D1 → IsNodeTransform ι n0 v w N D' y' D1' →
      MoveZigzag D1 D1'

section Symm

variable {T : Type u} [CommRing T] [IsLocalRing T]

theorem isMove_symm' {D D' : PointedDatum.{u, u} T} (h : IsMove D D') : IsMove D' D := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

theorem zigzag_symm' {A B : PointedDatum.{u, u} T} (h : MoveZigzag A B) : MoveZigzag B A := by
  induction h with
  | refl D hD => exact MoveZigzag.refl D hD
  | @head D D' D'' hD hm hz ih =>
    exact zigzag_trans' ih (MoveZigzag.head (ok_of_zigzag hz) (isMove_symm' hm) (MoveZigzag.refl D hD))

theorem isBaseChangeMove_refl (D : PointedDatum.{u, u} T) : IsBaseChangeMove D D := by
  refine ⟨RingHom.id _, rfl, 1, by simp, ?_, by simp [Ideal.map_id], rfl, rfl⟩
  intro i f
  simp [Matrix.one_apply]

end Symm

theorem moveTransformsJoin_of_baseChange_restriction (hBC : BaseChangeMoveTransformsJoin.{u}) (hRes : RestrictionMoveTransformsJoin.{u}) : MoveTransformsJoin.{u} := by
  intro T T1 _ _ _ _ _ ι hι n0 v w N hw hN D D' hD hD' hm y y' z hz hyz hy D1 D1' hD1 hD1' ht ht'
  have hy' : y' ≠ 0 := by rw [hyz]; exact mul_ne_zero hz.ne_zero hy
  have hyz' : y = ↑hz.unit⁻¹ * y' := by rw [hyz, ← mul_assoc, hz.val_inv_mul, one_mul]
  rcases hm with (h | h | h | h) | h
  · exact hBC ι hι n0 v w N hw hN D D' hD hD' h y y' z hz hyz hy D1 D1' hD1 hD1' ht ht'
  · exact zigzag_symm' (hBC ι hι n0 v w N hw hN D' D hD' hD h y' y _ (hz.unit⁻¹).isUnit hyz' hy' D1' D1 hD1' hD1 ht' ht)
  · exact hRes ι hι n0 v w N hw hN D D' hD hD' h y y' z hz hyz hy D1 D1' hD1 hD1' ht ht'
  · exact zigzag_symm' (hRes ι hι n0 v w N hw hN D' D hD' hD h y' y _ (hz.unit⁻¹).isUnit hyz' hy' D1' D1 hD1' hD1 ht' ht)
  · subst h
    exact hBC ι hι n0 v w N hw hN D D hD hD (isBaseChangeMove_refl D) y y' z hz hyz hy D1 D1' hD1 hD1' ht ht'

theorem zigzagNextStage_of_pieces_node_baseChange_restriction {k E : Type u} [Field k] [Field E] [Algebra k E] (Good : CoverGoodness k E) (hG : PiecesJoinOverFibreProduct Good)
    (hNd : NodeTransformExists.{u}) (hBC : BaseChangeMoveTransformsJoin.{u}) (hRes : RestrictionMoveTransformsJoin.{u}) : ZigzagNextStage Good :=
  zigzagNextStage_of_pieces_node_moves Good hG hNd (moveTransformsJoin_of_baseChange_restriction hBC hRes)

end Foliation.AllRanks.Global.Stages

end

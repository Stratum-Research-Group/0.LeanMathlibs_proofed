import Foliation.AllRanks.Global.Stages.MoveTransformsByKind

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Compat.Torification Resolution Polynomial

universe u

def NodeTransformExistsOnClass : Prop :=
  ∀ {k E : Type u} [Field k] [Field E] [Algebra k E] {T : Type u} [CommRing T] [IsLocalRing T]
    (B : Subalgebra k E) (Q : Ideal B) [Q.IsPrime], IsNormalDomE B →
    ∀ (ι : T →+* Localization.AtPrime Q), IsLocalHom ι →
    ∀ (n0 : ℕ) (v : List ℚ) (w N : ℕ), 1 ≤ w → 1 ≤ N →
    (∀ (m : ℕ) (v' : List ℚ), EquivInvariantPair (m, v') (n0, v) → HasChartInputCover.{u} v' w N) →
    ∀ D : PointedDatum.{u, u} T, D.IsDatumWithIdealInKer → ∀ u0 : List ℚ, InvariantLexLe u0 v → EquivInvariantPair (D.n, D.Δ.invariantAt D.pointIdeal) (n0, u0) →
    ∀ F ∈ idealOnClass n0 v D N, ι (D.π F) ≠ 0 → (∀ f ∈ idealOnClass n0 v D N, ι (D.π f) ∈ Ideal.span {ι (D.π F)}) →
    ∀ y : Localization.AtPrime Q, y ^ (w * N) = ι (D.π F) →
    ∃ D1 : PointedDatum.{u, u} (Localization.AtPrime Q), D1.IsDatumWithIdealInKer ∧ IsNodeTransform ι n0 v w N D y D1

theorem nodeTransformExists_of_onClass (hN' : NodeTransformExistsOnClass.{u}) : NodeTransformExists.{u} := by
  intro k E _ _ _ T _ _ B Q _ hB ι hι n0 v w N hw hN hcov D hD u0 hu0 he F hF hF0 hgen y hy
  exact hN' B Q hB ι hι n0 v w N hw hN (fun m v' hm => hcov m n0 v' hm) D hD u0 hu0 he F hF hF0 hgen y hy

end Foliation.AllRanks.Global.Stages

end

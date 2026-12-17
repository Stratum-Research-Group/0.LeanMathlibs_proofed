import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.MoveEquivariance
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.OverBaseConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowIdealMoves
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.isOverBase_of_isProperOverBase {p : ℕ} [Fact p.Prime] {sB s : ℕ} {Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {ρ : X.V ⟶ Bs.X.V}
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsProperOverBase Bs X ρ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase Bs X ρ := h.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPointLiesOver_id {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {V : Scheme.{u}}
    (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver (𝟙 V) χ j χ j := by
  refine ⟨rfl, ?_⟩
  have e : (Ideal.quotEquivOfEq (rfl : Ideal.span {j (χ.C.equation p)} = _)).toRingHom = RingHom.id _ :=
    Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl)
  rw [e, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp, Category.comp_id]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.isMoveClosed_id {p : ℕ} [Fact p.Prime] {sB : ℕ} (Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveClosed Bs Bs.X (𝟙 Bs.X.V) := by
  intro O _ _ _ Vp _ _ χ L γ _ j _ χB LB γB jB jB' hχB _ _ hjB' _ _ _
  exact ⟨χB, LB, γB, jB', hχB, hjB', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPointLiesOver_id χB jB'⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.baseOverItselfMoveClosed_of_baseOverItself (p : ℕ) [Fact p.Prime] (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.BaseOverItself.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.BaseOverItselfMoveClosed.{u} p := fun sB Bs =>
  ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.isOverBase_of_isProperOverBase (h sB Bs).1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.isMoveClosed_id Bs, (h sB Bs).2.1, (h sB Bs).2.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.windowIdeal_isBallAndMoveStable (p : ℕ) [Fact p.Prime] (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.MovesRealizedByTilts.{u} p) (hPI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.CenterNormEqOfSamePullback.{u} p)
    (hCI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltIdealNormChartIndependent.{u} p) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowIdealBallStable.{u} p) (s : ℕ) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFunctorialLogResolutionTower (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) p s T)
    (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (sB : ℕ) (Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (ρ : X.V ⟶ Bs.X.V)
    (hO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase Bs X ρ) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveClosed Bs X ρ) (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveEquivariant Bs X ρ (𝟙 X.V)) (J K : X.V.IdealSheafData)
    (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBallAndMoveStable Bs X ρ J) (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsAdmissibleWindowConstants T Θ X J) (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowIdeal T Θ X J K) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBallAndMoveStable Bs X ρ K := by
  refine ⟨hB s T hT Θ X J K hJ.1 hA hK, ?_⟩
  intro O _ _ _ Vp hAC hSF χP LP γP hP χQ LQ γQ hQ jP jQ hjP hjQ hmv
  obtain ⟨χ, L, γ, tb, Jb, hχ, hTI, hSnc, j, j', τb, τb', hj, hsP, hcP, hj', hsQ, hcQ, R, a, b, ha, hb, has, hbs,
    hcol, hJab, ρ', hρa, hρb⟩ :=
    hM s T Θ sB Bs X ρ hO hC hV J hJ hA O Vp hAC hSF χP LP γP hP χQ LQ γQ hQ jP jQ hjP hjQ hmv
  have e1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χP jP K = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j K := hCI X.V K O Vp χP χ jP j hjP hj hsP
  have e2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χQ jQ K = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j' K := hCI X.V K O Vp χQ χ jQ j' hjQ hj' hsQ
  have w1 := hK.2.2 O Vp hAC hSF χ L γ hχ tb Jb hTI j τb hj hcP
  have w2 := hK.2.2 O Vp hAC hSF χ L γ hχ tb Jb hTI j' τb' hj' hcQ
  have key : ∀ i : ℕ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.towerCenterNorm Vp (T tb.Vb (tb.colour χ.C L) Jb) i (tb.point τb) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.towerCenterNorm Vp (T tb.Vb (tb.colour χ.C L) Jb) i (tb.point τb') := by
    intro i
    rw [← hρa, ← hρb]
    exact hPI s T hT tb.Vb R a b ha hb has hbs (tb.colour χ.C L) Jb hSnc hcol hJab O Vp ρ' i
  have g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltWindowNorm T Θ χ.C L tb Jb Vp (tb.point τb) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltWindowNorm T Θ χ.C L tb Jb Vp (tb.point τb') := by
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltWindowNorm, key]
  rw [e1, e2, w1, w2, g]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.windowIdealMoveStable_of (p : ℕ) [Fact p.Prime] (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.MovesRealizedByTilts.{u} p) (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.MoveEquivariantOfMoveStable.{u} p)
    (hPI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.CenterNormEqOfSamePullback.{u} p) (hCI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltIdealNormChartIndependent.{u} p) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowIdealBallStable.{u} p) (hCD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBlowupIsColouredRegular.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowIdealMoveStable.{u} p := by
  intro s T hT Θ sB Bs X ρ hO hC hV J K hJ hA hK
  have hKT := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.windowIdeal_isBallAndMoveStable p hM hPI hCI hB s T hT Θ sB Bs X ρ hO hC hV J K hJ hA hK
  exact ⟨hKT, fun W ν hN => hE sB Bs s X ρ hO hC hV K hKT W ν hN ⟨Θ.s', _, ((hCD s T hT Θ X J K hJ.1 hA hK).2 W ν hN).1⟩⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowIdealMoves

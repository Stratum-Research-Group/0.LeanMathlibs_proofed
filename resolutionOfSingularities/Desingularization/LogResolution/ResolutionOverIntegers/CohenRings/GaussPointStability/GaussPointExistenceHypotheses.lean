import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GaussPointHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GenericClosedMove
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent 
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint
universe u

variable (k : Type u) [CommRing k]

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.ExistenceHypotheses [IsLocalRing k] : Prop where
  toPt : ∀ (mt : ℕ) (t : Fin mt → k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointHasSeminorm k t
  ptf : ValuativePointProperties k
  refl : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.OpenMoveRefl k
  xeq : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.SpaceEquivariant k
  loc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.ClosedMoveCenterIsLocalizationOfRegular k
  same : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.ClosedMovesOfClosedMoveEq k
  co : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.SupClosedMovesLeSupOpenMoves k
  gen : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.ExistsGenericClosedMove k

variable {k}
section
variable {K K' : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.seminorm_mul [IsLocalRing k] (hT : ∀ (mt : ℕ) (t : Fin mt → k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointHasSeminorm k t) (hCy : UntiltFieldIsValued V) (Q : UntiltPoint V k K' t) {x y : K'} (hx : x ∈ Q.R) (hy : y ∈ Q.R) :
    Q.seminorm (x * y) = Q.seminorm x * Q.seminorm y := by
  obtain ⟨w, hw⟩ := hT m t K' p O V hCy Q
  rw [← hw.2, ← hw.2, ← hw.2]
  exact w.mul x (hw.1 ▸ hx) y (hw.1 ▸ hy)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.seminorm_ne_zero [IsLocalRing k] (hT : ∀ (mt : ℕ) (t : Fin mt → k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointHasSeminorm k t) (hCy : UntiltFieldIsValued V) (Q : UntiltPoint V k K' t) (hQ : Q.R = ⊤) {x : K'} (hx : x ≠ 0) :
    Q.seminorm x ≠ 0 := by
  obtain ⟨w, hw⟩ := hT m t K' p O V hCy Q
  rw [← hw.2]
  exact toFun_ne_zero_of_point_eq_top (hw.1.trans hQ) hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.seminorm_nonneg (Q : UntiltPoint V k K' t) (x : K') : 0 ≤ Q.seminorm x := by
  unfold UntiltPoint.seminorm
  split_ifs
  · exact NNReal.coe_nonneg _
  · exact le_rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.seminorm_eq_one_of_isUnitIn {Q : UntiltPoint V k K' t} {R : Subalgebra k K'} (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R) {s : K'} (hs : IsUnitIn R s) : Q.seminorm s = 1 :=
  le_antisymm (hc.2 s hs.1).1 (not_lt.1 fun h => (hc.2 s hs.1).2.1 h hs)

section
variable {F₀ : EquivariantBoundaryVariety k K 0} {N : ℕ} {l : ℕ} {X' : FrameOverBase F₀ l K'}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.supClosedMoves_congr {P Q : UntiltPoint V k K' t} (h : ∀ Q', Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' Q Q' false ↔ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' P Q' false)
    (f : K') : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.supClosedMoves V N X' Q f = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.supClosedMoves V N X' P f := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.supClosedMoves
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq, h]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.isRegularOnClosedMoves_congr {P Q : UntiltPoint V k K' t} (h : ∀ Q', Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' Q Q' false ↔ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' P Q' false)
    (f : K') : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.IsRegularOnClosedMoves V N X' Q f ↔ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.IsRegularOnClosedMoves V N X' P f := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.IsRegularOnClosedMoves
  simp only [h]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.isCenter_of_openMove [IsLocalRing k] (hT : ∀ (mt : ℕ) (t : Fin mt → k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointHasSeminorm k t) (hF : ValuativePointProperties k) (hCy : UntiltFieldIsValued V) (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant V t (some N) X' X'.F.X)
    {Q : UntiltPoint V k K' t} (hQ : Q ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube (V := V) (t := t) X'.F X'.F.X) {R : Subalgebra k K'} (hR : R ∈ X'.F.X)
    (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R) {Q' : UntiltPoint V k K' t} (hQ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' Q Q' true) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q' R := by
  obtain ⟨R', hR', ⟨hcQ, hcQ', -⟩, -⟩ := hE.2 Q hQ Q' hQ'
  obtain ⟨w, hw⟩ := hT m t K' p O V hCy Q
  have : R' = R := hF.cen_uniq X'.F.var hR' hR ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.isCenter_iff_isCenteredAt hw).1 hcQ) ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.isCenter_iff_isCenteredAt hw).1 hc)
  exact this ▸ hcQ'
end
end

section
variable {K K' : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}
variable {F₀ : EquivariantBoundaryVariety k K 0} {N : ℕ} {l : ℕ} {X' : FrameOverBase F₀ l K'}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.supOpenMoves_eq_of_mul_isUnitIn [IsLocalRing k] (hT : ∀ (mt : ℕ) (t : Fin mt → k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointHasSeminorm k t) (hF : ValuativePointProperties k) (hCy : UntiltFieldIsValued V) (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant V t (some N) X' X'.F.X)
    {Q : UntiltPoint V k K' t} (hQ : Q ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube (V := V) (t := t) X'.F X'.F.X) {R : Subalgebra k K'} (hR : R ∈ X'.F.X)
    (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R) {f s a : K'} (hf : f ∈ R) (hs : IsUnitIn R s) (hfs : f * s = a) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.supOpenMoves V N X' Q f = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.supOpenMoves V N X' Q a := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.supOpenMoves
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun Q' => and_congr_right fun hQ' => ?_
  have hc' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.isCenter_of_openMove hT hF hCy hE hQ hR hc hQ'
  rw [← hfs, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.seminorm_mul hT hCy Q' (hc'.1 hf) (hc'.1 hs.1), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.seminorm_eq_one_of_isUnitIn hc' hs, mul_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.supOpenMoves_eq_one_of_isUnitIn [IsLocalRing k] (hT : ∀ (mt : ℕ) (t : Fin mt → k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointHasSeminorm k t) (hF : ValuativePointProperties k) (hCy : UntiltFieldIsValued V) (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant V t (some N) X' X'.F.X)
    {Q : UntiltPoint V k K' t} (hQ : Q ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube (V := V) (t := t) X'.F X'.F.X) (hQQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' Q Q true)
    {R : Subalgebra k K'} (hR : R ∈ X'.F.X) (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R) {s : K'} (hs : IsUnitIn R s) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.supOpenMoves V N X' Q s = 1 := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.supOpenMoves
  have : {r | ∃ Q' : UntiltPoint V k K' t, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' Q Q' true ∧ r = Q'.seminorm s} = {1} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨Q', hQ', rfl⟩
      exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.seminorm_eq_one_of_isUnitIn (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.isCenter_of_openMove hT hF hCy hE hQ hR hc hQ') hs
    · rintro rfl
      exact ⟨Q, hQQ, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.seminorm_eq_one_of_isUnitIn hc hs).symm⟩
  rw [this, csSup_singleton]
end

section
variable {K K' : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}
variable {F₀ : EquivariantBoundaryVariety k K 0} {N : ℕ} {l : ℕ} {X' : FrameOverBase F₀ l K'}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.valuation_le_one_of_closedMove {P : UntiltPoint V k K' t} {f : K'} (hf : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.IsRegularOnClosedMoves V N X' P f) {Q : UntiltPoint V k K' t}
    (hQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' P Q false) : Q.seminorm f ≤ 1 := by
  obtain ⟨R, hR, hc⟩ := hQ.2.1.2.2.1
  exact (hc.2 f (hf Q hQ R hR hc)).1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.seminorm_le_supClosedMoves {P : UntiltPoint V k K' t} {f : K'} (hf : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.IsRegularOnClosedMoves V N X' P f) {Q : UntiltPoint V k K' t}
    (hQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' P Q false) : Q.seminorm f ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.supClosedMoves V N X' P f :=
  le_csSup ⟨1, by rintro r' ⟨Q', hQ', rfl⟩; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.valuation_le_one_of_closedMove hf hQ'⟩ ⟨Q, hQ, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.supOpenMoves_le_supClosedMoves {P : UntiltPoint V k K' t} (hMoveSelf : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' P P true) {f : K'} (hf : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.IsRegularOnClosedMoves V N X' P f) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.supOpenMoves V N X' P f ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.supClosedMoves V N X' P f :=
  csSup_le ⟨P.seminorm f, P, hMoveSelf, rfl⟩ (by rintro r' ⟨Q, hQ, rfl⟩; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.seminorm_le_supClosedMoves hf (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.isMove_closed_of_isMove_open hQ))
end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.supOpenMoves_eq_supClosedMoves [IsLocalRing k] (H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.ExistenceHypotheses k) : ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
    [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O]
    [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k)
    (t : Fin mt → k) (φ : k →+* k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
    ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety (some N) →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TubeCoveredByUntiltPoints V t X'.F →
    ∀ P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube (V := V) (t := t) X'.F X'.F.X, ∀ f, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.IsRegularOnClosedMoves V N X' P f → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.supOpenMoves V N X' P f = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.supClosedMoves V N X' P f := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red eB mt sB t φB hBlowupModel hac hCy F₀ N l X' hb hbig P hP f hf
  exact le_antisymm (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.supOpenMoves_le_supClosedMoves (H.refl K K' p O V κ red eB mt sB t φB hBlowupModel hac hCy F₀ N l X' hb hbig P hP) hf)
    (H.co K K' p O V κ red eB mt sB t φB hBlowupModel hac hCy F₀ N l X' hb hbig P hP f hf)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.exists_isMove_seminorm_eq_supClosedMoves [IsLocalRing k] (H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.ExistenceHypotheses k) : ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
    [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O]
    [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k)
    (t : Fin mt → k) (φ : k →+* k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V → Cardinal.mk k < Cardinal.mk (ResClasses V) →
    ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety (some N) →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TubeCoveredByUntiltPoints V t X'.F →
    ∀ P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube (V := V) (t := t) X'.F X'.F.X,
      ∃ Q, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' P Q false ∧ Q.R = ⊤ ∧ ∀ f, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.IsRegularOnClosedMoves V N X' P f → Q.seminorm f = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.supClosedMoves V N X' P f := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red eB mt sB t φB hBlowupModel hac hCy hUnc F₀ N l X' hb hbig P hP
  obtain ⟨Q, hQ, hR, hv⟩ := H.gen K K' p O V κ red eB mt sB t φB hBlowupModel hac hCy hUnc F₀ N l X' hb hbig P hP
  exact ⟨Q, hQ, hR, fun f hf => le_antisymm (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.seminorm_le_supClosedMoves hf hQ) (hv f hf)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.existsGaussPoint [IsLocalRing k] (H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.ExistenceHypotheses k) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.ExistsGaussPoint k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red eB mt sB t φB hBlowupModel hac hCy hUnc F₀ N l X' hb hbig P hP
  have hp : F₀.p = p := F₀.pe
  obtain ⟨Q₀, -, hQ₀R, hQ₀v⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.exists_isMove_seminorm_eq_supClosedMoves H K K' p O V κ red eB mt sB t φB hBlowupModel hac hCy hUnc F₀ N l X' hb hbig P hP
  obtain ⟨w, hw⟩ := H.toPt mt t K' p O V hCy Q₀
  refine ⟨w, hw.1.trans hQ₀R, ?_⟩
  intro Q hQ R hR hc f hf
  obtain ⟨a, s, ha, hs, hsu, hfs⟩ := (H.loc K K' p O V κ red eB mt sB t φB hBlowupModel hac hCy F₀ N l X' hb hbig P hP).1 Q hQ R hR hc f hf
  have hsame := H.same K K' p O V κ red eB mt sB t φB hBlowupModel hac hCy F₀ N l X' hb hbig P hP Q hQ
  have hQt : Q ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube (V := V) (t := t) X'.F X'.F.X := hQ.2.1
  have hco := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.supOpenMoves_eq_supClosedMoves H K K' p O V κ red eB mt sB t φB hBlowupModel hac hCy F₀ N l X' hb hbig Q hQt
  have hE := H.xeq K K' p O V κ red eB mt sB t φB hBlowupModel hac hCy F₀ N l X' hb hbig
  have hQQ := H.refl K K' p O V κ red eB mt sB t φB hBlowupModel hac hCy F₀ N l X' hb hbig Q hQt
  have hs1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.supClosedMoves V N X' P s = 1 := by
    rw [← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.supClosedMoves_congr hsame, ← hco s ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.isRegularOnClosedMoves_congr hsame s).2 hs)]
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.supOpenMoves_eq_one_of_isUnitIn H.toPt H.ptf hCy hE hQt hQQ hR hc hsu
  have hfa : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.supOpenMoves V N X' Q f = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.supClosedMoves V N X' P a := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.supOpenMoves_eq_of_mul_isUnitIn H.toPt H.ptf hCy hE hQt hR hc hf hsu hfs, hco a ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.isRegularOnClosedMoves_congr hsame a).2 ha),
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.supClosedMoves_congr hsame]
  rw [hw.2, hfa]
  have hm := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.seminorm_mul H.toPt hCy Q₀ (x := f) (y := s) (by rw [hQ₀R]; trivial) (by rw [hQ₀R]; trivial)
  rw [hfs, hQ₀v a ha, hQ₀v s hs, hs1, mul_one] at hm
  exact hm.symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.existsClosedMoveOverGaussPoint [IsLocalRing k] (H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.ExistenceHypotheses k) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.ExistsClosedMoveOverGaussPoint k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red eB mt sB t φB hBlowupModel hac hCy hUnc F₀ N l X' hb hbig P hP g hg
  have hp : F₀.p = p := F₀.pe
  obtain ⟨Q₀, hQ₀, hQ₀R, hQ₀v⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.exists_isMove_seminorm_eq_supClosedMoves H K K' p O V κ red eB mt sB t φB hBlowupModel hac hCy hUnc F₀ N l X' hb hbig P hP
  refine ⟨Q₀, hQ₀, hg.1.trans hQ₀R.symm, fun x => ?_⟩
  have hMoveSelf : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' P P false := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.isMove_closed_of_isMove_open (H.refl K K' p O V κ red eB mt sB t φB hBlowupModel hac hCy F₀ N l X' hb hbig P hP)
  obtain ⟨R₀, hR₀, hc₀⟩ := hP.2.2.1
  have key : ∀ f, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.IsRegularOnClosedMoves V N X' P f → g.v f = Q₀.seminorm f := fun f hf => by
    rw [hg.2 P hMoveSelf R₀ hR₀ hc₀ f (hf P hMoveSelf R₀ hR₀ hc₀),
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.supOpenMoves_eq_supClosedMoves H K K' p O V κ red eB mt sB t φB hBlowupModel hac hCy F₀ N l X' hb hbig P hP f hf, hQ₀v f hf]
  obtain ⟨a, s, ha, hs, hs0, hxs⟩ := (H.loc K K' p O V κ red eB mt sB t φB hBlowupModel hac hCy F₀ N l X' hb hbig P hP).2 x
  have h1 : g.v (x * s) = g.v x * g.v s := g.mul x (by rw [hg.1]; trivial) s (by rw [hg.1]; trivial)
  have h2 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.seminorm_mul H.toPt hCy Q₀ (x := x) (y := s) (by rw [hQ₀R]; trivial) (by rw [hQ₀R]; trivial)
  rw [hxs, key a ha, key s hs] at h1
  rw [hxs, h1] at h2
  exact mul_right_cancel₀ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence.seminorm_ne_zero H.toPt hCy Q₀ hQ₀R hs0) h2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence

import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SeminormAlongMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.InverseOfDominating end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.InverseOfDominating
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ModelIsSeparated (k : Type u) [CommRing k] : Prop :=
  ∀ (K' : Type u) [Field K'] [Algebra k K'] (j : ℕ) (F : EquivariantBoundaryVariety k K' j) (W : PointSpace k K'), F.IsBlowupModel W →
    ∀ R ∈ W, ∀ R' ∈ W, ∀ O : Subalgebra k K', (∀ x : K', x ∈ O ∨ x⁻¹ ∈ O) → Dominates O R → Dominates O R' →
      R = R'

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TubePointCoordinatePos (k : Type u) [CommRing k] : Prop :=
  ∀ (K K' : Type u) [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K'] [IsScalarTower k K K']
    (F₀ : EquivariantBoundaryVariety k K 0) (l : ℕ) (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K') (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (Vp : PerfectCompleteValuation p O) {mt : ℕ} (t : Fin mt → k) (W : PointSpace k K'), X'.F.IsBlowupModel W →
    ∀ P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube (V := Vp) (t := t) X'.F W, ∀ i, 0 < P.seminorm (X'.v i)

namespace MoveInvariantSeminorm

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.seminorm_zero (hCy : UntiltFieldIsValued Vp) (T : UntiltPoint Vp k K' t) : T.seminorm 0 = 0 := by
  rw [seminorm_eq_untiltFieldNorm T T.R.zero_mem]
  have : (⟨0, T.R.zero_mem⟩ : T.R) = 0 := rfl
  rw [this, map_zero, ((hCy T.ξ T.dist).2.2.2.2.1 0).2 rfl]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.center_unique (hCy : UntiltFieldIsValued Vp) {V : PointSpace k K'}
    (sep : ∀ R ∈ V, ∀ R' ∈ V, ∀ O : Subalgebra k K', (∀ x : K', x ∈ O ∨ x⁻¹ ∈ O) → Dominates O R →
      Dominates O R' → R = R') (T : UntiltPoint Vp k K' t) {R1 R2 : Subalgebra k K'} (h1 : R1 ∈ V) (h2 : R2 ∈ V)
    (hc1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter T R1) (hc2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter T R2) : R1 = R2 := by
  obtain ⟨W, hW, hd⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.exists_valuationSubalgebra_dominates (unitBallSubalgebra hCy T)
  have d1 := unitBallSubalgebra_dominates_of_center hCy T hc1
  have d2 := unitBallSubalgebra_dominates_of_center hCy T hc2
  exact sep R1 h1 R2 h2 W hW ⟨d1.1.trans hd.1, d1.2.trans hd.2⟩ ⟨d2.1.trans hd.1, d2.2.trans hd.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.seminorm_le_of_mem_spanIn (hCy : UntiltFieldIsValued Vp) (T : UntiltPoint Vp k K' t) {R : Subalgebra k K'} (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter T R) {S : Set K'}
    (hSR : S ⊆ R) (M : ℝ) (hM0 : 0 ≤ M) (hb : ∀ s ∈ S, T.seminorm s ≤ M) :
    ∀ f ∈ spanIn R S, f ∈ R ∧ T.seminorm f ≤ M := by
  intro f hf
  change f ∈ Submodule.span R S at hf
  induction hf using Submodule.span_induction with
  | mem y hy => exact ⟨hSR hy, hb y hy⟩
  | zero => exact ⟨R.zero_mem, by rw [seminorm_zero hCy]; exact hM0⟩
  | add y z _ _ ihy ihz =>
    exact ⟨R.add_mem ihy.1 ihz.1, (valuation_add_le_max hCy T (hc.1 ihy.1) (hc.1 ihz.1)).trans (max_le ihy.2 ihz.2)⟩
  | smul c y _ ih =>
    change (c : K') * y ∈ R ∧ T.seminorm ((c : K') * y) ≤ M
    refine ⟨R.mul_mem c.2 ih.1, ?_⟩
    rw [valuation_mul hCy T (hc.1 c.2) (hc.1 ih.1)]
    have h1 := (hc.2 c c.2).1
    nlinarith [valuation_nonneg T (c : K'), valuation_nonneg T y]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.untiltIdealNorm_le_of_valuation_le_generators (hCy : UntiltFieldIsValued Vp) {V : PointSpace k K'} {J : IdealSheaf k K'} (T : UntiltPoint Vp k K' t) {R : Subalgebra k K'}
    (hRV : R ∈ V) (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter T R) (huniq : ∀ R' ∈ V, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter T R' → R' = R) {S : Set K'} (hSR : S ⊆ R)
    (hJ : J R = spanIn R S) (M : ℝ) (hM0 : 0 ≤ M) (hb : ∀ s ∈ S, T.seminorm s ≤ M) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V J T ≤ M := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm
  refine csSup_le ⟨T.seminorm 0, R, hRV, hc, 0, by rw [hJ]; exact (Submodule.span R S).zero_mem, rfl⟩ ?_
  rintro t ⟨R', hR', hc', f, hf, rfl⟩
  obtain rfl := huniq R' hR' hc'
  rw [hJ] at hf
  exact (seminorm_le_of_mem_spanIn hCy T hc hSR M hM0 hb f hf).2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.valuation_le_untiltIdealNorm_of_mem (hCy : UntiltFieldIsValued Vp) {V : PointSpace k K'} {J : IdealSheaf k K'} (T : UntiltPoint Vp k K' t) {R : Subalgebra k K'}
    (hRV : R ∈ V) (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter T R) (huniq : ∀ R' ∈ V, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter T R' → R' = R) {S : Set K'} (hSR : S ⊆ R)
    (hJ : J R = spanIn R S) {f : K'} (hf : f ∈ J R) : T.seminorm f ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V J T := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm
  refine le_csSup ⟨1, ?_⟩ ⟨R, hRV, hc, f, hf, rfl⟩
  rintro t ⟨R', hR', hc', g, hg, rfl⟩
  obtain rfl := huniq R' hR' hc'
  rw [hJ] at hg
  have hg' := (seminorm_le_of_mem_spanIn hCy T hc hSR 1 zero_le_one (fun s hs => (hc.2 s (hSR hs)).1) g hg).1
  exact (hc.2 g hg').1

end

end MoveInvariantSeminorm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

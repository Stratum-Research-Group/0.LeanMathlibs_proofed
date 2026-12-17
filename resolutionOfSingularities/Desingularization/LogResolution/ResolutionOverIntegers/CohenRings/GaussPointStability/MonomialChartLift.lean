import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.OpenMoveBoundaryElement
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToricChartOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.UntiltPointChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.BlowupChartRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm
universe u

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

set_option synthInstance.maxHeartbeats 400000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.exists_isChartLift_of_seminorm_monomial_lt_one (hX : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartPointExtendsAlongChartMap.{u}) (hAC : MonicPolynomialsHaveRoots V) (hCy : UntiltFieldIsValued V) {π : IdealSheaf k L} {U : PointSpace k L}
    (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (P : UntiltPoint V k L t) (hA : ∀ a ∈ c.A, (a : L) ∈ P.R ∧ P.seminorm a ≤ 1)
    (hxi : ∀ i ∈ c.C.xs, 0 < P.seminorm ((c.xA i : c.A) : L))
    (hlt : P.seminorm ((∏ i, c.xA i ^ c.C.α i : c.A) : L) < 1) :
    ∃ (j : c.S →+* WittVector p O) (τ : Fin c.n → O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id k L) P j τ := by
  obtain ⟨hN1, hdom, -, -, hN0, hN6, hN7⟩ := hCy P.ξ P.dist
  have hinj : Function.Injective (algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ)) := IsFractionRing.injective _ _
  let ψ : c.A →+* P.R := RingHom.codRestrict c.A.val.toRingHom P.R (fun a => (hA a a.2).1)
  let g : c.A →+* UntiltField V P.ξ := (P.η : P.R →+* UntiltField V P.ξ).comp ψ
  have hv : ∀ a : c.A, (untiltFieldNorm V P.ξ (g a) : ℝ) = P.seminorm ((a : c.A) : L) := by
    intro a
    unfold UntiltPoint.seminorm
    rw [dif_pos (hA _ a.2).1]
    rfl
  have hrange : ∀ a, g a ∈ (algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ)).range := by
    intro a
    have h1 : (untiltFieldNorm V P.ξ (g a) : ℝ) ≤ 1 := by rw [hv]; exact (hA _ a.2).2
    obtain ⟨x, hx⟩ := (hN7 (g a)).1 (by exact_mod_cast h1)
    exact ⟨x, hx⟩
  let e := RingEquiv.ofBijective (algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ)).rangeRestrict
    ⟨fun x y h => hinj (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩
  let g₀ : c.A →+* UntiltRing V P.ξ := e.symm.toRingHom.comp (g.codRestrict _ hrange)
  have hg₀ : ∀ a, algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (g₀ a) = g a := by
    intro a
    have h2 := congrArg Subtype.val (e.apply_symm_apply ⟨g a, hrange a⟩)
    change ((e (g₀ a) : (algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ)).range) : UntiltField V P.ξ) = g a
    exact h2
  set mA : c.A := ∏ i, c.xA i ^ c.C.α i
  set mm : c.S := ∏ i, c.C.coord i ^ c.C.α i
  have hlt₀ : untiltRingNorm V P.ξ (g₀ mA) < 1 := by
    rw [← hN6, hg₀]
    have : (untiltFieldNorm V P.ξ (g mA) : ℝ) < 1 := by rw [hv]; exact hlt
    exact_mod_cast this
  obtain ⟨η, hηg⟩ := hX p π U c O V hAC hCy P.ξ P.dist g₀ hlt₀
  have hFF : η (c.C.definingEquation p) = 0 := by
    rw [hηg 0 (c.C.definingEquation p) (by rw [map_zero, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl), map_zero]
  have hmm : η mm = g₀ mA := hηg mA mm (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.toQuotient_prod_coordinate_pow_exponent c).symm
  have hti : ∀ i ∈ c.C.xs, η (c.C.coord i) ≠ 0 := by
    intro i hi h0
    have hti' : η (c.C.coord i) = g₀ (c.xA i) := hηg (c.xA i) (c.C.coord i) (c.hx i).symm
    have hg0 : g (c.xA i) = 0 := by rw [← hg₀, ← hti', h0, map_zero]
    have := hv (c.xA i)
    rw [hg0, (hN0 0).2 rfl] at this
    have hp := hxi i hi
    rw [← this] at hp
    simp at hp
  have hlt' : untiltRingNorm V P.ξ (η mm) < 1 := by rw [hmm]; exact hlt₀
  obtain ⟨j, τ, hlift, hmk, -⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsLiftOfPoint V c.n c.S hAC c.C P.ξ η P.dist hFF hti hlt'
  refine ⟨j, τ, hA, hlift, fun a s hs => ⟨(hA _ a.2).1, ?_⟩⟩
  rw [hmk s, hηg a s hs, hg₀]
  rfl
end

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.isCenter_of_dominates {P : UntiltPoint V k L t} {R R0 : Subalgebra k L} (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R) (hd : Dominates R R0) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R0 :=
  ⟨le_trans hd.1 hc.1, fun f hf => ⟨(hc.2 f (hd.1 hf)).1,
    ⟨fun hlt hu => (hc.2 f (hd.1 hf)).2.mp hlt ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩,
     fun hnu => (hc.2 f (hd.1 hf)).2.mpr (hd.2 ⟨hf, hnu⟩).2⟩⟩⟩

variable [FaithfulSMul k L]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.seminorm_lt_one_of_mem_pullback (hCy : UntiltFieldIsValued V) {j : ℕ} (F : EquivariantBoundaryVariety k L j) {P : UntiltPoint V k L t} {R : Subalgebra k L}
    (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R) (hlt : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P < 1) : ∀ y ∈ pullback F.X F.π R, y ∈ P.R ∧ P.seminorm y < 1 := by
  intro y hy
  unfold pullback spanIn at hy
  change y ∈ Submodule.span R _ at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨R0, hR0, hd, hf⟩ := hy
    have hc0 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.isCenter_of_dominates hc hd
    have hyR0 : y ∈ R0 := TubeSupremum.apply_subset_of_isCoherentIdeal F.var F.idl hR0 hf
    refine ⟨hc0.1 hyR0, lt_of_le_of_lt ?_ hlt⟩
    refine le_csSup ⟨1, ?_⟩ ⟨R0, hR0, hc0, y, hf, rfl⟩
    rintro r' ⟨R', hR', hc', f, hf', rfl⟩
    exact (hc'.2 f (TubeSupremum.apply_subset_of_isCoherentIdeal F.var F.idl hR' hf')).1
  | zero =>
    refine ⟨P.R.zero_mem, ?_⟩
    have h0 : (⟨(0 : L), P.R.zero_mem⟩ : P.R) = 0 := rfl
    unfold UntiltPoint.seminorm
    rw [dif_pos P.R.zero_mem, h0, map_zero, ((hCy P.ξ P.dist).2.2.2.2.1 0).2 rfl]
    exact zero_lt_one
  | add a b _ _ ha hb =>
    exact ⟨P.R.add_mem ha.1 hb.1, lt_of_le_of_lt (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_add_le_max hCy P ha.1 hb.1) (max_lt ha.2 hb.2)⟩
  | smul r a _ ha =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    have hr : (r : L) ∈ P.R := hc.1 r.2
    refine ⟨P.R.mul_mem hr ha.1, ?_⟩
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_mul hCy P hr ha.1]
    have h1 := (hc.2 r r.2).1
    have h2 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_nonneg P a
    nlinarith

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.seminorm_pos_of_untiltFieldNorm_sub_teichmuller_lt (hCy : UntiltFieldIsValued V) {P : UntiltPoint V k L t} {x : L} (hx : x ∈ P.R) {c : O}
    (h : untiltFieldNorm V P.ξ (P.η ⟨x, hx⟩ - algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ)
      (Ideal.Quotient.mk _ (WittVector.teichmuller p c))) < V.v c) : 0 < P.seminorm x := by
  obtain ⟨hN1, -, -, -, hN0, hN6, -⟩ := hCy P.ξ P.dist
  unfold UntiltPoint.seminorm
  rw [dif_pos hx]
  rcases (show (0 : NNReal) ≤ untiltFieldNorm V P.ξ (P.η ⟨x, hx⟩) from zero_le).lt_or_eq with h0 | h0
  · exact_mod_cast h0
  · exfalso
    rw [(hN0 _).1 h0.symm, zero_sub, ← map_neg, ← map_neg, hN6, hN1,
      UntiltChartLift.untiltNorm_neg V P.dist, (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V P.ξ P.dist).1] at h
    exact lt_irrefl _ h
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing

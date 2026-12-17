import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.UnderlyingPointHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartLiftOfTiltPoint
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltPointLimit

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltField UntiltRing untiltNorm untiltFieldNorm UntiltFieldIsValued UntiltNormIsValuation)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint
section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
variable (V : PerfectCompleteValuation p O) (D : DoubleChart p Λ K kb Kb) (φ : D.Rb →+* O)
include V in
theorem pow_dvd_sub_of_approx {s : D.S} {m : ℕ} {x x' : D.Rb} (h : ApproximatesModPAndPow D s m x) (h' : ApproximatesModPAndPow D s m x') :
    φ D.πRb ^ m ∣ φ x - φ x' := by
  obtain ⟨z, hz⟩ := exists_sub_eq_pow_mul_of_approx h h'
  rw [← map_sub, hz, map_mul, map_pow]
  exact dvd_mul_right _ _

variable (h0 : φ D.πRb ≠ 0) (h1 : V.v (φ D.πRb) < 1)
include h0 h1

theorem exists_pow_dvd_sub_of_approx (s : D.S) : ∃ L : O, ∀ m x, ApproximatesModPAndPow D s m x → φ D.πRb ^ m ∣ L - φ x := by
  choose xs hxs using fun m => exists_approx s m
  obtain ⟨L, hL⟩ := exists_limit_pow_dvd_sub_of_cauchy V h0 h1 (fun m => φ (xs m)) fun m n hmn =>
    TiltPointLimit.pow_dvd_sub_of_approx V D φ (hxs m) (approx_mono (hxs n) hmn)
  refine ⟨L, fun m x hx => ?_⟩
  have h2 := TiltPointLimit.pow_dvd_sub_of_approx V D φ (hxs m) hx
  have h3 := hL m
  have e3 : L - φ x =
      (φ (xs m) - φ x) - (φ (xs m) - L) := by ring
  rw [e3]
  exact dvd_sub h2 h3

noncomputable def limitFun (s : D.S) : O := Classical.choose (TiltPointLimit.exists_pow_dvd_sub_of_approx V D φ h0 h1 s)

theorem pow_dvd_limit_sub_of_approx (s : D.S) {m : ℕ} {x : D.Rb} (hx : ApproximatesModPAndPow D s m x) :
    φ D.πRb ^ m ∣ TiltPointLimit.limitFun V D φ h0 h1 s - φ x :=
  Classical.choose_spec (TiltPointLimit.exists_pow_dvd_sub_of_approx V D φ h0 h1 s) m x hx

theorem limit_eq_of_forall_approx_dvd (s : D.S) (L : O) (hL : ∀ m, ∃ x, ApproximatesModPAndPow D s m x ∧ φ D.πRb ^ m ∣ L - φ x) :
    TiltPointLimit.limitFun V D φ h0 h1 s = L := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_pow_dvd V h0 h1 _ fun m => ?_
  obtain ⟨x, hx, hd⟩ := hL m
  have e3 : TiltPointLimit.limitFun V D φ h0 h1 s - L =
      (TiltPointLimit.limitFun V D φ h0 h1 s - φ x) - (L - φ x) := by ring
  rw [e3]
  exact dvd_sub (TiltPointLimit.pow_dvd_limit_sub_of_approx V D φ h0 h1 s hx) hd

theorem limit_eq_apply_of_mk_eq {s : D.S} {x : D.Rb} (h : mkModP D s = D.ιb x) :
    TiltPointLimit.limitFun V D φ h0 h1 s = φ x :=
  TiltPointLimit.limit_eq_of_forall_approx_dvd V D φ h0 h1 s _ fun m => ⟨x, approx_of_eq h m, by rw [sub_self]; exact dvd_zero _⟩

noncomputable def limitRingHom : D.S →+* O where
  toFun := TiltPointLimit.limitFun V D φ h0 h1
  map_one' := TiltPointLimit.limit_eq_apply_of_mk_eq V D φ h0 h1 (x := 1) (by rw [map_one, map_one]) |>.trans (map_one _)
  map_zero' := TiltPointLimit.limit_eq_apply_of_mk_eq V D φ h0 h1 (x := 0) (by rw [map_zero, map_zero]) |>.trans (map_zero _)
  map_add' s s' := TiltPointLimit.limit_eq_of_forall_approx_dvd V D φ h0 h1 _ _ fun m => by
    obtain ⟨x, hx⟩ := exists_approx s m
    obtain ⟨x', hx'⟩ := exists_approx s' m
    refine ⟨x + x', approx_add hx hx', ?_⟩
    have e3 : TiltPointLimit.limitFun V D φ h0 h1 s + TiltPointLimit.limitFun V D φ h0 h1 s' - φ (x + x') =
        (TiltPointLimit.limitFun V D φ h0 h1 s - φ x) + (TiltPointLimit.limitFun V D φ h0 h1 s' - φ x') := by
      rw [map_add]; ring
    rw [e3]
    exact dvd_add (TiltPointLimit.pow_dvd_limit_sub_of_approx V D φ h0 h1 s hx) (TiltPointLimit.pow_dvd_limit_sub_of_approx V D φ h0 h1 s' hx')
  map_mul' s s' := TiltPointLimit.limit_eq_of_forall_approx_dvd V D φ h0 h1 _ _ fun m => by
    obtain ⟨x, hx⟩ := exists_approx s m
    obtain ⟨x', hx'⟩ := exists_approx s' m
    refine ⟨x * x', approx_mul hx hx', ?_⟩
    have e3 : TiltPointLimit.limitFun V D φ h0 h1 s * TiltPointLimit.limitFun V D φ h0 h1 s' - φ (x * x') =
        (TiltPointLimit.limitFun V D φ h0 h1 s - φ x) * TiltPointLimit.limitFun V D φ h0 h1 s' +
          φ x * (TiltPointLimit.limitFun V D φ h0 h1 s' - φ x') := by
      rw [map_mul]; ring
    rw [e3]
    exact dvd_add (dvd_mul_of_dvd_left (TiltPointLimit.pow_dvd_limit_sub_of_approx V D φ h0 h1 s hx) _)
      (dvd_mul_of_dvd_right (TiltPointLimit.pow_dvd_limit_sub_of_approx V D φ h0 h1 s' hx') _)

theorem point_apply_of_mk_eq {s : D.S} {x : D.Rb} (h : mkModP D s = D.ιb x) :
    TiltPointLimit.limitRingHom V D φ h0 h1 s = φ x :=
  TiltPointLimit.limit_eq_apply_of_mk_eq V D φ h0 h1 h

end
theorem tiltPointOfDoubleChart : ExistsTiltPointOfPoint.{u} := by
  intro p _ O _ _ _ Vp Λ K kb Kb _ _ _ _ _ _ D φ h0 h1
  let τ : D.S →+* O := TiltPointLimit.limitRingHom Vp D φ h0 h1
  have hτ : AgreesModP D φ τ := fun x s hs => TiltPointLimit.point_apply_of_mk_eq Vp D φ h0 h1 hs
  have hx : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt D.C τ = φ D.πRb := by
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt
    rw [← hτ D.πRb _ D.hπb.symm, StrictLogChart.monomial, map_prod]
    simp only [map_pow]
  exact ⟨τ, hτ, ⟨by rw [hx]; exact h0, by rw [hx]; exact h1⟩, hx⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltPointLimit

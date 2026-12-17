import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BoundaryGeneratorPowerBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianNormMonomialConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.UniquenessOfCenter
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.MoveLiftValuations
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.NormalizedBlowupChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IntegralElementsInLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization (IsJacobianElement)
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (LiesOver frameBoundaryIdeal IsSncInvariantOpen)
universe u

namespace JacobianMonomialNeighborhood
section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isUnitAt_one {R : Subalgebra k K} : IsUnitIn R (1 : K) :=
  ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

theorem isUnitAt_mul {R : Subalgebra k K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact mul_mem hx.2.2 hy.2.2⟩

theorem isLocalization_of_mem_spec {A R : Subalgebra k K} (hR : R ∈ spec A) : IsLocalizationOf A R := by
  refine ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallChartLift.le_of_mem_spec hR, fun x hx => ?_⟩
  obtain ⟨P, hP, rfl⟩ := hR
  obtain ⟨a, b, hb, rfl⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupLocalization.mem_localizationAt_iff hP).1 hx
  exact ⟨a, a.2, b, b.2, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupLocalization.isUnitIn_localizationAt hb, rfl⟩

theorem mul_mem_integralClosure (hC : IntegralClosureProperties k) {A : Subalgebra k K} {I : Set K} {u v : K} (hu : u ∈ A)
    (hv : v ∈ idealIntegralClosure A I) : u * v ∈ idealIntegralClosure A I := by
  rw [← (hC.span (R := A) (I := I)).1]
  have := Submodule.smul_mem (Submodule.span A (idealIntegralClosure A I)) (⟨u, hu⟩ : A) (Submodule.subset_span hv)
  rwa [Subalgebra.smul_def] at this

theorem add_mem_integralClosure (hC : IntegralClosureProperties k) {A : Subalgebra k K} {I : Set K} {u v : K}
    (hu : u ∈ idealIntegralClosure A I) (hv : v ∈ idealIntegralClosure A I) : u + v ∈ idealIntegralClosure A I := by
  rw [← (hC.span (R := A) (I := I)).1]
  exact Submodule.add_mem _ (Submodule.subset_span hu) (Submodule.subset_span hv)

theorem exists_denominator_mem_integralClosure_on_basicOpen (hC : IntegralClosureProperties k) {A R : Subalgebra k K} (hR : R ∈ spec A) {a f : K}
    (hf : f ∈ idealIntegralClosure R {a}) : ∃ d ∈ A, IsUnitIn R d ∧ ∀ R'' ∈ spec A, IsUnitIn R'' d → f ∈ idealIntegralClosure R'' {a} := by
  have hloc := isLocalization_of_mem_spec hR
  rw [hC.loc hloc] at hf
  have key : ∀ x ∈ Submodule.span R (idealIntegralClosure A {a}), ∃ d ∈ A, IsUnitIn R d ∧ d * x ∈ idealIntegralClosure A {a} := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact ⟨1, one_mem _, isUnitAt_one, by rw [one_mul]; exact hx⟩
    | zero =>
      refine ⟨1, one_mem _, isUnitAt_one, ?_⟩
      rw [mul_zero, ← (hC.span (R := A) (I := {a})).1]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      obtain ⟨d1, hd1, hu1, h1⟩ := hx
      obtain ⟨d2, hd2, hu2, h2⟩ := hy
      refine ⟨d1 * d2, mul_mem hd1 hd2, isUnitAt_mul hu1 hu2, ?_⟩
      have e : d1 * d2 * (x + y) = d2 * (d1 * x) + d1 * (d2 * y) := by ring
      rw [e]
      exact add_mem_integralClosure hC (mul_mem_integralClosure hC hd2 h1) (mul_mem_integralClosure hC hd1 h2)
    | smul r x _ hx =>
      obtain ⟨d, hd, hu, h⟩ := hx
      obtain ⟨a1, ha1, b1, hb1, hub, e⟩ := hloc.2 r r.2
      refine ⟨b1 * d, mul_mem hb1 hd, isUnitAt_mul hub hu, ?_⟩
      have e2 : b1 * d * (r • x) = a1 * (d * x) := by
        rw [show r • x = (r : K) * x from rfl, e]
        field_simp [hub.2.1]
      rw [e2]
      exact mul_mem_integralClosure hC ha1 h
  obtain ⟨d, hd, hu, hdf⟩ := key f hf
  refine ⟨d, hd, hu, fun R'' hR'' hu'' => ?_⟩
  have hsub : idealIntegralClosure A {a} ⊆ idealIntegralClosure R'' {a} := hC.mono (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallChartLift.le_of_mem_spec hR'')
    (fun x hx => (hC.span (R := R'') (I := {a})).2.2.1 (Submodule.subset_span hx))
  have h1 := hsub hdf
  rw [← (hC.span (R := R'') (I := {a})).1]
  have h2 := Submodule.smul_mem (Submodule.span R'' (idealIntegralClosure R'' {a})) (⟨d⁻¹, hu''.2.2⟩ : R'')
    (Submodule.subset_span h1)
  rw [Subalgebra.smul_def] at h2
  have e : (d⁻¹ : K) * (d * f) = f := by field_simp [hu''.2.1]
  change f ∈ Submodule.span R'' (idealIntegralClosure R'' {a})
  rw [← e]; exact h2
end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {m : ℕ} {t : Fin m → Λ}

theorem norm_pow_of_isDistinguished {ξ : WittVector p O} (hd : IsDistinguished Vp ξ) (x : WittVector p O) (n : ℕ) :
    untiltNorm Vp ξ (x ^ n) = untiltNorm Vp ξ x ^ n := by
  obtain ⟨-, hmul, -, -, -, -, -, -, -, hunit, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hd
  induction n with
  | zero => simp [hunit 1 isUnit_one]
  | succ n ih => rw [pow_succ, hmul, ih, pow_succ]

theorem chartMap_prod_pow_eq_mk_monomial {π : IdealSheaf Λ K} {U : PointSpace Λ K} (c : ZariskiChart p π U) :
    c.fch.ι (∏ i, c.xA i ^ c.C.α i) = Ideal.Quotient.mk _ c.C.monomial := by
  simp only [map_prod, map_pow, c.hx, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial]

theorem exists_norm_eq_and_norm_sub_le_of_mk_sub_eq {π : IdealSheaf Λ K} {U : PointSpace Λ K} {c : ZariskiChart p π U} {P : UntiltPoint Vp Λ K t}
    {j : c.S →+* WittVector p O}
    {τ : Fin c.n → O} (hj : IsChartLift c (AlgHom.id Λ K) P j τ) (D : c.S) (r : c.A) (N : ℕ) (y : c.S)
    (hr : Ideal.Quotient.mk (Ideal.span {c.C.definingEquation p}) D - c.fch.ι r =
      Ideal.Quotient.mk _ (c.C.monomial ^ (N + 1) * y)) :
    ∃ x : WittVector p O, (untiltNorm Vp (j (c.C.definingEquation p)) x : ℝ) = P.seminorm ((r : c.A) : K) ∧
      (untiltNorm Vp (j (c.C.definingEquation p)) (j D - x) : ℝ) ≤ P.seminorm ((∏ i, c.xA i ^ c.C.α i : c.A) : K) ^ (N + 1) := by
  have hd : IsDistinguished Vp (j (c.C.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.liftEquationIsDistinguished Vp c.n c.S c.C j τ hj.2.1
  obtain ⟨-, hmul, -, -, -, hle, hcong, -, -, -, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hd
  obtain ⟨sr, hsr⟩ := Ideal.Quotient.mk_surjective (c.fch.ι r)
  refine ⟨j sr, (JacobianNorm.seminorm_eq_untiltNorm_of_isChartLift hj r sr hsr).symm, ?_⟩
  have hmem : D - sr - c.C.monomial ^ (N + 1) * y ∈ Ideal.span {c.C.definingEquation p} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, hsr, hr, sub_self]
  have hc2 : untiltNorm Vp (j (c.C.definingEquation p)) (j D - j sr) =
      untiltNorm Vp (j (c.C.definingEquation p)) (j (c.C.monomial ^ (N + 1) * y)) := by
    apply hcong
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hmem
    exact Ideal.mem_span_singleton'.2 ⟨j z, by rw [← map_mul, hz, map_sub, map_sub]⟩
  have hg : (untiltNorm Vp (j (c.C.definingEquation p)) (j c.C.monomial) : ℝ) = P.seminorm ((∏ i, c.xA i ^ c.C.α i : c.A) : K) :=
    (JacobianNorm.seminorm_eq_untiltNorm_of_isChartLift hj _ c.C.monomial (chartMap_prod_pow_eq_mk_monomial c).symm).symm
  have hg0 : 0 ≤ P.seminorm ((∏ i, c.xA i ^ c.C.α i : c.A) : K) := by
    rw [← hg]; exact NNReal.coe_nonneg _
  have hy1 : (untiltNorm Vp (j (c.C.definingEquation p)) (j y) : ℝ) ≤ 1 := by exact_mod_cast hle (j y)
  rw [hc2, map_mul, map_pow, hmul, norm_pow_of_isDistinguished Vp hd, NNReal.coe_mul, NNReal.coe_pow, hg]
  exact mul_le_of_le_one_right (pow_nonneg hg0 _) hy1

theorem norm_eq_of_norm_sub_le_pow_succ {ξ : WittVector p O} (hd : IsDistinguished Vp ξ) (x y : WittVector p O) {g : ℝ} {N : ℕ}
    (hg0 : 0 ≤ g)
    (hg1 : g < 1) (h1 : (untiltNorm Vp ξ (x - y) : ℝ) ≤ g ^ (N + 1)) (h2 : g ^ N ≤ (untiltNorm Vp ξ y : ℝ)) :
    untiltNorm Vp ξ x = untiltNorm Vp ξ y := by
  rcases (NNReal.coe_nonneg (untiltNorm Vp ξ y)).lt_or_eq with hy | hy
  · apply Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.MoveMonomialValuation.untiltNorm_eq_of_sub_lt Vp hd
    have h3 : g ^ (N + 1) < (untiltNorm Vp ξ y : ℝ) := by
      rw [pow_succ]
      calc g ^ N * g ≤ (untiltNorm Vp ξ y : ℝ) * g := mul_le_mul_of_nonneg_right h2 hg0
        _ < (untiltNorm Vp ξ y : ℝ) := mul_lt_of_lt_one_right hy hg1
    exact_mod_cast h1.trans_lt h3
  · obtain ⟨-, -, hadd, -, -, -, -, -, -, -, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hd
    have hgN : g ^ N = 0 := le_antisymm (hy ▸ h2) (pow_nonneg hg0 N)
    have h0 : untiltNorm Vp ξ (x - y) = 0 := by
      rw [pow_succ, hgN, zero_mul] at h1
      exact_mod_cast le_antisymm h1 (NNReal.coe_nonneg _)
    have hy0 : untiltNorm Vp ξ y = 0 := by exact_mod_cast hy.symm
    have h4 := hadd (x - y) y
    rw [sub_add_cancel, h0, hy0, max_self] at h4
    rw [hy0]; exact le_antisymm h4 zero_le
end
end JacobianMonomialNeighborhood
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion

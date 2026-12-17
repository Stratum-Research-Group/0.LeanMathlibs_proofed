import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ClosedUnitBall
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

universe u

namespace ClosedUnitBall
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → k}

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_inv {R : Subalgebra k K} {b : K} (hb : IsUnitIn R b) : IsUnitIn R b⁻¹ :=
  ⟨hb.2.2, inv_ne_zero hb.2.1, by rw [inv_inv]; exact hb.1⟩

theorem untiltIdealNorm_eq_seminorm_of_eq_spanIn {V : PointSpace k K} {J : IdealSheaf k K} {P : UntiltPoint Vp k K t} {R₀ : Subalgebra k K} {m : K}
    (hc : ∀ R ∈ V, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R ↔ R = R₀) (hR₀ : R₀ ∈ V) (hJ : J R₀ = spanIn R₀ {m}) (hm : m ∈ R₀) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V J P = P.seminorm m := by
  have hc0 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R₀ := (hc R₀ hR₀).2 rfl
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm
  apply IsGreatest.csSup_eq
  refine ⟨⟨R₀, hR₀, hc0, m, ?_, rfl⟩, ?_⟩
  · rw [hJ]; exact Submodule.subset_span (Set.mem_singleton m)
  rintro t ⟨R, hR, hcR, f, hf, rfl⟩
  obtain rfl := (hc R hR).1 hcR
  rw [hJ] at hf
  have hf' : f ∈ Submodule.span R ({m} : Set K) := hf
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hf'
  have e : r • m = (r : K) * m := rfl
  rw [e, seminorm_mul (ChartDistanceProperties.untiltFieldIsValued Vp) P (hc0.1 r.2) (hc0.1 hm)]
  exact mul_le_of_le_one_left (seminorm_nonneg P m) (hc0.2 r r.2).1

variable [FaithfulSMul k K]

theorem closedUnitBall_dominates_of_isNear (hB : ChartAxioms k) {π : IdealSheaf k K} {U : PointSpace k K} {c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U} {P Q : UntiltPoint Vp k K t}
    {j j' : c.S →+* WittVector p O} {τ τ' : Fin c.n → O}
    (hChartLiftP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id k K) P j τ) (hLQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id k K) Q j' τ')
    (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear Vp c.C j j') (hAQ : ∀ a ∈ c.A, a ∈ Q.R ∧ Q.seminorm a ≤ 1) {R₀ : Subalgebra k K}
    (hR₀ : R₀ ∈ spec c.A) (hcP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R₀) : Dominates (closedUnitBall Q c.A hAQ) R₀ := by
  have hF : ∀ a ∈ c.A, P.seminorm a < 1 ↔ Q.seminorm a < 1 := by
    intro a ha
    exact seminorm_lt_one_iff_of_near hChartLiftP hLQ hsc ⟨a, ha⟩
  obtain ⟨-, hAle, hfr⟩ := hB.spec_iff.1 hR₀
  have hden : ∀ b ∈ c.A, IsUnitIn R₀ b → IsUnitIn (closedUnitBall Q c.A hAQ) b := by
    intro b hb hbU
    have hP1 : ¬ P.seminorm b < 1 := fun h => ((hcP.2 b hbU.1).2.1 h) hbU
    have hQ1 : ¬ Q.seminorm b < 1 := fun h => hP1 ((hF b hb).2 h)
    exact isUnitIn_closedUnitBall_of_seminorm_eq_one (le_closedUnitBall hb) (le_antisymm (hAQ b hb).2 (not_lt.1 hQ1))
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hfr x hx
    rw [div_eq_mul_inv]
    exact (closedUnitBall Q c.A hAQ).mul_mem (le_closedUnitBall ha) (hden b hb hbU).2.2
  · rintro x ⟨hx, hnu⟩
    obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hfr x hx
    have hbQ := hden b hb hbU
    have hna : ¬ IsUnitIn R₀ a := by
      intro haU
      apply hnu
      rw [div_eq_mul_inv]
      exact isUnitIn_mul haU (isUnitIn_inv hbU)
    have hPa : P.seminorm a < 1 := (hcP.2 a (hAle ha)).2.2 hna
    have hQa : Q.seminorm a < 1 := (hF a ha).1 hPa
    have hxb : a / b ∈ closedUnitBall Q c.A hAQ := by
      rw [div_eq_mul_inv]; exact (closedUnitBall Q c.A hAQ).mul_mem (le_closedUnitBall ha) hbQ.2.2
    refine ⟨hxb, fun hU => ?_⟩
    have h1 := seminorm_eq_one_of_le_one_of_inv_le_one hU.1.1 hU.2.1 hU.2.2.1 hU.1.2 hU.2.2.2
    have hle : Q.seminorm (a / b) ≤ Q.seminorm a := by
      rw [div_eq_mul_inv, seminorm_mul (ChartDistanceProperties.untiltFieldIsValued Vp) Q (hAQ a ha).1 hbQ.2.2.1]
      exact mul_le_of_le_one_right (seminorm_nonneg Q a) hbQ.2.2.2
    rw [h1] at hle
    exact absurd hQa (not_lt.2 hle)

end

end ClosedUnitBall

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

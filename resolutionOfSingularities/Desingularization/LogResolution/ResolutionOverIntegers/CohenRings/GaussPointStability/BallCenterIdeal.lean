import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.UnitBallSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftSeminorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}
variable (hCy : UntiltFieldIsValued V)

include hCy in
theorem seminorm_zero (X : UntiltPoint V k K' t) : X.seminorm 0 = 0 :=
  (seminorm_eq_zero_iff_not_isUnitIn hCy X (zero_mem X.R)).2 (fun hu => hu.2.1 rfl)

def centerIdeal (X : UntiltPoint V k K' t) (ι : K →ₐ[k] K') (A : Subalgebra k K) (hA : ∀ a ∈ A, ι a ∈ X.R ∧ X.seminorm (ι a) ≤ 1) :
    Ideal A where
  carrier := {a | X.seminorm (ι (a : K)) < 1}
  add_mem' {a b} ha hb := by
    show X.seminorm (ι ((a : K) + b)) < 1
    rw [map_add]; exact lt_of_le_of_lt (seminorm_add_le_max hCy X (hA a a.2).1 (hA b b.2).1) (max_lt ha hb)
  zero_mem' := by show X.seminorm (ι ((0 : A) : K)) < 1; rw [ZeroMemClass.coe_zero, map_zero, seminorm_zero hCy]; exact one_pos
  smul_mem' c x hx := by
    show X.seminorm (ι ((c : K) * x)) < 1
    rw [map_mul, seminorm_mul hCy X (hA c c.2).1 (hA x x.2).1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (seminorm_nonneg X _) (hA c c.2).2) hx

theorem isPrime_centerIdeal (X : UntiltPoint V k K' t) (ι : K →ₐ[k] K') (A : Subalgebra k K)
    (hA : ∀ a ∈ A, ι a ∈ X.R ∧ X.seminorm (ι a) ≤ 1) : (centerIdeal hCy X ι A hA).IsPrime where
  ne_top' h := by
    have : (1 : A) ∈ centerIdeal hCy X ι A hA := h ▸ Submodule.mem_top
    change X.seminorm (ι ((1 : A) : K)) < 1 at this
    rw [OneMemClass.coe_one, map_one, seminorm_one hCy] at this; exact lt_irrefl _ this
  mem_or_mem' {a b} h := by
    change X.seminorm (ι ((a : K) * b)) < 1 at h
    rw [map_mul, seminorm_mul hCy X (hA a a.2).1 (hA b b.2).1] at h
    by_contra hc; rw [not_or] at hc
    have h1 : ¬ X.seminorm (ι (a : K)) < 1 := hc.1
    have h2 : ¬ X.seminorm (ι (b : K)) < 1 := hc.2
    have e1 := le_antisymm (hA a a.2).2 (not_lt.1 h1)
    have e2 := le_antisymm (hA b b.2).2 (not_lt.1 h2)
    rw [e1, e2, one_mul] at h; exact lt_irrefl _ h

include hCy in
theorem localization_le_of_seminorm_eq_one (X : UntiltPoint V k K' t) (ι : K →ₐ[k] K') (A : Subalgebra k K) (q : Ideal A) (hq : q.IsPrime)
    (hA : ∀ a ∈ A, ι a ∈ X.R ∧ X.seminorm (ι a) ≤ 1) (hu : ∀ b : A, b ∉ q → X.seminorm (ι (b : K)) = 1) :
    localizationAt A q ≤ unitBallSubalgebra hCy X ι := by
  intro f hf
  obtain ⟨a, b, hb, rfl⟩ := (AdjoinInverseChart.mem_localizationAt_iff hq).1 hf
  rw [div_eq_mul_inv]
  exact mul_mem (hA a a.2) (inv_mem_of_seminorm_eq_one hCy X ι (hA b b.2) (hu b hb))

theorem dominates_localization (X : UntiltPoint V k K' t) (ι : K →ₐ[k] K') (A : Subalgebra k K)
    (hA : ∀ a ∈ A, ι a ∈ X.R ∧ X.seminorm (ι a) ≤ 1) :
    Dominates (unitBallSubalgebra hCy X ι) (localizationAt A (centerIdeal hCy X ι A hA)) := by
  have hq := isPrime_centerIdeal hCy X ι A hA
  have hle := localization_le_of_seminorm_eq_one hCy X ι A _ hq hA (fun b hb => le_antisymm (hA b b.2).2 (not_lt.1 hb))
  refine ⟨hle, fun f ⟨hf, hnu⟩ => ⟨hle hf, fun ⟨_, h0, hi⟩ => hnu ?_⟩⟩
  have h1 := seminorm_eq_one_of_inv_mem hCy X ι (hle hf) hi h0
  obtain ⟨a, b, hb, rfl⟩ := (AdjoinInverseChart.mem_localizationAt_iff hq).1 hf
  have hb0 : (b : K) ≠ 0 := AdjoinInverseChart.coe_ne_zero_of_not_mem hb
  have ha : a ∉ centerIdeal hCy X ι A hA := by
    intro ha
    change X.seminorm (ι (a : K)) < 1 at ha
    have e : (a : K) = (a : K) / b * b := by field_simp
    have hbv : X.seminorm (ι (b : K)) = 1 := le_antisymm (hA b b.2).2 (not_lt.1 hb)
    rw [e, map_mul, seminorm_mul hCy X (hle hf).1 (hA b b.2).1, h1, hbv, one_mul] at ha
    exact lt_irrefl _ ha
  refine ⟨hf, h0, (AdjoinInverseChart.mem_localizationAt_iff hq).2 ⟨b, a, ha, by rw [inv_div]⟩⟩

theorem norm_lt_one_iff_valuation_constantCoeff_lt_one {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x : WittVector p O) :
    untiltNorm V ξ x < 1 ↔ V.v (WittVector.constantCoeff x) < 1 := by
  obtain ⟨htm, hmul, hadd, -, -, hle1, -, -, -, hunit, hp⟩ := ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  constructor
  · intro h
    by_contra hc
    have h1 : V.v (WittVector.constantCoeff x) = 1 := le_antisymm (V.le_one _) (not_lt.1 hc)
    have hu : IsUnit x := by
      rw [UntiltLocalRing.isUnit_iff_isUnit_coeff_zero]
      rw [← UntiltLocalRing.isUnit_iff_v_eq_one V, WittVector.constantCoeff_apply] at h1
      exact h1
    rw [hunit x hu] at h; exact lt_irrefl _ h
  · intro h
    obtain ⟨y, hy⟩ := PowerSeriesReductionMap.exists_eq_p_mul_of_constantCoeff_eq_zero (x - WittVector.teichmuller p (WittVector.constantCoeff x))
      (by rw [map_sub, PowerSeriesReductionMap.constantCoeff_teichmuller, sub_self])
    have hx : x = WittVector.teichmuller p (WittVector.constantCoeff x) + (p : WittVector p O) * y := by
      rw [← hy]; ring
    rw [hx]
    refine lt_of_le_of_lt (hadd _ _) (max_lt ?_ ?_)
    · rw [htm]; exact h
    · rw [hmul]; exact lt_of_lt_of_le (mul_lt_one_of_nonneg_of_lt_one_left (zero_le) hp (hle1 y)) le_rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftSeminorm

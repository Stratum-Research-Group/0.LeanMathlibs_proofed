import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.JacobianChartSetting
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Polynomial.IntegralNormalization
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.ValuationSubring
section
section
open Polynomial
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.mem_range_or_inv_mem_range (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) [IsDomain O] (c : FractionRing O) :
    c ∈ (algebraMap O (FractionRing O)).range ∨ c⁻¹ ∈ (algebraMap O (FractionRing O)).range := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := O) c
  have hb0 : algebraMap O (FractionRing O) b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O _)).2 (nonZeroDivisors.ne_zero hb)
  rcases le_total (V.v a) (V.v b) with h | h
  · obtain ⟨o, ho⟩ := V.dvd_of_le a b h
    left
    refine ⟨o, ?_⟩
    rw [ho, map_mul, mul_div_cancel_left₀ _ hb0]
  · obtain ⟨o, ho⟩ := V.dvd_of_le b a h
    right
    by_cases ha : a = 0
    · refine ⟨0, ?_⟩
      simp [ha]
    have ha0 : algebraMap O (FractionRing O) a ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective O _)).2 ha
    refine ⟨o, ?_⟩
    rw [inv_div, ho, map_mul, mul_div_cancel_left₀ _ ha0]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.valuationSubring (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) [IsDomain O] : ValuationSubring (FractionRing O) :=
  { (algebraMap O (FractionRing O)).range with mem_or_inv_mem' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.mem_range_or_inv_mem_range V }

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.mem_valuationSubring_iff (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) [IsDomain O] (c : FractionRing O) : c ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.valuationSubring V ↔ ∃ o : O, c = algebraMap O (FractionRing O) o := by
  constructor
  · rintro ⟨o, ho⟩; exact ⟨o, ho.symm⟩
  · rintro ⟨o, rfl⟩; exact ⟨o, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.valuationSubring_valuation_lt_one_iff (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) [IsDomain O] (o : O) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.valuationSubring V).valuation (algebraMap O (FractionRing O) o) < 1 ↔ V.v o < 1 := by
  have hmem : algebraMap O (FractionRing O) o ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.valuationSubring V := ⟨o, rfl⟩
  have := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.valuationSubring V).valuation_lt_one_iff ⟨_, hmem⟩
  simp only at this
  rw [← this, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro hnu
    by_contra hge
    have h1 : V.v 1 ≤ V.v o := by rw [map_one]; exact not_lt.mp hge
    obtain ⟨c, hc⟩ := V.dvd_of_le 1 o h1
    apply hnu
    refine ⟨⟨⟨_, hmem⟩, ⟨algebraMap O _ c, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.mem_valuationSubring_iff V _).2 ⟨c, rfl⟩⟩, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
    · show algebraMap O (FractionRing O) o * algebraMap O _ c = 1
      rw [← map_mul, ← hc, map_one]
    · show algebraMap O (FractionRing O) c * algebraMap O _ o = 1
      rw [← map_mul, mul_comm, ← hc, map_one]
  · intro hlt hu
    obtain ⟨u, hu⟩ := hu
    obtain ⟨c, hc⟩ := (u⁻¹ : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.valuationSubring V)ˣ).1.2
    have e : (u : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.valuationSubring V) * u⁻¹ = 1 := u.mul_inv
    have e' : algebraMap O (FractionRing O) (o * c) = 1 := by
      rw [map_mul, hc]
      have := congrArg Subtype.val e
      simpa [hu] using this
    rw [← map_one (algebraMap O (FractionRing O))] at e'
    have e'' := IsFractionRing.injective O (FractionRing O) e'
    have := congrArg V.v e''
    rw [map_mul, map_one] at this
    have hc1 := V.le_one c
    have : V.v o * V.v c < 1 := by
      calc V.v o * V.v c ≤ V.v o * 1 := by gcongr
        _ = V.v o := mul_one _
        _ < 1 := hlt
    linarith [this]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.fractionRing_isAlgClosed (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) [IsDomain O] (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) : IsAlgClosed (FractionRing O) := by
  refine IsAlgClosed.of_exists_root _ (fun f hmon hirr => ?_)
  have hdeg : 0 < f.natDegree := Irreducible.natDegree_pos hirr
  obtain ⟨b, hbM, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors O) f
  set g := IsLocalization.integerNormalization (nonZeroDivisors O) f
  have hb0 : algebraMap O (FractionRing O) (b : O) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O _)).2 (nonZeroDivisors.ne_zero hbM)
  have hgdeg : g.natDegree = f.natDegree := by
    have : (g.map (algebraMap O (FractionRing O))).natDegree = f.natDegree := by
      rw [hb, Polynomial.natDegree_smul_of_smul_regular]
      intro x y hxy
      simp only [Algebra.smul_def] at hxy
      exact mul_left_cancel₀ hb0 hxy
    rw [← this, Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective O _)]
  have hg0 : g ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at hgdeg; omega
  have hmonh := Polynomial.monic_integralNormalization hg0
  have hhdeg : 0 < g.integralNormalization.natDegree := by
    rw [Polynomial.natDegree_integralNormalization]; omega
  obtain ⟨y, hy⟩ := hAC _ hmonh hhdeg
  set a := algebraMap O (FractionRing O) g.leadingCoeff
  have ha0 : a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O _)).2 (Polynomial.leadingCoeff_ne_zero.2 hg0)
  refine ⟨algebraMap O _ y / a, ?_⟩
  have key := Polynomial.integralNormalization_eval₂_leadingCoeff_mul (by omega : 1 ≤ g.natDegree)
    (algebraMap O (FractionRing O)) (algebraMap O _ y / a)
  rw [mul_div_cancel₀ _ ha0, Polynomial.eval₂_at_apply, hy, map_zero] at key
  have h2 : g.eval₂ (algebraMap O (FractionRing O)) (algebraMap O _ y / a) = 0 := by
    rcases mul_eq_zero.1 key.symm with h | h
    · exact absurd (pow_eq_zero_iff'.1 h).1 ha0
    · exact h
  rw [← Polynomial.eval_map, hb, Polynomial.eval_smul, Algebra.smul_def] at h2
  exact (mul_eq_zero.1 h2).resolve_left hb0

end

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.ValuationSubring

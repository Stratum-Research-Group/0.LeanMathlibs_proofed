import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CenteredPoints
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal IsLocalRing
universe u

namespace UltrametricSeminormAtPrime

noncomputable def halfPowENat (e : ℕ∞) : ℝ≥0 := if e = ⊤ then 0 else (1 / 2 : ℝ≥0) ^ e.toNat

theorem halfPowENat_add (a b : ℕ∞) : halfPowENat (a + b) = halfPowENat a * halfPowENat b := by
  unfold halfPowENat
  by_cases ha : a = ⊤
  · simp [ha]
  by_cases hb : b = ⊤
  · simp [hb]
  have hab : a + b ≠ ⊤ := by simp [ha, hb]
  rw [if_neg hab, if_neg ha, if_neg hb, ENat.toNat_add ha hb, pow_add]

theorem halfPowENat_le_one (a : ℕ∞) : halfPowENat a ≤ 1 := by
  unfold halfPowENat
  split_ifs
  · exact zero_le_one
  · exact pow_le_one₀ (zero_le) (by norm_num)

theorem halfPowENat_le_of_le {a b : ℕ∞} (h : a ≤ b) : halfPowENat b ≤ halfPowENat a := by
  unfold halfPowENat
  by_cases hb : b = ⊤
  · rw [if_pos hb]; exact zero_le
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top hb h
  rw [if_neg hb, if_neg ha]
  exact pow_le_pow_of_le_one (zero_le) (by norm_num) (ENat.toNat_le_toNat h hb)

theorem halfPowENat_eq_zero_iff {a : ℕ∞} : halfPowENat a = 0 ↔ a = ⊤ := by
  unfold halfPowENat
  split_ifs with h
  · simp [h]
  · simp [h]

theorem halfPowENat_lt_one_iff {a : ℕ∞} : halfPowENat a < 1 ↔ a ≠ 0 := by
  unfold halfPowENat
  split_ifs with h
  · simp [h]
  · constructor
    · intro h1 h0; subst h0; simp at h1
    · intro h0
      have : a.toNat ≠ 0 := by
        intro e; exact h0 ((ENat.toNat_eq_zero.1 e).resolve_right h)
      exact pow_lt_one₀ (zero_le) (by norm_num) this

theorem exists_isMulUltrametricSeminorm_lt_one_iff_mem {D : Type u} [CommRing D] [IsDomain D] [IsNoetherianRing D] (Q : Ideal D) [hQ : Q.IsPrime]
    (hQ0 : Q ≠ ⊥) :
    ∃ w : D → ℝ≥0, IsMulUltrametricSeminorm w ∧ (∀ d, w d ≤ 1) ∧ (∀ d, w d = 0 ↔ d = 0) ∧ (∀ d, w d < 1 ↔ d ∈ Q) := by
  classical
  let K := FractionRing D
  have hM : Q.primeCompl ≤ nonZeroDivisors D := Q.primeCompl_le_nonZeroDivisors
  let R : Subalgebra D K := Localization.subalgebra.ofField K Q.primeCompl hM
  have hRloc : IsLocalization.AtPrime R Q := Localization.subalgebra.isLocalization_ofField K Q.primeCompl hM
  have : IsLocalRing R := IsLocalization.AtPrime.isLocalRing R Q
  have : IsNoetherianRing R := IsLocalization.isNoetherianRing Q.primeCompl R inferInstance
  have : IsLocalRing R.toSubring := ‹IsLocalRing R›
  have : IsNoetherianRing R.toSubring := ‹IsNoetherianRing R›
  have : IsFractionRing R.toSubring K := (inferInstance : IsFractionRing R K)
  obtain ⟨a, haQ, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ0
  obtain ⟨V₀, hle, hloc⟩ := (LocalSubring.mk R.toSubring).exists_le_valuationSubring
  have hl : ∀ x : R.toSubring, x ∈ maximalIdeal R.toSubring → V₀.valuation (x : K) < 1 := by
    intro x hx
    have h1 : ¬ IsUnit (Subring.inclusion hle x) := fun hu => (mem_maximalIdeal x).1 hx (isUnit_of_map_unit _ x hu)
    exact (V₀.valuation_lt_one_iff ⟨x, hle x.2⟩).1 ((mem_maximalIdeal _).2 h1)
  have hmax : ∀ d : D, algebraMap D R d ∈ maximalIdeal R ↔ d ∈ Q := fun d =>
    IsLocalization.AtPrime.to_map_mem_maximal_iff R Q d
  have ht₀ : algebraMap D K a ≠ 0 := fun e => ha0 (IsFractionRing.injective D K (by rw [e, map_zero]))
  obtain ⟨V, hdvr, hRV, hdom, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativeCriterion.exists_dvr_dominating_valuation_lt_one R.toSubring V₀ hle hl {algebraMap D K a}
    (fun t ht => by
      rw [Finset.mem_singleton] at ht; subst ht
      exact hl (algebraMap D R a) ((hmax a).2 haQ)) _ (Finset.mem_singleton_self _) ht₀
  have hmem : ∀ d : D, algebraMap D K d ∈ V := fun d => hRV (algebraMap D R d).2
  let y : D → V := fun d => ⟨algebraMap D K d, hmem d⟩
  have hy0 : y 0 = 0 := Subtype.ext (map_zero _)
  have hy1 : y 1 = 1 := Subtype.ext (map_one _)
  have hym : ∀ d e, y (d * e) = y d * y e := fun d e => Subtype.ext (map_mul _ d e)
  have hya : ∀ d e, y (d + e) = y d + y e := fun d e => Subtype.ext (map_add _ d e)
  refine ⟨fun d => halfPowENat (IsDiscreteValuationRing.addVal V (y d)), ⟨?_, ?_, ?_, ?_⟩, fun d => halfPowENat_le_one _, ?_, ?_⟩
  · show halfPowENat _ = 0; rw [hy0, IsDiscreteValuationRing.addVal_zero, halfPowENat_eq_zero_iff]
  · show halfPowENat _ = 1; rw [hy1, IsDiscreteValuationRing.addVal_one]; simp [halfPowENat]
  · intro d e; show halfPowENat _ = halfPowENat _ * halfPowENat _; rw [hym, IsDiscreteValuationRing.addVal_mul, halfPowENat_add]
  · intro d e; show halfPowENat _ ≤ max (halfPowENat _) (halfPowENat _)
    rw [hya]
    rcases le_total (IsDiscreteValuationRing.addVal V (y d)) (IsDiscreteValuationRing.addVal V (y e)) with h | h
    · exact le_max_of_le_left (halfPowENat_le_of_le (le_trans (by rw [min_eq_left h]) IsDiscreteValuationRing.addVal_add))
    · exact le_max_of_le_right (halfPowENat_le_of_le (le_trans (by rw [min_eq_right h]) IsDiscreteValuationRing.addVal_add))
  · intro d
    show halfPowENat _ = 0 ↔ _
    rw [halfPowENat_eq_zero_iff, IsDiscreteValuationRing.addVal_eq_top_iff]
    constructor
    · intro h
      exact IsFractionRing.injective D K (by rw [map_zero]; exact congrArg Subtype.val h)
    · intro h; subst h; exact hy0
  · intro d
    show halfPowENat _ < 1 ↔ _
    rw [halfPowENat_lt_one_iff, Ne, IsDiscreteValuationRing.addVal_eq_zero_iff]
    constructor
    · intro hu
      by_contra hd
      apply hu
      have hu' : IsUnit (algebraMap D R d) := (IsLocalization.AtPrime.isUnit_to_map_iff R Q d).2 hd
      have := hu'.map (Subring.inclusion hRV)
      exact this
    · intro hd hu
      have h1 := hdom (algebraMap D R d) ((hmax d).2 hd)
      have h2 := (V.valuation_lt_one_iff (y d)).2 h1
      exact (mem_maximalIdeal _).1 h2 hu

end UltrametricSeminormAtPrime
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc

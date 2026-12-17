import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.EmbeddingExtensionDefs

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries

namespace SeriesFiltration

section
variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]

noncomputable def twistCoeff (c : ℝ → WittVector p R) (α : WittHahnSeries p R) : WittHahnSeries p R :=
  ⟨fun g => α.coeff g * c g, α.isPWO_support.mono fun g hg h => hg (by
    change α.coeff g * c g = 0
    rw [show α.coeff g = 0 from h, zero_mul])⟩

theorem coeff_twistCoeff (c : ℝ → WittVector p R) (α : WittHahnSeries p R) (g : ℝ) : (twistCoeff c α).coeff g = α.coeff g * c g := rfl

theorem twistCoeff_add (c : ℝ → WittVector p R) (α β : WittHahnSeries p R) : twistCoeff c (α + β) = twistCoeff c α + twistCoeff c β :=
  HahnSeries.ext (funext fun g => by
    rw [HahnSeries.coeff_add, coeff_twistCoeff, coeff_twistCoeff, coeff_twistCoeff, HahnSeries.coeff_add, add_mul])

theorem twistCoeff_sub (c : ℝ → WittVector p R) (α β : WittHahnSeries p R) : twistCoeff c (α - β) = twistCoeff c α - twistCoeff c β :=
  HahnSeries.ext (funext fun g => by
    rw [HahnSeries.coeff_sub, coeff_twistCoeff, coeff_twistCoeff, coeff_twistCoeff, HahnSeries.coeff_sub, sub_mul])

theorem twistCoeff_one (c : ℝ → WittVector p R) (h0 : c 0 = 1) : twistCoeff c (1 : WittHahnSeries p R) = 1 :=
  HahnSeries.ext (funext fun g => by
    rw [coeff_twistCoeff, HahnSeries.coeff_one]
    by_cases hg : g = 0
    · rw [if_pos hg, hg, h0, one_mul]
    · rw [if_neg hg, zero_mul])

theorem support_twistCoeff (c : ℝ → WittVector p R) (hu : ∀ g, IsUnit (c g)) (α : WittHahnSeries p R) : (twistCoeff c α).support = α.support := by
  ext g
  rw [HahnSeries.mem_support, HahnSeries.mem_support, coeff_twistCoeff, Ne, (hu g).mul_left_eq_zero]

theorem twistCoeff_mul (c : ℝ → WittVector p R) (hu : ∀ g, IsUnit (c g)) (hc : ∀ g h, c (g + h) = c g * c h) (α β : WittHahnSeries p R) :
    twistCoeff c (α * β) = twistCoeff c α * twistCoeff c β :=
  HahnSeries.ext (funext fun g => by
    rw [coeff_twistCoeff, HahnSeries.coeff_mul, HahnSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr ?_ ?_
    · ext ij
      simp only [Finset.mem_antidiagonal, support_twistCoeff c hu]
    · intro ij hij
      have h3 : ij.1 + ij.2 = g := (Finset.mem_antidiagonal.1 hij).2.2
      rw [coeff_twistCoeff, coeff_twistCoeff, ← h3, hc]
      ring)

theorem memNullIdeal_twistCoeff {e : ℝ} (c : ℝ → WittVector p R) (hu : ∀ g, IsUnit (c g)) (he : ∀ (g : ℝ) (n : ℕ), c (g + n * e) = c g)
    (α : WittHahnSeries p R) (h : MemNullIdeal e α) : MemNullIdeal e (twistCoeff c α) := by
  intro g hg M
  have h1 := h g (fun n hn => by
    have h2 := hg n hn
    rw [coeff_twistCoeff] at h2
    exact (hu _).mul_left_eq_zero.1 h2) M
  have h3 : ∑ n ∈ Finset.range M, (twistCoeff c α).coeff (g + n * e) * (p : WittVector p R) ^ n =
      (∑ n ∈ Finset.range M, α.coeff (g + n * e) * (p : WittVector p R) ^ n) * c g := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [coeff_twistCoeff, he]
    ring
  rw [h3]
  exact Dvd.dvd.mul_right h1 _

theorem teichmullerSeries_twist {e : ℝ} (χ : ℝ → R) (x : TeichmullerSeries p e R) :
    teichmullerSeries (twist χ x) = twistCoeff (fun g => WittVector.teichmuller p (χ g)) (teichmullerSeries x) :=
  HahnSeries.ext (funext fun g => by
    change WittVector.teichmuller p (x.coeff g * χ g) = WittVector.teichmuller p (x.coeff g) * WittVector.teichmuller p (χ g)
    rw [map_mul])

end

end SeriesFiltration

open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesFiltration

theorem twistIsRingHom : TwistIsRingHom.{u} := by
  intro p _ e he R _ _ _ _ χ hχ
  set χ' : ℝ → R := fun g => (χ (Multiplicative.ofAdd g) : R) with hχ'
  set c : ℝ → WittVector p R := fun g => WittVector.teichmuller p (χ' g) with hcdef
  have hu : ∀ g, IsUnit (c g) := fun g => (Units.isUnit (χ (Multiplicative.ofAdd g))).map (WittVector.teichmuller p)
  have hc : ∀ g h, c (g + h) = c g * c h := fun g h => by
    simp only [hcdef, hχ', ofAdd_add, map_mul, Units.val_mul]
  have h0 : c 0 = 1 := by simp only [hcdef, hχ', ofAdd_zero, map_one, Units.val_one]
  have hce : ∀ (g : ℝ) (n : ℕ), c (g + n * e) = c g := fun g n => by
    have h1 : χ (Multiplicative.ofAdd ((n : ℝ) * e)) = 1 := by
      rw [← nsmul_eq_mul, ofAdd_nsmul, map_pow, hχ, one_pow]
    rw [hc]
    simp only [hcdef, hχ', h1, Units.val_one, map_one, mul_one]
  have key : ∀ α : WittHahnSeries p R, (RingModel.red (twistCoeff c α) : TeichmullerSeries p e R) = twist χ' (RingModel.red α) := fun α => by
    have h1 : (RingModel.red (α - teichmullerSeries (RingModel.red α : TeichmullerSeries p e R)) : TeichmullerSeries p e R) = 0 := by
      rw [map_sub, RingModel.red_teichmullerSeries, sub_self]
    have h2 := memNullIdeal_twistCoeff c hu hce _ ((RingModel.ker_red _).1 h1)
    have h3 := (RingModel.ker_red (e := e) _).2 h2
    rw [twistCoeff_sub, map_sub, sub_eq_zero, ← teichmullerSeries_twist, RingModel.red_teichmullerSeries] at h3
    exact h3
  refine ⟨fun x y => ?_, fun x y => ?_, ?_⟩
  · calc twist χ' (x + y) = twist χ' (RingModel.red (teichmullerSeries x + teichmullerSeries y)) := by rw [map_add, RingModel.red_teichmullerSeries, RingModel.red_teichmullerSeries]
      _ = RingModel.red (twistCoeff c (teichmullerSeries x)) + RingModel.red (twistCoeff c (teichmullerSeries y)) := by rw [← key, twistCoeff_add, map_add]
      _ = twist χ' x + twist χ' y := by rw [key, key, RingModel.red_teichmullerSeries, RingModel.red_teichmullerSeries]
  · calc twist χ' (x * y) = twist χ' (RingModel.red (teichmullerSeries x * teichmullerSeries y)) := by rw [map_mul, RingModel.red_teichmullerSeries, RingModel.red_teichmullerSeries]
      _ = RingModel.red (twistCoeff c (teichmullerSeries x)) * RingModel.red (twistCoeff c (teichmullerSeries y)) := by rw [← key, twistCoeff_mul c hu hc, map_mul]
      _ = twist χ' x * twist χ' y := by rw [key, key, RingModel.red_teichmullerSeries, RingModel.red_teichmullerSeries]
  · calc twist χ' (1 : TeichmullerSeries p e R) = twist χ' (RingModel.red (1 : WittHahnSeries p R)) := by rw [map_one]
      _ = 1 := by rw [← key, twistCoeff_one c h0, map_one]

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion

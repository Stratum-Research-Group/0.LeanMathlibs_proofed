import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CoordinateDirections
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExtensionFixing
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

theorem isUnitIn_mono {R S : Subalgebra vk.integer K} (h : R ≤ S) {f : K} (hf : IsUnitIn R f) : IsUnitIn S f :=
  ⟨h hf.1, hf.2.1, h hf.2.2⟩

theorem isUnitIn_mul {R : Subalgebra vk.integer K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_inv {R : Subalgebra vk.integer K} {a : K} (ha : IsUnitIn R a) : IsUnitIn R a⁻¹ :=
  ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩

theorem isUnitIn_one (R : Subalgebra vk.integer K) : IsUnitIn R 1 :=
  ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem isUnitIn_pow {R : Subalgebra vk.integer K} {a : K} (ha : IsUnitIn R a) (n : ℕ) : IsUnitIn R (a ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isUnitIn_one R
  | succ n ih => rw [pow_succ]; exact isUnitIn_mul ih ha

theorem isUnitIn_zpow {R : Subalgebra vk.integer K} {a : K} (ha : IsUnitIn R a) (n : ℤ) : IsUnitIn R (a ^ n) := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]; exact isUnitIn_pow ha m
  · rw [zpow_neg, zpow_natCast]; exact isUnitIn_inv (isUnitIn_pow ha m)

theorem isUnitIn_prod {R : Subalgebra vk.integer K} {ι : Type*} (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, IsUnitIn R (f i)) :
    IsUnitIn R (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isUnitIn_one R
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitIn_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isUnitIn_top {f : K} (hf : f ≠ 0) : IsUnitIn (⊤ : Subalgebra vk.integer K) f :=
  ⟨Algebra.mem_top, hf, Algebra.mem_top⟩

theorem movesVisibly_mono {R S : Subalgebra vk.integer K} {M M' : Set K} {τ : K → MvPowerSeries σ K} (h : R ≤ S)
    (hM : M ⊆ M') (hv : MovesVisibly R M τ) : MovesVisibly S M' τ := by
  obtain ⟨d, hd, h1 | ⟨m, hm, hu⟩⟩ := hv
  · obtain ⟨f, hf, hu⟩ := h1
    exact ⟨d, hd, Or.inl ⟨f, h hf, isUnitIn_mono h hu⟩⟩
  · exact ⟨d, hd, Or.inr ⟨m, hM hm, isUnitIn_mono h hu⟩⟩

theorem toFun_zero (w : SeminormPoint vk K) : w.v 0 = 0 := (w.supp 0 w.R.zero_mem).2 (fun h => h.2.1 rfl)

theorem toFun_eq_one_of_isUnitIn {w : SeminormPoint vk K} {R : Subalgebra vk.integer K} (hc : w.HasCenter R) {b : K}
    (hb : IsUnitIn R b) : w.v b = 1 := by
  have h1 := (hc.2 b hb.1).1
  have h2 : ¬ w.v b < 1 := fun h => ((hc.2 b hb.1).2.1 h) hb
  exact le_antisymm h1 (not_lt.1 h2)

theorem isUnitIn_of_toFun_eq_one {w : SeminormPoint vk K} {S : Subalgebra vk.integer K} (hc : w.HasCenter S) {b : K}
    (hbS : b ∈ S) (hb : w.v b = 1) : IsUnitIn S b := by
  by_contra h
  have := (hc.2 b hbS).2.2 h
  linarith

theorem le_of_hasCenter_of_isLocalizationOf {w : SeminormPoint vk K} {N R S : Subalgebra vk.integer K} (hR : w.HasCenter R) (hS : w.HasCenter S)
    (hN : IsLocalizationOf N R) (hNS : N ≤ S) : R ≤ S := by
  intro x hx
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hN.2 x hx
  have h2 := isUnitIn_of_toFun_eq_one hS (hNS hb) (toFun_eq_one_of_isUnitIn hR hbu)
  rw [div_eq_mul_inv]; exact S.mul_mem (hNS ha) h2.2.2

theorem eq_of_isGenericTranslate_C (hB : SpecLocalizationProperties vk) {z ξ : Subalgebra vk.integer K}
    (h : IsGenericTranslate (fun f : K => (C f : MvPowerSeries σ K)) z ξ) :
    ξ = z := by
  classical
  have hsp := (hB.spec_iff.1 h.1).2
  apply le_antisymm
  · intro x hx
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hsp.2 x hx
    have hz : IsUnitIn z b := by
      obtain ⟨d, hd⟩ := (h.2 b hb).1 hbu
      by_cases h0 : d = 0
      · rw [h0, coeff_zero_C] at hd; exact hd
      · rw [coeff_C, if_neg h0] at hd; exact absurd rfl hd.2.1
    rw [div_eq_mul_inv]; exact z.mul_mem ha hz.2.2
  · exact hsp.1

theorem gaussNorm_C (w : SeminormPoint vk K) (f : K) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w (C f : MvPowerSeries σ K) = w.v f := by
  classical
  have hb : ∀ d, w.v (coeff d (C f : MvPowerSeries σ K)) ≤ w.v f := fun d => by
    rw [coeff_C]; split_ifs
    · exact le_rfl
    · rw [toFun_zero]; exact w.nonneg f
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm
  apply le_antisymm (ciSup_le hb)
  have hbdd : BddAbove (Set.range fun d => w.v (coeff d (C f : MvPowerSeries σ K))) :=
    ⟨w.v f, by rintro _ ⟨d, rfl⟩; exact hb d⟩
  exact le_ciSup_of_le hbdd 0 (by rw [coeff_zero_C])

noncomputable def const {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Algebra k K]
    (σ : Type) : PowerSeriesHom vk K σ :=
  (Algebra.ofId K (MvPowerSeries σ K)).restrictScalars k

theorem const_apply (f : K) : const vk σ f = C f := by
  simp [const, MvPowerSeries.algebraMap_apply]

noncomputable def trivialPresentation {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Algebra k K]
    (hlev : ∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀) : LocalPresentation vk K where
  N := 0
  τ := const vk (Fin 0)
  id0 := fun f => by rw [const_apply, constantCoeff_C]
  T := 0
  ε := fun _ => false
  expansion_radius := by rw [map_zero, map_zero]
  lev := by
    classical
    obtain ⟨K₀, h⟩ := hlev
    refine ⟨K₀, h, fun f hf d => ?_⟩
    rw [const_apply, coeff_C]; split_ifs
    · exact hf
    · exact K₀.zero_mem

theorem trivialPresentation_expansion (hlev : ∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀) (f : K) : (trivialPresentation vk hlev).τ f = C f :=
  const_apply (vk := vk) f

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExtensionFixing

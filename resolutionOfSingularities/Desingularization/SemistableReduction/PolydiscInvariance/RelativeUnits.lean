import Desingularization.SemistableReduction.PolydiscInvariance.Directions
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ExtendedPresentation
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem isUnitIn_of_le {R S : Subalgebra k K} (h : R ≤ S) {f : K} (hf : Desingularization.LogRegularModels.IsUnitIn R f) : Desingularization.LogRegularModels.IsUnitIn S f :=
  ⟨h hf.1, hf.2.1, h hf.2.2⟩

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) (hb : Desingularization.LogRegularModels.IsUnitIn R b) : Desingularization.LogRegularModels.IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_inv {R : Subalgebra k K} {a : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) : Desingularization.LogRegularModels.IsUnitIn R a⁻¹ :=
  ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩

theorem isUnitIn_one (R : Subalgebra k K) : Desingularization.LogRegularModels.IsUnitIn R 1 :=
  ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem isUnitIn_pow {R : Subalgebra k K} {a : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) (n : ℕ) : Desingularization.LogRegularModels.IsUnitIn R (a ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isUnitIn_one R
  | succ n ih => rw [pow_succ]; exact isUnitIn_mul ih ha

theorem isUnitIn_zpow {R : Subalgebra k K} {a : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) (n : ℤ) : Desingularization.LogRegularModels.IsUnitIn R (a ^ n) := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]; exact isUnitIn_pow ha m
  · rw [zpow_neg, zpow_natCast]; exact isUnitIn_inv (isUnitIn_pow ha m)

theorem isUnitIn_prod {R : Subalgebra k K} {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, Desingularization.LogRegularModels.IsUnitIn R (f i)) :
    Desingularization.LogRegularModels.IsUnitIn R (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isUnitIn_one R
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitIn_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isUnitIn_top {f : K} (hf : f ≠ 0) : Desingularization.LogRegularModels.IsUnitIn (⊤ : Subalgebra k K) f :=
  ⟨Algebra.mem_top, hf, Algebra.mem_top⟩

theorem movesVisibly_mono {R S : Subalgebra k K} {M M' : Set K} {τ : K → MvPowerSeries σ K} (h : R ≤ S) (hM : M ⊆ M')
    (hv : MovesVisibly R M τ) : MovesVisibly S M' τ := by
  obtain ⟨d, hd, h1 | ⟨m, hm, hu⟩⟩ := hv
  · obtain ⟨f, hf, hu⟩ := h1
    exact ⟨d, hd, Or.inl ⟨f, h hf, isUnitIn_of_le h hu⟩⟩
  · exact ⟨d, hd, Or.inr ⟨m, hM hm, isUnitIn_of_le h hu⟩⟩

theorem seminormPoint_toFun_zero (w : Desingularization.LogRegularModels.SeminormPoint k K) : w.v 0 = 0 := (w.supp 0 w.R.zero_mem).2 (fun h => h.2.1 rfl)

theorem toFun_eq_one_of_isUnitIn {w : Desingularization.LogRegularModels.SeminormPoint k K} {R : Subalgebra k K} (hc : w.HasCenter R) {b : K} (hb : Desingularization.LogRegularModels.IsUnitIn R b) :
    w.v b = 1 := by
  have h1 := (hc.2 b hb.1).1
  have h2 : ¬ w.v b < 1 := fun h => ((hc.2 b hb.1).2.1 h) hb
  exact le_antisymm h1 (not_lt.1 h2)

theorem isUnitIn_of_toFun_eq_one {w : Desingularization.LogRegularModels.SeminormPoint k K} {S : Subalgebra k K} (hc : w.HasCenter S) {b : K} (hbS : b ∈ S)
    (hb : w.v b = 1) : Desingularization.LogRegularModels.IsUnitIn S b := by
  by_contra h
  have := (hc.2 b hbS).2.2 h
  linarith

theorem le_of_hasCenter_of_isLocalizationOf {w : Desingularization.LogRegularModels.SeminormPoint k K} {N R S : Subalgebra k K} (hR : w.HasCenter R) (hS : w.HasCenter S)
    (hN : IsLocalizationOf N R) (hNS : N ≤ S) : R ≤ S := by
  intro x hx
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hN.2 x hx
  have h2 := isUnitIn_of_toFun_eq_one hS (hNS hb) (toFun_eq_one_of_isUnitIn hR hbu)
  rw [div_eq_mul_inv]; exact S.mul_mem (hNS ha) h2.2.2

theorem eq_of_isGenericTranslate_C (hB : SubalgebraSpectrumProperties k) {z ξ : Subalgebra k K} (h : IsGenericTranslate (fun f : K => (C f : MvPowerSeries σ K)) z ξ) :
    ξ = z := by
  classical
  have hsp := (hB.spec_iff.1 h.1).2
  apply le_antisymm
  · intro x hx
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hsp.2 x hx
    have hz : Desingularization.LogRegularModels.IsUnitIn z b := by
      obtain ⟨d, hd⟩ := (h.2 b hb).1 hbu
      by_cases h0 : d = 0
      · rw [h0, coeff_zero_C] at hd; exact hd
      · rw [coeff_C, if_neg h0] at hd; exact absurd rfl hd.2.1
    rw [div_eq_mul_inv]; exact z.mul_mem ha hz.2.2
  · exact hsp.1

theorem gaussNorm_C (w : Desingularization.LogRegularModels.SeminormPoint k K) (f : K) : Desingularization.SemistableReduction.BallPresentations.gaussNorm w (C f : MvPowerSeries σ K) = w.v f := by
  classical
  have hb : ∀ d, w.v (coeff d (C f : MvPowerSeries σ K)) ≤ w.v f := fun d => by
    rw [coeff_C]; split_ifs
    · exact le_rfl
    · rw [seminormPoint_toFun_zero]; exact w.nonneg f
  unfold Desingularization.SemistableReduction.BallPresentations.gaussNorm
  apply le_antisymm (ciSup_le hb)
  have hbdd : BddAbove (Set.range fun d => w.v (coeff d (C f : MvPowerSeries σ K))) :=
    ⟨w.v f, by rintro _ ⟨d, rfl⟩; exact hb d⟩
  exact le_ciSup_of_le hbdd 0 (by rw [coeff_zero_C])

noncomputable def constSeriesAlgHom (k : Type u) [Field k] [Algebra k K] (σ : Type) : SeriesAlgHom k K σ :=
  (Algebra.ofId K (MvPowerSeries σ K)).restrictScalars k

theorem constSeriesAlgHom_apply (f : K) : constSeriesAlgHom k σ f = C f := by
  simp [constSeriesAlgHom, MvPowerSeries.algebraMap_apply]

noncomputable def trivialPresentation (k : Type u) [Field k] [Algebra k K] : LocalPresentation k K where
  N := 0
  τ := constSeriesAlgHom k (Fin 0)
  id0 := fun f => by rw [constSeriesAlgHom_apply, constantCoeff_C]
  T := 0
  ε := fun _ => false
  expand_radius := by rw [map_zero, map_zero]

theorem trivialPresentation_expand (f : K) : (trivialPresentation k).τ f = C f := constSeriesAlgHom_apply f

end Desingularization.SemistableReduction.CubeTranslations.ExtendedPresentation

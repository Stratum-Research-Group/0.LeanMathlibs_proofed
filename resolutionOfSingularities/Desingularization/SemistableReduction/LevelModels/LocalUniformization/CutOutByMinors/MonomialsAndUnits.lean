import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.ChartBallPreparation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.MonomialColonSubalgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isUnitIn_one (R : Subalgebra vk.integer K) : IsUnitIn R 1 :=
  ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem isUnitIn_mul {R : Subalgebra vk.integer K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_inv {R : Subalgebra vk.integer K} {a : K} (ha : IsUnitIn R a) : IsUnitIn R a⁻¹ :=
  ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩

theorem isUnitIn_of_le {R S : Subalgebra vk.integer K} (h : R ≤ S) {a : K} (ha : IsUnitIn R a) : IsUnitIn S a :=
  ⟨h ha.1, ha.2.1, h ha.2.2⟩

theorem isUnitIn_pow {R : Subalgebra vk.integer K} {a : K} (ha : IsUnitIn R a) (n : ℕ) : IsUnitIn R (a ^ n) := by
  induction n with
  | zero => simpa using isUnitIn_one R
  | succ n ih => rw [pow_succ]; exact isUnitIn_mul ih ha

theorem isUnitIn_zpow {R : Subalgebra vk.integer K} {a : K} (ha : IsUnitIn R a) (n : ℤ) : IsUnitIn R (a ^ n) := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact isUnitIn_pow ha n
  | negSucc n => rw [zpow_negSucc]; exact isUnitIn_inv (isUnitIn_pow ha _)

theorem isUnitIn_map (i : K →ₐ[k] K') {R : Subalgebra vk.integer K} {S : Subalgebra vk.integer K'} (h : R.map (i.restrictScalars vk.integer) ≤ S) {a : K}
    (ha : IsUnitIn R a) : IsUnitIn S (i a) :=
  ⟨h ⟨a, ha.1, rfl⟩, (map_ne_zero i).2 ha.2.1, by rw [← map_inv₀]; exact h ⟨_, ha.2.2, rfl⟩⟩

section
variable {η : SeminormPoint vk K} (C : FramedSemistableRing η)

theorem isMonomial_of_isUnitIn {e : K} (he : IsUnitIn C.R e) : C.IsMonomial e := ⟨1, 0, 0, one_ne_zero, by simpa using he⟩

theorem isMonomial_mul_of_isUnitIn {e f : K} (he : IsUnitIn C.R e) (hf : C.IsMonomial f) : C.IsMonomial (e * f) := by
  obtain ⟨γ, a, b, hγ, ha⟩ := hf
  exact ⟨γ, a, b, hγ, by rw [mul_div_assoc]; exact isUnitIn_mul he ha⟩

theorem prod_boundaryCoord_zpow_ne_zero (a : Fin C.r → ℤ) : ∏ i, C.x i ^ a i ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (C.x_ne i)

theorem prod_frameCoord_zpow_ne_zero (b : Fin C.s → ℤ) : ∏ j, C.x' j ^ b j ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (C.x'unit j).2.1

theorem algebraMap_mul_prod_zpow_ne_zero {γ : k} (hγ : γ ≠ 0) (a : Fin C.r → ℤ) (b : Fin C.s → ℤ) :
    algebraMap k K γ * (∏ i, C.x i ^ a i) * ∏ j, C.x' j ^ b j ≠ 0 :=
  mul_ne_zero (mul_ne_zero ((map_ne_zero _).2 hγ) (prod_boundaryCoord_zpow_ne_zero C a)) (prod_frameCoord_zpow_ne_zero C b)

theorem isMonomial_boundaryCoord (l : Fin C.r) : C.IsMonomial (C.x l) := by
  classical
  refine ⟨1, Pi.single l 1, 0, one_ne_zero, ?_⟩
  have : ∏ i, C.x i ^ (Pi.single l (1:ℤ) : Fin C.r → ℤ) i = C.x l := by
    rw [Finset.prod_eq_single l (fun b _ hb => by simp [hb]) (by simp)]; simp
  rw [this]
  simp only [map_one, one_mul, Pi.zero_apply, zpow_zero, Finset.prod_const_one, mul_one]
  rw [div_self (C.x_ne l)]; exact isUnitIn_one _

theorem isMonomial_frameCoord (l : Fin C.s) : C.IsMonomial (C.x' l) := by
  classical
  refine ⟨1, 0, Pi.single l 1, one_ne_zero, ?_⟩
  have : ∏ i, C.x' i ^ (Pi.single l (1:ℤ) : Fin C.s → ℤ) i = C.x' l := by
    rw [Finset.prod_eq_single l (fun b _ hb => by simp [hb]) (by simp)]; simp
  rw [this]
  simp only [map_one, one_mul, Pi.zero_apply, zpow_zero, Finset.prod_const_one]
  rw [div_self (C.x'unit l).2.1]; exact isUnitIn_one _

theorem isMonomial_algebraMap {γ : k} (hγ : γ ≠ 0) : C.IsMonomial (algebraMap k K γ) := by
  refine ⟨γ, 0, 0, hγ, ?_⟩
  simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, mul_one]
  rw [div_self ((map_ne_zero _).2 hγ)]; exact isUnitIn_one _

theorem ne_zero_of_isMonomial {f : K} (hf : C.IsMonomial f) : f ≠ 0 := by
  obtain ⟨γ, a, b, hγ, ha⟩ := hf
  intro h
  apply ha.2.1
  rw [h, zero_div]
end

variable (hR : SemistableChartLogCoordinates vk)
include hR
section
variable {η : SeminormPoint vk K} (C : FramedSemistableRing η)

theorem isMonomial_mul {f g : K} (hf : C.IsMonomial f) (hg : C.IsMonomial g) : C.IsMonomial (f * g) :=
  ((hR.mon C).2.2.2.1 f g hf hg).1

theorem isMonomial_inv {f : K} (hf : C.IsMonomial f) : C.IsMonomial f⁻¹ :=
  ((hR.mon C).2.2.2.1 f f hf hf).2.1

theorem isMonomial_div {f g : K} (hf : C.IsMonomial f) (hg : C.IsMonomial g) : C.IsMonomial (f / g) := by
  rw [div_eq_mul_inv]; exact isMonomial_mul hR C hf (isMonomial_inv hR C hg)

theorem isMonomial_pow {f : K} (hf : C.IsMonomial f) (n : ℕ) : C.IsMonomial (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isMonomial_of_isUnitIn C (isUnitIn_one _)
  | succ n ih => rw [pow_succ]; exact isMonomial_mul hR C ih hf

theorem isMonomial_zpow {f : K} (hf : C.IsMonomial f) (n : ℤ) : C.IsMonomial (f ^ n) := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact isMonomial_pow hR C hf n
  | negSucc n => rw [zpow_negSucc]; exact isMonomial_inv hR C (isMonomial_pow hR C hf _)

theorem isMonomial_prod_zpow {ι : Type} (s : Finset ι) (y : ι → K) (a : ι → ℤ) (h : ∀ l ∈ s, C.IsMonomial (y l)) :
    C.IsMonomial (∏ l ∈ s, y l ^ a l) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isMonomial_of_isUnitIn C (isUnitIn_one _)
  | insert b s hb ih =>
    rw [Finset.prod_insert hb]
    exact isMonomial_mul hR C (isMonomial_zpow hR C (h b (Finset.mem_insert_self b s)) _)
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))
end

theorem isMonomial_map {η : SeminormPoint vk K} {η' : SeminormPoint vk K'} (C : FramedSemistableRing η) (C' : FramedSemistableRing η') (φ : K →ₐ[k] K')
    (hx : ∀ l, C'.IsMonomial (φ (C.x l))) (hx' : ∀ j, C'.IsMonomial (φ (C.x' j))) (hu : ∀ e, IsUnitIn C.R e → IsUnitIn C'.R (φ e)) {f : K}
    (hf : C.IsMonomial f) : C'.IsMonomial (φ f) := by
  obtain ⟨γ, a, b, hγ, ha⟩ := hf
  have hf : f = (f / (algebraMap k K γ * (∏ i, C.x i ^ a i) * ∏ j, C.x' j ^ b j)) *
      (algebraMap k K γ * (∏ i, C.x i ^ a i) * ∏ j, C.x' j ^ b j) :=
    (div_mul_cancel₀ _ (algebraMap_mul_prod_zpow_ne_zero C hγ a b)).symm
  rw [hf, map_mul, map_mul, map_mul, map_prod, map_prod, AlgHom.commutes]
  simp_rw [map_zpow₀]
  exact isMonomial_mul_of_isUnitIn C' (hu _ ha) (isMonomial_mul hR C' (isMonomial_mul hR C' (isMonomial_algebraMap C' hγ) (isMonomial_prod_zpow hR C' _ _ _ fun l _ => hx l))
    (isMonomial_prod_zpow hR C' _ _ _ fun l _ => hx' l))
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.MonomialColonSubalgebra

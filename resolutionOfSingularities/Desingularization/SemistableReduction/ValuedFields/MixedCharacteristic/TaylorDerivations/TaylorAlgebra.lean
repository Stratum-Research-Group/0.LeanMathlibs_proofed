import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.TaylorDerivations.AdmissibleAlgebra
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.TaylorDerivations.OrderIdealWeight
open scoped NNReal

namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TaylorAlgebra

open MvPowerSeries

variable {k L O V : Type*} [Field k] [Field L] [Algebra k L] [CommRing O] [CommRing V]
  [Algebra O k] [Algebra V L] [Algebra O L] [IsScalarTower O k L] [Algebra O V] [IsScalarTower O V L]
  {v : Valuation L ℝ≥0} {n : ℕ} {t : Fin n → L} {E : ℝ≥0}
  {d : Fin n → Derivation k L L} {τ : Fin n → V}

structure TaylorAlgebra (O : Type*) {V L : Type*} [Field L] [CommRing O] [CommRing V] [Algebra O L]
    [Algebra O V] {n : ℕ} (τ : Fin n → V) (t : Fin n → L)
    [Algebra (Algebra.adjoin O (Set.range τ)) (MvPowerSeries (Fin n) L)] : Prop where
  const : ∀ r : O, algebraMap (Algebra.adjoin O (Set.range τ)) (MvPowerSeries (Fin n) L)
    (algebraMap O _ r) = C (algebraMap O L r)
  gen : ∀ i, algebraMap (Algebra.adjoin O (Set.range τ)) (MvPowerSeries (Fin n) L)
    ⟨τ i, Algebra.subset_adjoin (Set.mem_range_self i)⟩ = C (t i) * (1 + X i)

theorem TaylorAlgebra.induction_on [Algebra (Algebra.adjoin O (Set.range τ)) (MvPowerSeries (Fin n) L)]
    (T : TaylorAlgebra O τ t) (P : V → MvPowerSeries (Fin n) L → Prop)
    (hc : ∀ r : O, P (algebraMap O V r) (C (algebraMap O L r)))
    (hg : ∀ i, P (τ i) (C (t i) * (1 + X i)))
    (ha : ∀ x y f g, P x f → P y g → P (x + y) (f + g))
    (hm : ∀ x y f g, P x f → P y g → P (x * y) (f * g)) (b : Algebra.adjoin O (Set.range τ)) :
    P b (algebraMap _ _ b) := by
  obtain ⟨x, hx⟩ := b
  induction hx using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; rw [T.gen]; exact hg i
  | algebraMap r => have := hc r; rw [← T.const r] at this; exact this
  | add x y hx hy ihx ihy =>
    have := ha _ _ _ _ ihx ihy
    rwa [← map_add] at this
  | mul x y hx hy ihx ihy =>
    have := hm _ _ _ _ ihx ihy
    rwa [← map_mul] at this

theorem TaylorAlgebra.bounded [Algebra (Algebra.adjoin O (Set.range τ)) (MvPowerSeries (Fin n) L)]
    (T : TaylorAlgebra O τ t) {W : ℕ → ℝ≥0} {D : ℕ} (hW : IsMultiplicativeWeight W D)
    (hO : ∀ r : O, v (algebraMap O L r) ≤ 1) (ht : ∀ i, v (t i) ≤ 1)
    (b : Algebra.adjoin O (Set.range τ)) : IsBounded v W D (algebraMap _ (MvPowerSeries (Fin n) L) b) :=
  T.induction_on (fun _ f => IsBounded v W D f) (fun r => bounded_C hW (hO r))
    (fun i => (bounded_C hW (ht i)).mul hW
      (IsBounded.add (by rw [← map_one C]; exact bounded_C hW (by simp)) (bounded_X hW i)))
    (fun _ _ _ _ hf hg => hf.add hg) (fun _ _ _ _ hf hg => hf.mul hW hg) b

noncomputable def linearPart (d : Fin n → Derivation k L L) (y : L) : MvPowerSeries (Fin n) L :=
  ∑ i, C (d i y) * X i

noncomputable def firstOrderTaylorMap (d : Fin n → Derivation k L L) (y : L) : MvPowerSeries (Fin n) L :=
  C y + linearPart d y

theorem X_mem_orderIdeal (i : Fin n) : (X i : MvPowerSeries (Fin n) L) ∈ orderIdeal (Fin n) L 0 :=
  fun I hI => by
  classical
  rw [coeff_X, if_neg]
  rintro rfl
  rw [Finsupp.degree_single] at hI
  omega

theorem linear_mem (y : L) : linearPart d y ∈ orderIdeal (Fin n) L 0 :=
  Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_left _ _ (X_mem_orderIdeal i))

theorem linear_add (y z : L) : linearPart d (y + z) = linearPart d y + linearPart d z := by
  simp only [linearPart, map_add, add_mul, Finset.sum_add_distrib]

theorem linear_mul (y z : L) : linearPart d (y * z) = C y * linearPart d z + C z * linearPart d y := by
  simp only [linearPart, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum, mul_assoc]

theorem taylor_add (y z : L) : firstOrderTaylorMap d (y + z) = firstOrderTaylorMap d y + firstOrderTaylorMap d z := by
  simp only [firstOrderTaylorMap, linear_add, map_add]; ring

theorem taylor_mul (y z : L) : firstOrderTaylorMap d y * firstOrderTaylorMap d z - firstOrderTaylorMap d (y * z) ∈ orderIdeal (Fin n) L 1 := by
  have h1 : linearPart d y * linearPart d z ∈ orderIdeal (Fin n) L 1 :=
    orderIdeal_sq 0 (by rw [sq]; exact Ideal.mul_mem_mul (linear_mem y) (linear_mem z))
  have h2 : firstOrderTaylorMap d y * firstOrderTaylorMap d z - firstOrderTaylorMap d (y * z) = linearPart d y * linearPart d z := by
    simp only [firstOrderTaylorMap, linear_mul, map_mul]; ring
  rwa [h2]

theorem congr_mul {f g : MvPowerSeries (Fin n) L} {y z : L}
    (hf : f - firstOrderTaylorMap d y ∈ orderIdeal (Fin n) L 1) (hg : g - firstOrderTaylorMap d z ∈ orderIdeal (Fin n) L 1) :
    f * g - firstOrderTaylorMap d (y * z) ∈ orderIdeal (Fin n) L 1 := by
  have h := Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_right g _ hf)
    (Ideal.mul_mem_left _ (firstOrderTaylorMap d y) hg)) (taylor_mul (d := d) y z)
  convert h using 1; ring

theorem congr_add {f g : MvPowerSeries (Fin n) L} {y z : L}
    (hf : f - firstOrderTaylorMap d y ∈ orderIdeal (Fin n) L 1) (hg : g - firstOrderTaylorMap d z ∈ orderIdeal (Fin n) L 1) :
    f + g - firstOrderTaylorMap d (y + z) ∈ orderIdeal (Fin n) L 1 := by
  have h := Ideal.add_mem _ hf hg
  rw [taylor_add]; convert h using 1; ring

theorem AdmissibleAlgebraData.taylor_apply (G : AdmissibleAlgebraData v t E d) (j : Fin n) : firstOrderTaylorMap d (t j) = C (t j) * (1 + X j) := by
  rw [firstOrderTaylorMap, linearPart, Finset.sum_eq_single j (fun i _ hij => by rw [G.dual i j, if_neg hij, map_zero, zero_mul])
    (fun hj => absurd (Finset.mem_univ j) hj), G.dual j j, if_pos rfl]
  ring

theorem taylor_C (r : O) : firstOrderTaylorMap d (algebraMap O L r) = C (algebraMap O L r) := by
  rw [firstOrderTaylorMap, linearPart, Finset.sum_eq_zero, add_zero]
  intro i _
  rw [IsScalarTower.algebraMap_apply O k L, Derivation.map_algebraMap, map_zero, zero_mul]

theorem TaylorAlgebra.congr [Algebra (Algebra.adjoin O (Set.range τ)) (MvPowerSeries (Fin n) L)]
    (T : TaylorAlgebra O τ t) (G : AdmissibleAlgebraData v t E d) (hτ : ∀ i, algebraMap V L (τ i) = t i)
    (b : Algebra.adjoin O (Set.range τ)) :
    algebraMap _ (MvPowerSeries (Fin n) L) b - firstOrderTaylorMap d (algebraMap V L b) ∈ orderIdeal (Fin n) L 1 :=
  T.induction_on (fun x f => f - firstOrderTaylorMap d (algebraMap V L x) ∈ orderIdeal (Fin n) L 1)
    (fun r => by rw [← IsScalarTower.algebraMap_apply, taylor_C, sub_self]; exact Ideal.zero_mem _)
    (fun i => by rw [hτ, G.taylor_apply, sub_self]; exact Ideal.zero_mem _)
    (fun x y f g hf hg => by rw [map_add]; exact congr_add hf hg)
    (fun x y f g hf hg => by rw [map_mul]; exact congr_mul hf hg) b

theorem coeff_taylor (y : L) (I : Fin n →₀ ℕ) :
    coeff I (firstOrderTaylorMap d y) = (if I = 0 then y else 0) +
      ∑ i, if I = Finsupp.single i 1 then d i y else 0 := by
  classical
  rw [firstOrderTaylorMap, linearPart, map_add, coeff_C, map_sum]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [coeff_C_mul, coeff_X]
  split_ifs <;> simp

theorem AdmissibleAlgebraData.taylor_bounded (G : AdmissibleAlgebraData v t E d) {y : L} (hy : v y ≤ 1) (D : ℕ) : IsBounded v (weight E) D (firstOrderTaylorMap d y) :=
  fun I _ => by
  rw [coeff_taylor]
  refine v.map_add_le ?_ (v.map_sum_le (fun i _ => ?_))
  · split_ifs with h
    · rw [h, map_zero]; simpa [weight] using hy
    · rw [map_zero]; exact zero_le
  · split_ifs with h
    · rw [h, Finsupp.degree_single]
      have hw : weight E 1 = E := by simp [weight]
      rw [hw]
      exact (G.bound i y).trans (mul_le_of_le_one_right' hy)
    · rw [map_zero]; exact zero_le

theorem coeff_taylor_top (y : L) {I : Fin n →₀ ℕ} (hI : 1 < I.degree) : coeff I (firstOrderTaylorMap d y) = 0 := by
  rw [coeff_taylor, if_neg (by rintro rfl; simp at hI), zero_add]
  refine Finset.sum_eq_zero (fun i _ => if_neg ?_)
  rintro rfl
  rw [Finsupp.degree_single] at hI
  omega

theorem coeff_zero_taylor (y : L) : coeff 0 (firstOrderTaylorMap d y) = y := by
  rw [coeff_taylor, if_pos rfl, Finset.sum_eq_zero, add_zero]
  intro i _
  refine if_neg (fun h => ?_)
  have h' := congrArg Finsupp.degree h
  rw [Finsupp.degree_single, map_zero] at h'
  omega

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TaylorAlgebra

import Desingularization.SemistableReduction.PolydiscInvariance.BlowupChartLocalization
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ChartComesFromInvariantBlowup
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem laurentMonomial_eq_prod_pow_cast {r r' : ℕ} (e : Fin r → Kˣ) (x : Fin r' → K) (h : r = r')
    (he : ∀ i, (e i : K) = x (Fin.cast h i)) (a : Fin r → ℤ) :
    LogCharts.laurentMonomial e a = ∏ i, x i ^ a (Fin.cast h.symm i) := by
  subst h
  simp only [LogCharts.laurentMonomial, Units.coe_prod, Units.val_zpow_eq_zpow_val, he, Fin.cast_eq_self]

theorem eq_zero_of_isUnitIn_prod_pow_of_monomialBase_eq (hMonomialUnitExponentZero : LogCharts.MonomialUnitExponentZero k) {R : Subalgebra k K} (hR : IsPoint R) {π : Desingularization.LogRegularModels.IdealSheaf k K} (Lc : Desingularization.LogRegularModels.LogCoordinates R (π R))
    {r' : ℕ} (x : Fin r' → K) (h : Lc.r = r') (he : ∀ i, (Lc.e i : K) = x (Fin.cast h i)) :
    ∀ a : Fin r' → ℤ, Desingularization.LogRegularModels.IsUnitIn R (∏ i, x i ^ a i) → a = 0 := by
  intro a ha
  have h1 : LogCharts.laurentMonomial Lc.e (fun i => a (Fin.cast h i)) = ∏ i, x i ^ a i := by
    rw [laurentMonomial_eq_prod_pow_cast Lc.e x h he]; simp
  have := hMonomialUnitExponentZero K π R hR Lc (fun i => a (Fin.cast h i)) (by rw [h1]; exact ha)
  funext i
  have := congrFun this (Fin.cast h.symm i)
  simpa using this

theorem exists_isUnitIn_div_prod_pow_of_mem_monomials (hMonomialDivisorUnitTimesMonomial : LogCharts.MonomialDivisorUnitTimesMonomial k) {R : Subalgebra k K} (hR : IsPoint R) {π : Desingularization.LogRegularModels.IdealSheaf k K}
    (Lc : Desingularization.LogRegularModels.LogCoordinates R (π R)) (hQ : ∀ a, a ∈ Lc.Q ↔ ∀ i, 0 ≤ a i)
    {r' : ℕ} (x : Fin r' → K) (h : Lc.r = r') (he : ∀ i, (Lc.e i : K) = x (Fin.cast h i)) :
    ∀ m ∈ Desingularization.LogRegularModels.monomials π R, ∃ a : Fin r' → ℕ, Desingularization.LogRegularModels.IsUnitIn R (m / ∏ i, x i ^ a i) := by
  intro m hm
  obtain ⟨a, haQ, hu⟩ := hMonomialDivisorUnitTimesMonomial K π R hR Lc m hm
  have hnn := (hQ a).1 haQ
  refine ⟨fun i => (a (Fin.cast h.symm i)).toNat, ?_⟩
  rw [laurentMonomial_eq_prod_pow_cast Lc.e x h he] at hu
  convert hu using 3 with i
  rw [← zpow_natCast, Int.toNat_of_nonneg (hnn _)]

theorem exists_injective_row_eq_single_of_mul_eq_id {n m : ℕ} (a : Fin n → Fin m → ℕ) (b : Fin m → Fin n → ℕ)
    (hab : ∀ i j, ∑ l, a i l * b l j = if i = j then 1 else 0) :
    ∃ f : Fin n → Fin m, Function.Injective f ∧ ∀ i j, b (f i) j = if i = j then 1 else 0 := by
  have hex : ∀ i, ∃ l, a i l * b l i ≠ 0 := by
    intro i
    have h := hab i i
    rw [if_pos rfl] at h
    obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [h]; exact one_ne_zero)
    exact ⟨l, hl⟩
  choose f hf using hex
  have hb : ∀ i j, b (f i) j = if i = j then 1 else 0 := by
    intro i j
    have ha0 : a i (f i) ≠ 0 := left_ne_zero_of_mul (hf i)
    split_ifs with hij
    · subst hij
      have hle : a i (f i) * b (f i) i ≤ ∑ l, a i l * b l i :=
        Finset.single_le_sum (f := fun l => a i l * b l i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      rw [hab i i, if_pos rfl] at hle
      have : a i (f i) * b (f i) i = 1 := by have := hf i; omega
      exact Nat.eq_one_of_mul_eq_one_left this
    · have h0 := hab i j
      rw [if_neg hij] at h0
      have := (Finset.sum_eq_zero_iff.1 h0) (f i) (Finset.mem_univ _)
      rcases Nat.mul_eq_zero.1 this with h | h
      · exact absurd h ha0
      · exact h
  refine ⟨f, fun i i' he => ?_, hb⟩
  have h1 := hb i i
  have h2 := hb i' i
  rw [he, h2, if_pos rfl] at h1
  by_contra hne
  rw [if_neg (Ne.symm hne)] at h1
  exact zero_ne_one h1

def permuteBoundary {η : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η) (e : Fin C.r ≃ Fin C.r) : LogCoordinateSystem η where
  r := C.r
  c := C.c
  d := C.d
  R := C.R
  x := C.x ∘ e
  y := C.y
  W := C.W
  pt := C.pt
  cen := C.cen
  x_ne := fun i => C.x_ne (e i)
  maxl := by rw [EquivLike.range_comp]; exact C.maxl
  res := C.res
  sep := C.sep
  dim := C.dim

theorem isMonomial_permuteBoundary_iff {η : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η) (e : Fin C.r ≃ Fin C.r) (f : K) :
    (permuteBoundary C e).IsMonomial f ↔ C.IsMonomial f := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun i => a (e.symm i), ?_⟩
    have : ∏ i, (permuteBoundary C e).x i ^ a i = ∏ i, C.x i ^ a (e.symm i) := by
      simp only [permuteBoundary, Function.comp]
      rw [← Equiv.prod_comp e (fun i => C.x i ^ a (e.symm i))]
      simp
      rfl
    rw [this] at ha; exact ha
  · rintro ⟨a, ha⟩
    refine ⟨fun i => a (e i), ?_⟩
    have : ∏ i, (permuteBoundary C e).x i ^ a (e i) = ∏ i, C.x i ^ a i := by
      simp only [permuteBoundary, Function.comp]
      exact Equiv.prod_comp e (fun i => C.x i ^ a i)
    show Desingularization.LogRegularModels.IsUnitIn C.R (f / ∏ i, (permuteBoundary C e).x i ^ a (e i))
    rw [this]; exact ha

end
end Desingularization.SemistableReduction.CubeTranslations.ChartComesFromInvariantBlowup

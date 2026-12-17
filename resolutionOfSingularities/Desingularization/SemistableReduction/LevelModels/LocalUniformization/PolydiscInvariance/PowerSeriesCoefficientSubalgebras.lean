import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.IntegralStandardEtale
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ScaledBallCarried
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k L : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field L] [Algebra k L] {σ : Type}

theorem eval_mem_of_coeff_mem {R : Type*} [CommRing R] [Algebra vk.integer R] (B : Subalgebra vk.integer R) (p : Polynomial R)
    (hp : ∀ i, p.coeff i ∈ B) {r : R} (hr : r ∈ B) : p.eval r ∈ B := by
  rw [Polynomial.eval_eq_sum_range]
  exact Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (hp i) (Subalgebra.pow_mem _ hr _)

def mvPowerSeriesCoeffsIn (M : Subalgebra vk.integer L) (σ : Type) : Subalgebra vk.integer (MvPowerSeries σ L) where
  carrier := {F | ∀ d, coeff d F ∈ M}
  mul_mem' := by
    intro F G hF hG d
    classical
    rw [coeff_mul]
    exact Subalgebra.sum_mem _ fun p _ => Subalgebra.mul_mem _ (hF _) (hG _)
  add_mem' := by
    intro F G hF hG d
    rw [map_add]; exact Subalgebra.add_mem _ (hF d) (hG d)
  algebraMap_mem' := by
    intro r d
    classical
    rw [MvPowerSeries.algebraMap_apply, coeff_C]
    split_ifs
    · exact Subalgebra.algebraMap_mem _ _
    · exact Subalgebra.zero_mem _

theorem coeff_mul_eq_zero_of_degree_lt {F G : MvPowerSeries σ L} {a b : ℕ} (hF : ∀ e, Finsupp.degree e < a → coeff e F = 0)
    (hG : ∀ e, Finsupp.degree e < b → coeff e G = 0) :
    ∀ e, Finsupp.degree e < a + b → coeff e (F * G) = 0 := by
  have h1 : (a : ℕ∞) ≤ F.order := nat_le_order hF
  have h2 : (b : ℕ∞) ≤ G.order := nat_le_order hG
  intro e he
  apply coeff_of_lt_order
  calc ((Finsupp.degree e : ℕ) : ℕ∞) < ((a + b : ℕ) : ℕ∞) := by exact_mod_cast he
    _ = (a : ℕ∞) + b := by push_cast; rfl
    _ ≤ F.order + G.order := add_le_add h1 h2
    _ ≤ (F * G).order := le_order_mul

theorem coeff_eq_zero_of_degree_lt_one {F : MvPowerSeries σ L} (h : constantCoeff F = 0) :
    ∀ e, Finsupp.degree e < 1 → coeff e F = 0 := by
  intro e he
  have : e = 0 := by
    rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at he; exact he
  subst this; simpa using h

theorem coeff_pow_eq_zero_of_degree_lt {F : MvPowerSeries σ L} (h : constantCoeff F = 0) (m : ℕ) :
    ∀ e, Finsupp.degree e < m → coeff e (F ^ m) = 0 := by
  induction m with
  | zero => intro e he; omega
  | succ m ih =>
    rw [pow_succ]
    exact coeff_mul_eq_zero_of_degree_lt ih (coeff_eq_zero_of_degree_lt_one h)

theorem mem_mvPowerSeriesCoeffsIn_of_eval_eq_self (M : Subalgebra vk.integer L) (Q : Polynomial (MvPowerSeries σ L)) (Z : MvPowerSeries σ L)
    (hQ : ∀ m, Q.coeff m ∈ mvPowerSeriesCoeffsIn M σ) (hQ1 : constantCoeff (Q.coeff 1) = 0) (hZ0 : constantCoeff Z = 0)
    (hZ : Q.eval Z = Z) : Z ∈ mvPowerSeriesCoeffsIn M σ := by
  classical
  suffices H : ∀ n, ∀ d, Finsupp.degree d < n → coeff d Z ∈ M from fun d => H _ d (lt_add_one _)
  intro n
  induction n with
  | zero => intro d hd; omega
  | succ n ih =>
    intro d hd
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hd) with h | h
    · exact ih d h
    let Z' : MvPowerSeries σ L := fun e => if Finsupp.degree e < n then coeff e Z else 0
    have hZ'c : ∀ e, coeff e Z' = if Finsupp.degree e < n then coeff e Z else 0 := fun e => rfl
    have hZ'M : Z' ∈ mvPowerSeriesCoeffsIn M σ := fun e => by
      rw [hZ'c]; split_ifs with he
      · exact ih e he
      · exact Subalgebra.zero_mem _
    have hZ'0 : constantCoeff Z' = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, hZ'c]
      split_ifs
      · simpa using hZ0
      · rfl
    have hdiff : ∀ e, Finsupp.degree e < n → coeff e (Z - Z') = 0 := by
      intro e he; rw [map_sub, hZ'c, if_pos he, sub_self]
    have key : ∀ m, ∀ e, Finsupp.degree e < n + 1 → coeff e (Q.coeff m * (Z ^ m - Z' ^ m)) = 0 := by
      intro m
      rcases m with _ | m
      · intro e _; simp
      rcases m with _ | m
      · simp only [zero_add, pow_one]
        rw [show n + 1 = 1 + n by omega]
        exact coeff_mul_eq_zero_of_degree_lt (coeff_eq_zero_of_degree_lt_one hQ1) hdiff
      · rw [← geom_sum₂_mul, ← mul_assoc]
        have hg : ∀ e, Finsupp.degree e < 1 →
            coeff e (∑ i ∈ Finset.range (m + 1 + 1), Z ^ i * Z' ^ (m + 1 + 1 - 1 - i)) = 0 := by
          intro e he
          rw [map_sum]
          apply Finset.sum_eq_zero
          intro i hi
          rw [Finset.mem_range] at hi
          exact coeff_mul_eq_zero_of_degree_lt (coeff_pow_eq_zero_of_degree_lt hZ0 i) (coeff_pow_eq_zero_of_degree_lt hZ'0 _) e (by omega)
        have h0 : ∀ e, Finsupp.degree e < 0 → coeff e (Q.coeff (m + 1 + 1)) = 0 := fun e he => by omega
        have := coeff_mul_eq_zero_of_degree_lt (coeff_mul_eq_zero_of_degree_lt h0 hg) hdiff
        intro e he
        exact this e (by omega)
    have hsum : coeff d (Q.eval Z) = coeff d (Q.eval Z') := by
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range (x := Z'), ← sub_eq_zero, ← map_sub,
        ← Finset.sum_sub_distrib, map_sum]
      apply Finset.sum_eq_zero
      intro m _
      rw [← mul_sub]
      exact key m d (by omega)
    rw [← hZ, hsum]
    exact eval_mem_of_coeff_mem (mvPowerSeriesCoeffsIn M σ) Q hQ hZ'M d

def IsMulOfMem (M : Subalgebra vk.integer L) (c y : L) : Prop := ∃ m ∈ M, y = c * m

theorem isMulOfMem_zero (M : Subalgebra vk.integer L) (c : L) : IsMulOfMem M c 0 := ⟨0, Subalgebra.zero_mem _, by simp⟩

theorem isMulOfMem_add {M : Subalgebra vk.integer L} {c y z : L} (hy : IsMulOfMem M c y) (hz : IsMulOfMem M c z) : IsMulOfMem M c (y + z) := by
  obtain ⟨a, ha, rfl⟩ := hy; obtain ⟨b, hb, rfl⟩ := hz
  exact ⟨a + b, Subalgebra.add_mem _ ha hb, by ring⟩

theorem isMulOfMem_neg {M : Subalgebra vk.integer L} {c y : L} (hy : IsMulOfMem M c y) : IsMulOfMem M c (-y) := by
  obtain ⟨a, ha, rfl⟩ := hy; exact ⟨-a, Subalgebra.neg_mem _ ha, by ring⟩

theorem isMulOfMem_mul_left {M : Subalgebra vk.integer L} {c y a : L} (hy : IsMulOfMem M c y) (ha : a ∈ M) : IsMulOfMem M c (a * y) := by
  obtain ⟨b, hb, rfl⟩ := hy; exact ⟨a * b, Subalgebra.mul_mem _ ha hb, by ring⟩

theorem isMulOfMem_mul_right {M : Subalgebra vk.integer L} {c y a : L} (hy : IsMulOfMem M c y) (ha : a ∈ M) : IsMulOfMem M c (y * a) := by
  rw [mul_comm]; exact isMulOfMem_mul_left hy ha

theorem isMulOfMem_sum {ι : Type*} {M : Subalgebra vk.integer L} {c : L} (s : Finset ι) (f : ι → L) (h : ∀ i ∈ s, IsMulOfMem M c (f i)) :
    IsMulOfMem M c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isMulOfMem_zero M c
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact isMulOfMem_add (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem mem_of_isMulOfMem {M : Subalgebra vk.integer L} {c y : L} (hc : c ∈ M) (hy : IsMulOfMem M c y) : y ∈ M := by
  obtain ⟨a, ha, rfl⟩ := hy; exact Subalgebra.mul_mem _ hc ha

theorem isMulOfMem_of_isMulOfMem_mul {M : Subalgebra vk.integer L} {c e y : L} (he : e ∈ M) (hy : IsMulOfMem M (c * e) y) : IsMulOfMem M c y := by
  obtain ⟨a, ha, rfl⟩ := hy; exact ⟨e * a, Subalgebra.mul_mem _ he ha, by ring⟩

def mvPowerSeriesNonconstCoeffsMul (M : Subalgebra vk.integer L) (c : L) (σ : Type) : Subalgebra vk.integer (MvPowerSeries σ L) where
  carrier := {F | (∀ d, coeff d F ∈ M) ∧ ∀ d, d ≠ 0 → IsMulOfMem M c (coeff d F)}
  mul_mem' := by
    rintro F G ⟨hF, hF'⟩ ⟨hG, hG'⟩
    classical
    refine ⟨(mul_mem (show F ∈ mvPowerSeriesCoeffsIn M σ from hF) (show G ∈ mvPowerSeriesCoeffsIn M σ from hG) :), ?_⟩
    intro d hd
    rw [coeff_mul]
    apply isMulOfMem_sum
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases h1 : p.1 = 0
    · have : p.2 ≠ 0 := by intro h2; apply hd; rw [← hp, h1, h2, add_zero]
      exact isMulOfMem_mul_left (hG' _ this) (hF _)
    · exact isMulOfMem_mul_right (hF' _ h1) (hG _)
  add_mem' := by
    rintro F G ⟨hF, hF'⟩ ⟨hG, hG'⟩
    exact ⟨fun d => by rw [map_add]; exact Subalgebra.add_mem _ (hF d) (hG d),
      fun d hd => by rw [map_add]; exact isMulOfMem_add (hF' d hd) (hG' d hd)⟩
  algebraMap_mem' := by
    intro r
    classical
    refine ⟨fun d => (Subalgebra.algebraMap_mem (mvPowerSeriesCoeffsIn M σ) r : _) d, fun d hd => ?_⟩
    rw [MvPowerSeries.algebraMap_apply, coeff_C, if_neg hd]
    exact isMulOfMem_zero M c

theorem mvPowerSeriesNonconstCoeffsMul_le_mvPowerSeriesCoeffsIn (M : Subalgebra vk.integer L) (c : L) : mvPowerSeriesNonconstCoeffsMul M c σ ≤ mvPowerSeriesCoeffsIn M σ := fun _ h => h.1

theorem mvPowerSeriesNonconstCoeffsMul_mul_le {M : Subalgebra vk.integer L} {c e : L} (he : e ∈ M) : mvPowerSeriesNonconstCoeffsMul M (c * e) σ ≤ mvPowerSeriesNonconstCoeffsMul M c σ :=
  fun _ h => ⟨h.1, fun d hd => isMulOfMem_of_isMulOfMem_mul he (h.2 d hd)⟩

theorem C_mem_mvPowerSeriesNonconstCoeffsMul {M : Subalgebra vk.integer L} (c : L) {a : L} (ha : a ∈ M) : (C a : MvPowerSeries σ L) ∈ mvPowerSeriesNonconstCoeffsMul M c σ := by
  classical
  refine ⟨fun d => ?_, fun d hd => ?_⟩
  · rw [coeff_C]; split_ifs
    · exact ha
    · exact Subalgebra.zero_mem _
  · rw [coeff_C, if_neg hd]; exact isMulOfMem_zero M c

theorem C_mem_mvPowerSeriesCoeffsIn {M : Subalgebra vk.integer L} {a : L} (ha : a ∈ M) : (C a : MvPowerSeries σ L) ∈ mvPowerSeriesCoeffsIn M σ :=
  mvPowerSeriesNonconstCoeffsMul_le_mvPowerSeriesCoeffsIn M 1 (C_mem_mvPowerSeriesNonconstCoeffsMul 1 ha)

theorem prod_pow_eq_pow_degree (t : L) (d : σ →₀ ℕ) : (d.prod fun _ m => t ^ m) = t ^ Finsupp.degree d := by
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]; rfl

theorem coeff_rescale_const (t : L) (F : MvPowerSeries σ L) (d : σ →₀ ℕ) :
    coeff d (rescale (fun _ => t) F) = t ^ Finsupp.degree d * coeff d F := by
  rw [coeff_rescale, prod_pow_eq_pow_degree]

theorem rescale_mem_mvPowerSeriesCoeffsIn {M : Subalgebra vk.integer L} {t : L} (ht : t ∈ M) {F : MvPowerSeries σ L} (hF : F ∈ mvPowerSeriesCoeffsIn M σ) :
    rescale (fun _ => t) F ∈ mvPowerSeriesCoeffsIn M σ := fun d => by
  rw [coeff_rescale_const]; exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ ht _) (hF d)

theorem rescale_mem_mvPowerSeriesNonconstCoeffsMul {M : Subalgebra vk.integer L} {c t : L} (ht : t ∈ M) {F : MvPowerSeries σ L} (hF : F ∈ mvPowerSeriesNonconstCoeffsMul M c σ) :
    rescale (fun _ => t) F ∈ mvPowerSeriesNonconstCoeffsMul M (c * t) σ := by
  refine ⟨rescale_mem_mvPowerSeriesCoeffsIn ht hF.1, fun d hd => ?_⟩
  rw [coeff_rescale_const]
  have hdeg : Finsupp.degree d ≠ 0 := by rwa [Ne, Finsupp.degree_eq_zero_iff]
  obtain ⟨m, hm, hme⟩ := hF.2 d hd
  refine ⟨t ^ (Finsupp.degree d - 1) * m, Subalgebra.mul_mem _ (Subalgebra.pow_mem _ ht _) hm, ?_⟩
  rw [hme]
  have : t ^ Finsupp.degree d = t * t ^ (Finsupp.degree d - 1) := by rw [← pow_succ']; congr 1; omega
  rw [this]; ring

theorem isMulOfMem_coeff_mul_of_mem_mvPowerSeriesCoeffsIn {M : Subalgebra vk.integer L} {c : L} {W V : MvPowerSeries σ L} (hW : ∀ d, IsMulOfMem M c (coeff d W))
    (hV : V ∈ mvPowerSeriesCoeffsIn M σ) : ∀ d, IsMulOfMem M c (coeff d (W * V)) := by
  classical
  intro d
  rw [coeff_mul]
  exact isMulOfMem_sum _ _ fun p _ => isMulOfMem_mul_right (hW _) (hV _)

theorem inv_mem_mvPowerSeriesNonconstCoeffsMul {M : Subalgebra vk.integer L} {c : L} {U : MvPowerSeries σ L} (hU : U ∈ mvPowerSeriesNonconstCoeffsMul M c σ)
    (h1 : constantCoeff U = 1) : U⁻¹ ∈ mvPowerSeriesNonconstCoeffsMul M c σ ∧ U * U⁻¹ = 1 := by
  classical
  have hne : constantCoeff U ≠ 0 := by rw [h1]; exact one_ne_zero
  have hmul : U * U⁻¹ = 1 := MvPowerSeries.mul_inv_cancel U hne
  set W := U - 1 with hWdef
  set V := U⁻¹ - 1 with hVdef
  have hWc : ∀ d, IsMulOfMem M c (coeff d W) := by
    intro d
    by_cases hd : d = 0
    · subst hd
      rw [hWdef, map_sub, coeff_zero_eq_constantCoeff_apply, h1, coeff_one, if_pos rfl, sub_self]
      exact isMulOfMem_zero M c
    · rw [hWdef, map_sub, coeff_one, if_neg hd, sub_zero]; exact hU.2 d hd
  have hWM : W ∈ mvPowerSeriesCoeffsIn M σ := Subalgebra.sub_mem _ (mvPowerSeriesNonconstCoeffsMul_le_mvPowerSeriesCoeffsIn M c hU) (Subalgebra.one_mem _)
  have hW0 : constantCoeff W = 0 := by rw [hWdef, map_sub, h1, map_one, sub_self]
  have hV0 : constantCoeff V = 0 := by
    rw [hVdef, map_sub, MvPowerSeries.constantCoeff_inv, h1, inv_one, map_one, sub_self]
  have heq : V = -W - W * V := by
    have : (1 + W) * (1 + V) = 1 := by rw [hWdef, hVdef]; ring_nf; exact hmul
    linear_combination this
  have hVM : V ∈ mvPowerSeriesCoeffsIn M σ := by
    apply mem_mvPowerSeriesCoeffsIn_of_eval_eq_self M (Polynomial.C (-W) + Polynomial.C (-W) * Polynomial.X) V
    · intro m
      rcases m with _ | _ | m
      · simpa using Subalgebra.neg_mem _ hWM
      · simpa using Subalgebra.neg_mem _ hWM
      · simp
    · simp [hW0]
    · exact hV0
    · simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
      linear_combination (-1 : MvPowerSeries σ L) * heq
  refine ⟨⟨fun d => ?_, fun d hd => ?_⟩, hmul⟩
  · have : U⁻¹ = 1 + V := by rw [hVdef]; ring
    rw [this]; exact (Subalgebra.add_mem _ (Subalgebra.one_mem _) hVM) d
  · have : coeff d U⁻¹ = coeff d V := by rw [hVdef, map_sub, coeff_one, if_neg hd, sub_zero]
    rw [this, heq, map_sub, map_neg, sub_eq_add_neg]
    exact isMulOfMem_add (isMulOfMem_neg (hWc d)) (isMulOfMem_neg (isMulOfMem_coeff_mul_of_mem_mvPowerSeriesCoeffsIn hWc hVM d))

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ScaledBallCarried

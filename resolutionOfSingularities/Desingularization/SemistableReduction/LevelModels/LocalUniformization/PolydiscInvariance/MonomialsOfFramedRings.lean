import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.LaurentMonomials
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.FreeParameterPrime
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SemistableChartLogCoordinates
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

theorem isUnitIn_mul {R : Subalgebra vk.integer K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_inv {R : Subalgebra vk.integer K} {a : K} (ha : IsUnitIn R a) : IsUnitIn R a⁻¹ :=
  ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩

theorem hasCoeffsIn_mul {S : Subalgebra vk.integer K} {u w : MvPowerSeries σ K} (hu : HasCoeffsIn (S : Set K) u)
    (hw : HasCoeffsIn (S : Set K) w) : HasCoeffsIn (S : Set K) (u * w) := by
  classical
  intro d
  rw [coeff_mul]
  exact S.sum_mem fun p _ => S.mul_mem (hu _) (hw _)

theorem hasCoeffsIn_of_mul_eq_one {S : Subalgebra vk.integer K} {u w : MvPowerSeries σ K} (hu : HasCoeffsIn (S : Set K) u)
    (h1 : constantCoeff u = 1) (hw : w * u = 1) : HasCoeffsIn (S : Set K) w := by
  let u' : MvPowerSeries σ S := fun d => ⟨coeff d u, hu d⟩
  have hmap : MvPowerSeries.map S.val.toRingHom u' = u := by
    ext d; rw [coeff_map]; rfl
  have hc : constantCoeff u' = 1 := by
    apply Subtype.ext
    show coeff 0 u = 1
    rw [← h1]; rfl
  have hunit : IsUnit u' := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, hc]; exact isUnit_one
  obtain ⟨v', hv'⟩ := hunit.exists_left_inv
  have h2 : MvPowerSeries.map S.val.toRingHom v' * u = 1 := by
    rw [← hmap, ← map_mul, hv', map_one]
  have h3 : w = MvPowerSeries.map S.val.toRingHom v' := by
    calc w = w * (MvPowerSeries.map S.val.toRingHom v' * u) := by rw [h2, mul_one]
      _ = (w * u) * MvPowerSeries.map S.val.toRingHom v' := by ring
      _ = _ := by rw [hw, one_mul]
  intro d
  rw [h3, coeff_map]
  exact (coeff d v').2

theorem scalesByUnit_one (S : Subalgebra vk.integer K) (τ : PowerSeriesHom vk K σ) : ScalesByUnit (S : Set K) τ 1 :=
  ⟨1, fun d => by
    classical
    rw [coeff_one]; split_ifs
    · exact S.one_mem
    · exact S.zero_mem, by simp, by simp⟩

theorem scalesByUnit_mul {S : Subalgebra vk.integer K} {τ : PowerSeriesHom vk K σ} {f g : K} (hf : ScalesByUnit (S : Set K) τ f)
    (hg : ScalesByUnit (S : Set K) τ g) : ScalesByUnit (S : Set K) τ (f * g) := by
  obtain ⟨u, hu, hu1, hfu⟩ := hf
  obtain ⟨w, hw, hw1, hgw⟩ := hg
  refine ⟨u * w, hasCoeffsIn_mul hu hw, by rw [map_mul, hu1, hw1, mul_one], ?_⟩
  rw [map_mul, hfu, hgw, map_mul]; ring

theorem scalesByUnit_inv {S : Subalgebra vk.integer K} {τ : PowerSeriesHom vk K σ} {f : K} (hf0 : f ≠ 0) (hf : ScalesByUnit (S : Set K) τ f) :
    ScalesByUnit (S : Set K) τ f⁻¹ := by
  obtain ⟨u, hu, hu1, hfu⟩ := hf
  have h1 : τ f⁻¹ * τ f = 1 := by rw [← map_mul, inv_mul_cancel₀ hf0, map_one]
  have hwu : (C f * τ f⁻¹) * u = 1 := by
    rw [← h1, hfu]; ring
  refine ⟨C f * τ f⁻¹, hasCoeffsIn_of_mul_eq_one hu hu1 hwu, ?_, ?_⟩
  · have := congrArg constantCoeff hwu
    rw [map_mul, hu1, mul_one, map_one] at this
    exact this
  · rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hf0, map_one, one_mul]

theorem scalesByUnit_zpow {S : Subalgebra vk.integer K} {τ : PowerSeriesHom vk K σ} {f : K} (hf0 : f ≠ 0) (hf : ScalesByUnit (S : Set K) τ f)
    (n : ℤ) : ScalesByUnit (S : Set K) τ (f ^ n) := by
  have hpow : ∀ m : ℕ, ScalesByUnit (S : Set K) τ (f ^ m) := by
    intro m; induction m with
    | zero => rw [pow_zero]; exact scalesByUnit_one S τ
    | succ m ih => rw [pow_succ]; exact scalesByUnit_mul ih hf
  cases n with
  | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hpow m
  | negSucc m => rw [zpow_negSucc]; exact scalesByUnit_inv (pow_ne_zero _ hf0) (hpow _)

theorem scalesByUnit_prod {S : Subalgebra vk.integer K} {τ : PowerSeriesHom vk K σ} {ι : Type} (s : Finset ι) (g : ι → K)
    (hg : ∀ i ∈ s, ScalesByUnit (S : Set K) τ (g i)) : ScalesByUnit (S : Set K) τ (∏ i ∈ s, g i) :=
  Finset.prod_induction g (ScalesByUnit (S : Set K) τ) (fun _ _ => scalesByUnit_mul) (scalesByUnit_one S τ) hg

theorem scalesByUnit_of_isUnitIn {S : Subalgebra vk.integer K} {τ : PowerSeriesHom vk K σ} (hτ : IsDeformationMap τ) (hK : MapsCoeffsInto τ (S : Set K)) {v : K}
    (hv : IsUnitIn S v) : ScalesByUnit (S : Set K) τ v := by
  refine ⟨C v⁻¹ * τ v, fun d => ?_, ?_, ?_⟩
  · rw [coeff_C_mul]; exact S.mul_mem hv.2.2 (hK v hv.1 d)
  · rw [map_mul, constantCoeff_C, hτ v, inv_mul_cancel₀ hv.2.1]
  · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hv.2.1, map_one, one_mul]

theorem radical_span (R : Subalgebra vk.integer K) (S : Set K) : radical R (span R S) = radical R S := by
  simp only [radical, span, Submodule.span_eq]

theorem scalesByUnit_algebraMap (S : Subalgebra vk.integer K) (τ : PowerSeriesHom vk K σ) (γ : k) : ScalesByUnit (S : Set K) τ (algebraMap k K γ) :=
  ⟨1, fun d => by
    classical
    rw [coeff_one]; split_ifs
    · exact S.one_mem
    · exact S.zero_mem, by simp, by rw [AlgHom.commutes, mul_one, MvPowerSeries.algebraMap_apply]⟩

theorem isUnitIn_one (R : Subalgebra vk.integer K) : IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem laurentMonomial_of_ne_zero_eq_prod_zpow {r : ℕ} (z : Fin r → K) (hz : ∀ i, z i ≠ 0) (a : Fin r → ℤ) :
    laurentMonomial (fun i => Units.mk0 (z i) (hz i)) a = ∏ i, z i ^ a i := by
  simp [laurentMonomial, Units.coe_prod, Units.val_zpow_eq_zpow_val]

theorem exists_prod_pow_div_laurentMonomial_mem (R : Subalgebra vk.integer K) {r : ℕ} (e : Fin r → Kˣ) (he : ∀ i, (e i : K) ∈ R) (a : Fin r → ℤ) :
    ∃ N : ℕ, (∏ i, (e i : K)) ^ N / laurentMonomial e a ∈ R := by
  obtain ⟨N, hN⟩ := exists_nsmul_one_sub_mem_nonnegOrthant a
  refine ⟨N, ?_⟩
  have : (∏ i, (e i : K)) ^ N / laurentMonomial e a = laurentMonomial e (N • (fun _ => (1 : ℤ)) - a) := by
    rw [div_eq_iff (laurentMonomial_ne_zero e a), ← laurentMonomial_add, sub_add_cancel, ← laurentMonomial_const]
    congr 1; ext i; simp
  rw [this]; exact laurentMonomial_mem_of_nonneg R e he _ hN

theorem exists_pow_div_mul_mem {R : Subalgebra vk.integer K} {z w₁ w₂ : K} (h₁ : ∃ N : ℕ, z ^ N / w₁ ∈ R)
    (h₂ : ∃ N : ℕ, z ^ N / w₂ ∈ R) : ∃ N : ℕ, z ^ N / (w₁ * w₂) ∈ R := by
  obtain ⟨N₁, h₁⟩ := h₁
  obtain ⟨N₂, h₂⟩ := h₂
  refine ⟨N₁ + N₂, ?_⟩
  have : z ^ (N₁ + N₂) / (w₁ * w₂) = (z ^ N₁ / w₁) * (z ^ N₂ / w₂) := by ring
  rw [this]; exact R.mul_mem h₁ h₂

theorem exists_mul_pow_div_mul_mem {R : Subalgebra vk.integer K} {z₁ z₂ w₁ w₂ : K} (hz₁ : z₁ ∈ R) (hz₂ : z₂ ∈ R)
    (h₁ : ∃ N : ℕ, z₁ ^ N / w₁ ∈ R) (h₂ : ∃ N : ℕ, z₂ ^ N / w₂ ∈ R) : ∃ N : ℕ, (z₁ * z₂) ^ N / (w₁ * w₂) ∈ R := by
  obtain ⟨N₁, h₁⟩ := h₁
  obtain ⟨N₂, h₂⟩ := h₂
  refine ⟨N₁ + N₂, ?_⟩
  have : (z₁ * z₂) ^ (N₁ + N₂) / (w₁ * w₂) = (z₁ ^ N₁ / w₁) * (z₂ ^ N₂ / w₂) * (z₁ ^ N₂ * z₂ ^ N₁) := by ring
  rw [this]; exact R.mul_mem (R.mul_mem h₁ h₂) (R.mul_mem (R.pow_mem hz₁ _) (R.pow_mem hz₂ _))

theorem range_fin_append {α : Type*} {m n : ℕ} (a : Fin m → α) (b : Fin n → α) :
    Set.range (Fin.append a b) = Set.range a ∪ Set.range b := by
  ext f; constructor
  · rintro ⟨j, rfl⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]; exact Or.inl ⟨i, rfl⟩
    · rw [Fin.append_right]; exact Or.inr ⟨i, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨Fin.castAdd n i, Fin.append_left _ _ i⟩
    · exact ⟨Fin.natAdd m i, Fin.append_right _ _ i⟩

end

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {η : SeminormPoint vk K} (C : FramedSemistableRing η)

theorem frameCoord_mem_nonunitsIn (j : Fin C.s) : C.x' j ∈ nonunitsIn C.R := by
  rw [C.maxl]; exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)

theorem frameCoord_ne_zero (j : Fin C.s) : C.x' j ≠ 0 := (C.x'unit j).2.1

theorem nonunitsIn_ring_eq_span : nonunitsIn C.R = span C.R ({f | ∃ c : k, vk c < 1 ∧ f = algebraMap k K c} ∪
    {algebraMap k K C.ϖ / ∏ i, (coordinateUnits C i : K)} ∪ Set.range (fun i => (coordinateUnits C i : K)) ∪ Set.range (Fin.append C.y C.x')) := by
  rw [range_fin_append, ← Set.union_assoc]; exact C.maxl

noncomputable def logCoordOfFramed : LogCoordinates C.R (principalIdeal (algebraMap k K C.ϖ) C.R) where
  r := C.r
  c := C.c + C.s
  d := C.d
  m := C.r + 1
  e := coordinateUnits C
  t := standardSimplexVertices C.r (Units.mk0 C.ϖ C.ϖne)
  y := Fin.append C.y C.x'
  W := C.W
  hor := fun h => absurd h (Nat.succ_ne_zero _)
  sharp := fun q hq hq0 hq' => eq_zero_of_mem_simplexMonoid_of_inv_mem C.ϖne C.ϖlt q ((mem_polytopeMonoid_standardSimplexVertices C.ϖ C.ϖne q).1 hq) hq0 ((mem_polytopeMonoid_standardSimplexVertices C.ϖ C.ϖne _).1 hq')
  maxl := (nonunitsIn_ring_eq_span C).trans (span_nonunitMonomialTerms_union_eq_span (coordinateUnits C) C.ϖne C.ϖlt (mem_polytopeMonoid_standardSimplexVertices C.ϖ C.ϖne) C.R (fun i => (boundaryCoord_mem_nonunitsIn C i).1) C.x0
    (Fin.append C.y C.x')).symm
  res := C.res
  sep := C.sep
  dim := by rw [C.dim]; congr 1; omega
  bdry := ⟨C.ϖ, C.ϖne, C.ϖlt, radical_span _ _⟩

theorem prod_boundaryCoord_zpow_ne_zero (a : Fin C.r → ℤ) : (∏ i, C.x i ^ a i) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (C.x_ne i)

theorem prod_frameCoord_zpow_ne_zero (b : Fin C.s → ℤ) : (∏ j, C.x' j ^ b j) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (frameCoord_ne_zero C j)

theorem ne_zero_of_isMonomial {f : K} (hf : C.IsMonomial f) : f ≠ 0 := by
  obtain ⟨γ, a, b, -, hu⟩ := hf
  rintro rfl; exact hu.2.1 (by simp)

theorem isMonomial_one : C.IsMonomial 1 := by
  refine ⟨1, 0, 0, one_ne_zero, ?_⟩
  have : (1 : K) / (algebraMap k K 1 * (∏ i, C.x i ^ (0 : Fin C.r → ℤ) i) * ∏ j, C.x' j ^ (0 : Fin C.s → ℤ) j) = 1 := by simp
  rw [this]; exact isUnitIn_one C.R

theorem isMonomial_frameCoord (j : Fin C.s) : C.IsMonomial (C.x' j) := by
  refine ⟨1, 0, Pi.single j 1, one_ne_zero, ?_⟩
  have h : ∏ l, C.x' l ^ (Pi.single j (1 : ℤ) : Fin C.s → ℤ) l = C.x' j := by
    rw [← laurentMonomial_of_ne_zero_eq_prod_zpow C.x' (frameCoord_ne_zero C), laurentMonomial_single]; rfl
  have h2 : C.x' j / (algebraMap k K 1 * (∏ i, C.x i ^ (0 : Fin C.r → ℤ) i) * C.x' j) = 1 := by simp [frameCoord_ne_zero C j]
  rw [h, h2]; exact isUnitIn_one C.R

theorem isMonomial_mul {f g : K} (hf : C.IsMonomial f) (hg : C.IsMonomial g) : C.IsMonomial (f * g) := by
  obtain ⟨γ, a, b, hγ, hu⟩ := hf
  obtain ⟨γ', a', b', hγ', hu'⟩ := hg
  refine ⟨γ * γ', a + a', b + b', mul_ne_zero hγ hγ', ?_⟩
  have h1 : (∏ i, C.x i ^ (a + a') i) = (∏ i, C.x i ^ a i) * ∏ i, C.x i ^ a' i := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => zpow_add₀ (C.x_ne i) _ _
  have h2 : (∏ j, C.x' j ^ (b + b') j) = (∏ j, C.x' j ^ b j) * ∏ j, C.x' j ^ b' j := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ => zpow_add₀ (frameCoord_ne_zero C j) _ _
  have : f * g / (algebraMap k K (γ * γ') * (∏ i, C.x i ^ (a + a') i) * ∏ j, C.x' j ^ (b + b') j) =
      (f / (algebraMap k K γ * (∏ i, C.x i ^ a i) * ∏ j, C.x' j ^ b j)) *
      (g / (algebraMap k K γ' * (∏ i, C.x i ^ a' i) * ∏ j, C.x' j ^ b' j)) := by
    rw [h1, h2, map_mul, div_mul_div_comm]; congr 1; ring
  rw [this]; exact isUnitIn_mul hu hu'

theorem isMonomial_inv {f : K} (hf : C.IsMonomial f) : C.IsMonomial f⁻¹ := by
  obtain ⟨γ, a, b, hγ, hu⟩ := hf
  refine ⟨γ⁻¹, -a, -b, inv_ne_zero hγ, ?_⟩
  have : f⁻¹ / (algebraMap k K γ⁻¹ * (∏ i, C.x i ^ (-a) i) * ∏ j, C.x' j ^ (-b) j) =
      (f / (algebraMap k K γ * (∏ i, C.x i ^ a i) * ∏ j, C.x' j ^ b j))⁻¹ := by
    simp only [Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib, map_inv₀]
    rw [← mul_inv, ← mul_inv, inv_div_inv, inv_div]
  rw [this]; exact isUnitIn_inv hu

theorem mem_monomials_of_isMonomial {m : K} (hm : m ∈ C.R) (hM : C.IsMonomial m) :
    m ∈ monomials (principalIdeal (algebraMap k K C.ϖ * ∏ j, C.x' j)) C.R := by
  have hm0 := ne_zero_of_isMonomial C hM
  obtain ⟨γ, a, b, hγ, hu⟩ := hM
  have hxR : ∀ i, C.x i ∈ C.R := fun i => (boundaryCoord_mem_nonunitsIn C i).1
  have hx'R : ∀ j, C.x' j ∈ C.R := fun j => (frameCoord_mem_nonunitsIn C j).1
  have hϖR : algebraMap k K C.ϖ ∈ C.R := algebraMap_mem_of_le_one C.R C.ϖlt.le
  have hA := prod_boundaryCoord_zpow_ne_zero C a
  have hB := prod_frameCoord_zpow_ne_zero C b
  have d1 : ∃ N : ℕ, algebraMap k K C.ϖ ^ N / algebraMap k K γ ∈ C.R := by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (vk.pos_iff.2 hγ) C.ϖlt
    refine ⟨N, ?_⟩
    rw [← map_pow, ← map_div₀]
    exact algebraMap_mem_of_le_one C.R (by rw [map_div₀, map_pow]; exact (div_le_one₀ (vk.pos_iff.2 hγ)).2 hN.le)
  have d2 : ∃ N : ℕ, algebraMap k K C.ϖ ^ N / (∏ i, C.x i ^ a i) ∈ C.R := by
    obtain ⟨N, hN⟩ := exists_prod_pow_div_laurentMonomial_mem C.R (coordinateUnits C) (fun i => hxR i) a
    rw [laurentMonomial_coordinateUnits] at hN
    change (∏ i, C.x i) ^ N / _ ∈ C.R at hN
    refine ⟨N, ?_⟩
    have hP : (∏ i, C.x i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => C.x_ne i
    have : algebraMap k K C.ϖ ^ N / (∏ i, C.x i ^ a i) =
        (algebraMap k K C.ϖ / ∏ i, C.x i) ^ N * ((∏ i, C.x i) ^ N / ∏ i, C.x i ^ a i) := by
      rw [div_pow]; field_simp
    rw [this]; exact C.R.mul_mem (C.R.pow_mem C.x0 N) hN
  have d3 : ∃ N : ℕ, (∏ j, C.x' j) ^ N / (∏ j, C.x' j ^ b j) ∈ C.R := by
    obtain ⟨N, hN⟩ := exists_prod_pow_div_laurentMonomial_mem C.R (fun j => Units.mk0 (C.x' j) (frameCoord_ne_zero C j)) (fun j => hx'R j) b
    rw [laurentMonomial_of_ne_zero_eq_prod_zpow] at hN
    exact ⟨N, hN⟩
  have hzR : algebraMap k K C.ϖ * ∏ j, C.x' j ∈ C.R := C.R.mul_mem hϖR (C.R.prod_mem fun j _ => hx'R j)
  obtain ⟨N, hN⟩ := exists_mul_pow_div_mul_mem hϖR (C.R.prod_mem fun j _ => hx'R j) (exists_pow_div_mul_mem d1 d2) d3
  have hD : algebraMap k K γ * (∏ i, C.x i ^ a i) * ∏ j, C.x' j ^ b j ≠ 0 :=
    mul_ne_zero (mul_ne_zero ((map_ne_zero _).2 hγ) hA) hB
  generalize algebraMap k K γ * (∏ i, C.x i ^ a i) * ∏ j, C.x' j ^ b j = D at hu hN hD
  generalize algebraMap k K C.ϖ * ∏ j, C.x' j = z at hzR hN ⊢
  refine ⟨hm, hm0, fun f hf => ?_⟩
  obtain ⟨r, hr, rfl⟩ := (mem_span_singleton _ _ _).1 hf
  refine ⟨C.R.mul_mem hr hzR, N, (mem_span_singleton _ _ _).2 ⟨r ^ N * (z ^ N / D) * (m / D)⁻¹,
    C.R.mul_mem (C.R.mul_mem (C.R.pow_mem hr N) hN) hu.2.2, ?_⟩⟩
  rw [mul_pow]; field_simp

variable (hpr : ∀ a, ∀ f ∈ C.R, ∀ g ∈ C.R, f * g / C.x' a ∈ C.R → f / C.x' a ∈ C.R ∨ g / C.x' a ∈ C.R)
include hpr

theorem exists_isMonomial_factor_of_mul_eq_mul_list_prod : ∀ (l : List (Fin C.s)) (c : K), c ∈ C.R → ∀ f ∈ C.R, ∀ g ∈ C.R, f * g = c * (l.map C.x').prod →
    ∃ f0 ∈ C.R, ∃ g0 ∈ C.R, ∃ p, C.IsMonomial p ∧ f = f0 * p ∧ f0 * g0 = c := by
  intro l
  induction l with
  | nil =>
    intro c hc f hf g hg h
    exact ⟨f, hf, g, hg, 1, isMonomial_one C, (mul_one f).symm, by simpa using h⟩
  | cons j l ih =>
    intro c hc f hf g hg h
    have hj0 : C.x' j ≠ 0 := frameCoord_ne_zero C j
    have hPR : (l.map C.x').prod ∈ C.R := C.R.list_prod_mem (by
      intro z hz; obtain ⟨i, -, rfl⟩ := List.mem_map.1 hz; exact (frameCoord_mem_nonunitsIn C i).1)
    have hdiv : f * g / C.x' j = c * (l.map C.x').prod := by
      rw [h, List.map_cons, List.prod_cons]; field_simp
    rcases hpr j f hf g hg (by rw [hdiv]; exact C.R.mul_mem hc hPR) with h' | h'
    · obtain ⟨f0, hf0, g0, hg0, p, hp, hfp, hc'⟩ := ih c hc (f / C.x' j) h' g hg (by rw [← hdiv]; ring)
      exact ⟨f0, hf0, g0, hg0, p * C.x' j, isMonomial_mul C hp (isMonomial_frameCoord C j),
        by rw [← mul_assoc, ← hfp, div_mul_cancel₀ _ hj0], hc'⟩
    · exact ih c hc f hf (g / C.x' j) h' (by rw [← hdiv]; ring)

theorem exists_isMonomial_factor_of_mul_eq_mul_prod_pow : ∀ (N : ℕ) (c : K), c ∈ C.R → ∀ f ∈ C.R, ∀ g ∈ C.R, f * g = c * (∏ j, C.x' j) ^ N →
    ∃ f0 ∈ C.R, ∃ g0 ∈ C.R, ∃ p, C.IsMonomial p ∧ f = f0 * p ∧ f0 * g0 = c := by
  intro N
  induction N with
  | zero =>
    intro c hc f hf g hg h
    exact ⟨f, hf, g, hg, 1, isMonomial_one C, (mul_one f).symm, by simpa using h⟩
  | succ N ih =>
    intro c hc f hf g hg h
    have hPR : (∏ j, C.x' j) ∈ C.R := C.R.prod_mem fun j _ => (frameCoord_mem_nonunitsIn C j).1
    obtain ⟨f1, hf1, g1, hg1, p1, hp1, hfp1, h1⟩ := exists_isMonomial_factor_of_mul_eq_mul_list_prod C hpr (List.finRange C.s) (c * (∏ j, C.x' j) ^ N)
      (C.R.mul_mem hc (C.R.pow_mem hPR N)) f hf g hg (by rw [h, pow_succ, ← Fin.prod_univ_def, mul_assoc])
    obtain ⟨f0, hf0, g0, hg0, p0, hp0, hfp0, h0⟩ := ih c hc f1 hf1 g1 hg1 h1
    exact ⟨f0, hf0, g0, hg0, p0 * p1, isMonomial_mul C hp0 hp1, by rw [hfp1, hfp0, mul_assoc], h0⟩

theorem isMonomial_of_mem_monomials (hMonomialEqUnitMulTerm : LogCharts.MonomialEqUnitMulTerm vk) {m : K} (hmo : m ∈ monomials (principalIdeal (algebraMap k K C.ϖ * ∏ j, C.x' j)) C.R) :
    C.IsMonomial m := by
  obtain ⟨hm, hm0, hsub⟩ := hmo
  have hϖR : algebraMap k K C.ϖ ∈ C.R := algebraMap_mem_of_le_one C.R C.ϖlt.le
  have hϖ0 : algebraMap k K C.ϖ ≠ 0 := (map_ne_zero _).2 C.ϖne
  obtain ⟨-, N, hN⟩ := hsub ((mem_span_singleton _ _ _).2 ⟨1, C.R.one_mem, (one_mul _).symm⟩)
  obtain ⟨g, hg, hgm⟩ := (mem_span_singleton _ _ _).1 hN
  obtain ⟨f0, hf0, g0, hg0, p, hp, hmp, hfg⟩ := exists_isMonomial_factor_of_mul_eq_mul_prod_pow C hpr N (algebraMap k K C.ϖ ^ N) (C.R.pow_mem hϖR N) m hm g hg
    (by rw [mul_comm, ← hgm, mul_pow])
  have hf0M : f0 ∈ monomials (principalIdeal (algebraMap k K C.ϖ)) C.R := by
    have hne : f0 ≠ 0 := by
      rintro rfl; rw [zero_mul] at hfg; exact pow_ne_zero N hϖ0 hfg.symm
    refine ⟨hf0, hne, fun h hh => ?_⟩
    obtain ⟨r, hr, rfl⟩ := (mem_span_singleton _ _ _).1 hh
    exact ⟨C.R.mul_mem hr hϖR, N, (mem_span_singleton _ _ _).2 ⟨r ^ N * g0, C.R.mul_mem (C.R.pow_mem hr N) hg0,
      by rw [mul_pow, ← hfg]; ring⟩⟩
  obtain ⟨q, -, hq0, hU⟩ := hMonomialEqUnitMulTerm K (principalIdeal (algebraMap k K C.ϖ)) C.R C.pt (logCoordOfFramed C) f0 hf0M
  have hf0Mon : C.IsMonomial f0 := ⟨q.1, q.2, 0, hq0, by
    have : algebraMap k K q.1 * (∏ i, C.x i ^ q.2 i) * ∏ j, C.x' j ^ (0 : Fin C.s → ℤ) j = monomialTerm (logCoordOfFramed C).e q := by
      simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, mul_one]
      exact (congrArg (fun t => algebraMap k K q.1 * t) (laurentMonomial_coordinateUnits C q.2)).symm
    rw [this]; exact hU⟩
  rw [hmp]; exact isMonomial_mul C hf0Mon hp

end

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem isMonomial_properties_of_monomialEqUnitMulTerm (_hB : SpecLocalizationProperties vk) (_hP : LogCharts.DimensionFormulaPoint vk) (hMonomialEqUnitMulTerm : LogCharts.MonomialEqUnitMulTerm vk) (hFreeParameterPrime : LogCharts.FreeParameterPrime vk) :
    ∀ {K : Type u} [Field K] [Algebra k K] {η : SeminormPoint vk K} (C : FramedSemistableRing η), (∀ i, C.x i ∈ nonunitsIn C.R) ∧
    (∀ m ∈ C.R, C.IsMonomial m ↔ m ∈ monomials (principalIdeal (algebraMap k K C.ϖ * ∏ j, C.x' j)) C.R) ∧
    ((∀ f ∈ C.R, ∀ g ∈ C.R, C.IsMonomial (f * g) → C.IsMonomial f) ∧
      ∀ a, ∀ f ∈ C.R, ∀ g ∈ C.R, f * g / C.x' a ∈ C.R → f / C.x' a ∈ C.R ∨ g / C.x' a ∈ C.R) ∧
    (∀ f g, C.IsMonomial f → C.IsMonomial g → C.IsMonomial (f * g) ∧ C.IsMonomial f⁻¹ ∧ f ≠ 0) ∧
    ∀ {σ : Type} (τ : PowerSeriesHom vk K σ), IsDeformationMap τ → C.PreservesCoordinates τ → ∀ f, C.IsMonomial f → ScalesByUnit C.R τ f := by
  intro K _ _ η C
  have hpr : ∀ a, ∀ f ∈ C.R, ∀ g ∈ C.R, f * g / C.x' a ∈ C.R → f / C.x' a ∈ C.R ∨ g / C.x' a ∈ C.R := by
    intro a f hf g hg h
    have hy : (logCoordOfFramed C).y (Fin.natAdd C.c a) = C.x' a := Fin.append_right _ _ a
    have := hFreeParameterPrime K (principalIdeal (algebraMap k K C.ϖ)) C.R C.pt (logCoordOfFramed C) (Fin.natAdd C.c a) f hf g hg (by rw [hy]; exact h)
    rwa [hy] at this
  have h2 : ∀ m ∈ C.R, C.IsMonomial m ↔ m ∈ monomials (principalIdeal (algebraMap k K C.ϖ * ∏ j, C.x' j)) C.R :=
    fun m hm => ⟨mem_monomials_of_isMonomial C hm, isMonomial_of_mem_monomials C hpr hMonomialEqUnitMulTerm⟩
  refine ⟨boundaryCoord_mem_nonunitsIn C, h2, ⟨fun f hf g hg hfg => ?_, hpr⟩,
    fun f g hf hg => ⟨isMonomial_mul C hf hg, isMonomial_inv C hf, ne_zero_of_isMonomial C hf⟩, ?_⟩
  · obtain ⟨-, hne, hsub⟩ := (h2 _ (C.R.mul_mem hf hg)).1 hfg
    refine (h2 f hf).2 ⟨hf, left_ne_zero_of_mul hne, fun h hh => ?_⟩
    obtain ⟨hR, n, hn⟩ := hsub hh
    obtain ⟨r, hr, hrn⟩ := (mem_span_singleton _ _ _).1 hn
    exact ⟨hR, n, (mem_span_singleton _ _ _).2 ⟨r * g, C.R.mul_mem hr hg, by rw [hrn]; ring⟩⟩
  · intro σ τ hτ hK f ⟨γ, a, b, hγ, hu⟩
    have hD : algebraMap k K γ * (∏ i, C.x i ^ a i) * ∏ j, C.x' j ^ b j ≠ 0 :=
      mul_ne_zero (mul_ne_zero ((map_ne_zero _).2 hγ) (prod_boundaryCoord_zpow_ne_zero C a)) (prod_frameCoord_zpow_ne_zero C b)
    have hf : f = (f / (algebraMap k K γ * (∏ i, C.x i ^ a i) * ∏ j, C.x' j ^ b j)) *
        (algebraMap k K γ * (∏ i, C.x i ^ a i) * ∏ j, C.x' j ^ b j) := (div_mul_cancel₀ f hD).symm
    rw [hf]
    exact scalesByUnit_mul (scalesByUnit_of_isUnitIn hτ hK.1 hu) (scalesByUnit_mul (scalesByUnit_mul (scalesByUnit_algebraMap C.R τ γ)
      (scalesByUnit_prod _ _ fun i _ => scalesByUnit_zpow (C.x_ne i) (hK.2.1 i) (a i)))
      (scalesByUnit_prod _ _ fun j _ => scalesByUnit_zpow (frameCoord_ne_zero C j) (hK.2.2 j) (b j)))

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SemistableChartLogCoordinates

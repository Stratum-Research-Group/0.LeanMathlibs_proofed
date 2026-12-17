import Desingularization.SemistableReduction.LogChartAlgebra.LocalToricStructure
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalStructure
import Desingularization.SemistableReduction.LogChartAlgebra.TaylorMapAtPoint
import Desingularization.SemistableReduction.LogChartAlgebra.TaylorMonomialDivisor
import Desingularization.CommutativeAlgebra.Saturation
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution
namespace IntegralUnitSeries
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def IsMulIntegralUnitSeries {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K) (x : K) : Prop :=
  ∃ U : MvPowerSeries σ ℤ, constantCoeff U = 1 ∧ τ x = C x * MvPowerSeries.map (Int.castRingHom K) U

theorem isMulIntegralUnitSeries_one {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K) : IsMulIntegralUnitSeries τ 1 :=
  ⟨1, map_one _, by rw [map_one, map_one, map_one, one_mul]⟩

theorem isMulIntegralUnitSeries_mul {σ : Type} {τ : K →ₐ[k] MvPowerSeries σ K} {x y : K} (hx : IsMulIntegralUnitSeries τ x) (hy : IsMulIntegralUnitSeries τ y) :
    IsMulIntegralUnitSeries τ (x * y) := by
  obtain ⟨U, hU, hx⟩ := hx
  obtain ⟨V, hV, hy⟩ := hy
  refine ⟨U * V, by rw [map_mul, hU, hV, one_mul], ?_⟩
  rw [map_mul, hx, hy, map_mul, map_mul]; ring

theorem isMulIntegralUnitSeries_inv {σ : Type} {τ : K →ₐ[k] MvPowerSeries σ K} {x : K} (hx0 : x ≠ 0) (hx : IsMulIntegralUnitSeries τ x) :
    IsMulIntegralUnitSeries τ x⁻¹ := by
  obtain ⟨U, hU, hx⟩ := hx
  refine ⟨invOfUnit U 1, by rw [constantCoeff_invOfUnit, inv_one, Units.val_one], ?_⟩
  have h1 : τ x⁻¹ * τ x = 1 := by rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
  have h2 : MvPowerSeries.map (Int.castRingHom K) U * MvPowerSeries.map (Int.castRingHom K) (invOfUnit U 1) = 1 := by
    rw [← map_mul, mul_invOfUnit U 1 (by rw [hU, Units.val_one]), map_one]
  have h3 : (C x : MvPowerSeries σ K) * C x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
  linear_combination (-(τ x⁻¹)) * h3 + (-(τ x⁻¹) * C x * C x⁻¹) * h2 +
    (C x⁻¹ * MvPowerSeries.map (Int.castRingHom K) (invOfUnit U 1)) * h1 +
    (-(C x⁻¹) * MvPowerSeries.map (Int.castRingHom K) (invOfUnit U 1) * τ x⁻¹) * hx

theorem isMulIntegralUnitSeries_pow {σ : Type} {τ : K →ₐ[k] MvPowerSeries σ K} {x : K} (hx : IsMulIntegralUnitSeries τ x) (n : ℕ) :
    IsMulIntegralUnitSeries τ (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isMulIntegralUnitSeries_one τ
  | succ n ih => rw [pow_succ]; exact isMulIntegralUnitSeries_mul ih hx

theorem isMulIntegralUnitSeries_zpow {σ : Type} {τ : K →ₐ[k] MvPowerSeries σ K} {x : K} (hx0 : x ≠ 0) (hx : IsMulIntegralUnitSeries τ x) (n : ℤ) :
    IsMulIntegralUnitSeries τ (x ^ n) := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact isMulIntegralUnitSeries_pow hx n
  | negSucc n => rw [zpow_negSucc]; exact isMulIntegralUnitSeries_inv (pow_ne_zero _ hx0) (isMulIntegralUnitSeries_pow hx _)

theorem isMulIntegralUnitSeries_prod {σ : Type} {τ : K →ₐ[k] MvPowerSeries σ K} {ι : Type} (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, IsMulIntegralUnitSeries τ (f i)) : IsMulIntegralUnitSeries τ (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isMulIntegralUnitSeries_one τ
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isMulIntegralUnitSeries_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isMulIntegralUnitSeries_laurentMonomial {σ : Type} {τ : K →ₐ[k] MvPowerSeries σ K} {r : ℕ} (e : Fin r → Kˣ) (v : Fin r → σ)
    (he : ∀ i, τ (e i) = C (e i : K) * (1 + C 1 * X (v i))) (a : Fin r → ℤ) : IsMulIntegralUnitSeries τ (laurentMonomial e a) := by
  have hm : laurentMonomial e a = ∏ i, ((e i : K) ^ a i) := by
    unfold laurentMonomial; rw [Units.coe_prod]; simp only [Units.val_zpow_eq_zpow_val]
  rw [hm]
  refine isMulIntegralUnitSeries_prod _ _ fun i _ => isMulIntegralUnitSeries_zpow (e i).ne_zero ?_ (a i)
  refine ⟨1 + X (v i), by simp, ?_⟩
  rw [he i, map_add, map_one, map_one, one_mul]
  congr 2
  ext d; simp

theorem hasCoeffsIn_of_isMulIntegralUnitSeries {σ : Type} {τ : K →ₐ[k] MvPowerSeries σ K} {x : K} (hx : IsMulIntegralUnitSeries τ x) (D : Subalgebra k K)
    (hxD : x ∈ D) : HasCoeffsIn (D : Set K) (τ x) := by
  obtain ⟨U, -, hx⟩ := hx
  intro d
  rw [hx, coeff_C_mul, coeff_map]
  exact D.mul_mem hxD (by simp)

theorem hasCoeffsIn_spanIn_singleton {σ : Type} {τ : K →ₐ[k] MvPowerSeries σ K} {x : K} (hx : IsMulIntegralUnitSeries τ x)
    (R : Subalgebra k K) : HasCoeffsIn (Desingularization.LogRegularModels.spanIn R {x}) (τ x) := by
  obtain ⟨U, -, hx⟩ := hx
  intro d
  rw [hx, coeff_C_mul, coeff_map]
  show _ ∈ Submodule.span R {x}
  refine Submodule.mem_span_singleton.mpr ⟨⟨((MvPowerSeries.coeff d U : ℤ) : K), R.intCast_mem _⟩, ?_⟩
  rw [Subalgebra.smul_def, smul_eq_mul, mul_comm]; simp

def IsCoeffStable {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K) (X : Set K) : Prop := ∀ g ∈ X, HasCoeffsIn X (τ g)

theorem hasCoeffsIn_of_isLocalizationOf {σ : Type} {τ : K →ₐ[k] MvPowerSeries σ K} {P S : Subalgebra k K} (hPS : IsLocalizationOf P S)
    (hP : ∀ p ∈ P, HasCoeffsIn (S : Set K) (τ p)) (h0 : ∀ f, constantCoeff (τ f) = f) :
    ∀ x ∈ S, HasCoeffsIn (S : Set K) (τ x) := by
  intro x hx
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hPS.2 x hx
  refine RescaledTaylorMaps.hasCoeffsIn_of_mul_eq S (τ (a / b)) (τ b) (τ a) (hP b hb) (hP a ha) (by rw [h0]; exact hbu) ?_
  rw [← map_mul, div_mul_cancel₀ _ hbu.2.1]

theorem hasCoeffsIn_spanIn_mul {σ : Type} {R : Subalgebra k K} {X : Set K} {F G : MvPowerSeries σ K}
    (hF : HasCoeffsIn (R : Set K) F) (hG : HasCoeffsIn (Desingularization.LogRegularModels.spanIn R X) G) : HasCoeffsIn (Desingularization.LogRegularModels.spanIn R X) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun p _ => ?_
  have : coeff p.1 F * coeff p.2 G = (⟨coeff p.1 F, hF p.1⟩ : R) • coeff p.2 G := by
    rw [Subalgebra.smul_def, smul_eq_mul]
  rw [this]; exact Submodule.smul_mem _ _ (hG p.2)

theorem isCoeffStable_spanIn {σ : Type} {τ : K →ₐ[k] MvPowerSeries σ K} {R : Subalgebra k K} {X : Set K}
    (hR : ∀ x ∈ R, HasCoeffsIn (R : Set K) (τ x)) (hX : ∀ s ∈ X, HasCoeffsIn (Desingularization.LogRegularModels.spanIn R X) (τ s)) :
    IsCoeffStable τ (Desingularization.LogRegularModels.spanIn R X) := by
  intro g hg
  have hg' : g ∈ Submodule.span R X := hg
  clear hg
  induction hg' using Submodule.span_induction with
  | mem x hx => exact hX x hx
  | zero => intro d; rw [map_zero, map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => intro d; rw [map_add, map_add]; exact Submodule.add_mem _ (hx d) (hy d)
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
    exact hasCoeffsIn_spanIn_mul (hR _ r.2) hx

theorem isCoeffStable_spanIn_mul {σ : Type} {τ : K →ₐ[k] MvPowerSeries σ K} {R : Subalgebra k K} {X Y : Set K}
    (hR : ∀ x ∈ R, HasCoeffsIn (R : Set K) (τ x)) (hX : IsCoeffStable τ X) (hY : IsCoeffStable τ Y) :
    IsCoeffStable τ (Desingularization.LogRegularModels.spanIn R {f | ∃ a ∈ X, ∃ b ∈ Y, f = a * b}) := by
  classical
  refine isCoeffStable_spanIn hR ?_
  rintro _ ⟨a, ha, b, hb, rfl⟩ d
  rw [map_mul, coeff_mul]
  refine Submodule.sum_mem _ fun p _ => Submodule.subset_span ⟨_, hX a ha p.1, _, hY b hb p.2, rfl⟩

theorem isCoeffStable_one {σ : Type} {τ : K →ₐ[k] MvPowerSeries σ K} {R : Subalgebra k K}
    (hR : ∀ x ∈ R, HasCoeffsIn (R : Set K) (τ x)) : IsCoeffStable τ ((1 : Submodule R K) : Set K) := by
  rintro g hg d
  obtain ⟨y, rfl⟩ := Submodule.mem_one.mp hg
  exact Submodule.mem_one.mpr ⟨⟨_, hR _ y.2 d⟩, rfl⟩

open scoped Pointwise in
theorem isCoeffStable_pow {σ : Type} {τ : K →ₐ[k] MvPowerSeries σ K} {R : Subalgebra k K}
    (hR : ∀ x ∈ R, HasCoeffsIn (R : Set K) (τ x)) (M : Submodule R K) (hM : IsCoeffStable τ (M : Set K)) (n : ℕ) :
    IsCoeffStable τ ((M ^ n : Submodule R K) : Set K) := by
  induction n with
  | zero => rw [pow_zero]; exact isCoeffStable_one hR
  | succ n ih =>
    rw [pow_succ, Submodule.mul_eq_span_mul_set]
    have : ((M ^ n : Submodule R K) : Set K) * (M : Set K) =
        {f | ∃ a ∈ ((M ^ n : Submodule R K) : Set K), ∃ b ∈ (M : Set K), f = a * b} := by
      ext f; simp only [Set.mem_mul, Set.mem_setOf_eq]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
      · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
    rw [this]
    exact isCoeffStable_spanIn_mul hR ih hM

theorem spanIn_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) (X : Set K) : Desingularization.LogRegularModels.spanIn S (Desingularization.LogRegularModels.spanIn R X) = Desingularization.LogRegularModels.spanIn S X := by
  apply le_antisymm (α := Set K)
  · show (Submodule.span S (Desingularization.LogRegularModels.spanIn R X) : Set K) ⊆ Submodule.span S X
    refine Submodule.span_le.mpr fun x hx => ?_
    have hx' : x ∈ Submodule.span R X := hx
    clear hx
    induction hx' using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact Submodule.zero_mem _
    | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
    | smul r y _ hy =>
      have : (r • y : K) = (⟨(r : K), h r.2⟩ : S) • y := by rw [Subalgebra.smul_def, Subalgebra.smul_def]
      rw [this]; exact Submodule.smul_mem _ _ hy
  · exact Submodule.span_mono (Submodule.subset_span (R := R) (s := X))

theorem spanIn_mono {R : Subalgebra k K} {X Y : Set K} (h : X ⊆ Y) : Desingularization.LogRegularModels.spanIn R X ⊆ Desingularization.LogRegularModels.spanIn R Y :=
  Submodule.span_mono h

theorem subset_spanIn {R : Subalgebra k K} (X : Set K) : X ⊆ Desingularization.LogRegularModels.spanIn R X := Submodule.subset_span

theorem mem_of_pow_eq_sum {O : Subalgebra k K} (hO : IsValuationSubalgebra O) {y : K} {n : ℕ} (hn : 0 < n) (d : ℕ → K)
    (hd : ∀ i < n, d i ∈ O) (hy : y ^ n = ∑ i ∈ Finset.range n, d i * y ^ i) : y ∈ O := by
  rcases hO y with h | h
  · exact h
  · by_cases hy0 : y = 0
    · rw [hy0]; exact O.zero_mem
    have key : y = ∑ i ∈ Finset.range n, d i * y⁻¹ ^ (n - 1 - i) := by
      have e1 : y = y ^ n * y⁻¹ ^ (n - 1) := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        rw [Nat.add_sub_cancel, pow_succ, mul_comm (y ^ m) y, mul_assoc, ← mul_pow, mul_inv_cancel₀ hy0,
          one_pow, mul_one]
      calc y = y ^ n * y⁻¹ ^ (n - 1) := e1
        _ = (∑ i ∈ Finset.range n, d i * y ^ i) * y⁻¹ ^ (n - 1) := by rw [hy]
        _ = _ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' : i < n := Finset.mem_range.mp hi
          obtain ⟨j, hj⟩ : ∃ j, n - 1 = i + j := ⟨n - 1 - i, by omega⟩
          rw [mul_assoc, hj, show i + j - i = j by omega, pow_add, ← mul_assoc (y ^ i), ← mul_pow,
            mul_inv_cancel₀ hy0, one_pow, one_mul]
    rw [key]
    exact O.sum_mem fun i hi => O.mul_mem (hd i (Finset.mem_range.mp hi)) (O.pow_mem h _)

theorem exists_mul_mem_of_isIntegral (hB : SubalgebraSpectrumProperties k) {A₀ D : Subalgebra k K} (hD : IsNormal D) (U : Set K) (hU1 : (1 : K) ∈ U)
    (hUm : ∀ a ∈ U, ∀ b ∈ U, a * b ∈ U) (hUD : U ⊆ D) (hA : ∀ c ∈ A₀, ∃ u ∈ U, u * c ∈ D)
    {x : K} (hx : IsIntegral A₀ x) : ∃ u ∈ U, u * x ∈ D := by
  classical
  obtain ⟨p, hpm, hpx⟩ := hx
  have hc : ∀ i, ∃ u ∈ U, u * (p.coeff i : K) ∈ D := fun i => hA _ (p.coeff i).2
  choose uf huU huD using hc
  have hprodU : ∀ s : Finset ℕ, ∏ i ∈ s, uf i ∈ U := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty]; exact hU1
    | insert a s ha ih => rw [Finset.prod_insert ha]; exact hUm _ (huU a) _ ih
  obtain ⟨u, hu⟩ : ∃ u, u = ∏ i ∈ Finset.range p.natDegree, uf i := ⟨_, rfl⟩
  have huU' : u ∈ U := hu ▸ hprodU _
  refine ⟨u, huU', hD _ ?_⟩
  have hsum : x ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree, (p.coeff i : K) * x ^ i = 0 := by
    have := hpx
    rw [hpm.as_sum] at this
    simpa [Polynomial.eval₂_finsetSum] using this
  refine hB.normal_val.mpr fun O hO hDO => ?_
  rcases Nat.eq_zero_or_pos p.natDegree with hn | hn
  · exfalso; rw [hn] at hsum; simp at hsum
  refine mem_of_pow_eq_sum hO hn (fun i => -((p.coeff i : K) * u ^ (p.natDegree - i))) (fun i hi => ?_) ?_
  · apply hDO; apply D.neg_mem
    have hu2 : u = uf i * ∏ j ∈ (Finset.range p.natDegree).erase i, uf j := by
      rw [hu, Finset.mul_prod_erase (Finset.range p.natDegree) uf (Finset.mem_range.mpr hi)]
    obtain ⟨m, hm⟩ : ∃ m, p.natDegree - i = m + 1 := ⟨p.natDegree - i - 1, by omega⟩
    have e : (p.coeff i : K) * u ^ (m + 1) = (uf i * (p.coeff i : K)) *
        ((∏ j ∈ (Finset.range p.natDegree).erase i, uf j) * u ^ m) := by
      calc (p.coeff i : K) * u ^ (m + 1) = (p.coeff i : K) * u ^ m * u := by ring
        _ = (p.coeff i : K) * u ^ m * (uf i * ∏ j ∈ (Finset.range p.natDegree).erase i, uf j) := by
          rw [← hu2]
        _ = _ := by ring
    rw [hm, e]
    refine D.mul_mem (huD i) (D.mul_mem (D.prod_mem fun j _ => hUD (huU j)) (D.pow_mem (hUD huU') _))
  · have hx' := eq_neg_of_add_eq_zero_left hsum
    rw [mul_pow, hx', mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < p.natDegree := Finset.mem_range.mp hi
    have : u ^ p.natDegree = u ^ (p.natDegree - i) * u ^ i := by rw [← pow_add]; congr 1; omega
    rw [this, mul_pow]; ring

theorem le_of_isLocalizationOf_of_dominates {A R₀ R' R₁ : Subalgebra k K} (hA : IsLocalizationOf A R₀) (h0 : R₀ ≤ R') (hA1 : A ≤ R₁)
    (hd : Desingularization.LogRegularModels.Dominates R' R₁) : R₀ ≤ R₁ := by
  intro x hx
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hA.2 x hx
  have hb1 : Desingularization.LogRegularModels.IsUnitIn R₁ b := by
    by_contra hn
    have h2 := hd.2 (show b ∈ Desingularization.LogRegularModels.nonUnits R₁ from ⟨hA1 hb, hn⟩)
    exact h2.2 ⟨h0 hbu.1, hbu.2.1, h0 hbu.2.2⟩
  rw [div_eq_mul_inv]; exact R₁.mul_mem (hA1 ha) hb1.2.2

theorem dominates_trans {R₀ R₁ R₂ : Subalgebra k K} (h2 : Desingularization.LogRegularModels.Dominates R₂ R₁) (h1 : Desingularization.LogRegularModels.Dominates R₁ R₀) :
    Desingularization.LogRegularModels.Dominates R₂ R₀ := ⟨le_trans h1.1 h2.1, fun _ hx => h2.2 (h1.2 hx)⟩

end IntegralUnitSeries
end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution

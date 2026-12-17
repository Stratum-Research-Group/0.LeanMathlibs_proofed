import Desingularization.WeakFactorization.MonomialTowers.TowerComposition.LogLaurentMonomials
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalProperties
import Desingularization.SemistableReduction.SeriesFamilies.LaurentMonomial
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers.TowerComposition
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra MvPowerSeries

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem coeff_single_one_mul {σ : Type} (s : σ) (F G : MvPowerSeries σ K) :
    coeff (Finsupp.single s 1) (F * G) = constantCoeff F * coeff (Finsupp.single s 1) G +
      coeff (Finsupp.single s 1) F * constantCoeff G := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  simp [Finset.Nat.antidiagonal_succ]

theorem mapsToUnitMultiple_of_isUnitIn {R : Subalgebra k K} {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K)
    (h0 : ∀ f, constantCoeff (τ f) = f) (hk : ∀ f ∈ R, Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn (R : Set K) (τ f)) {v : K} (hv : _root_.Desingularization.LogRegularModels.IsUnitIn R v) :
    Desingularization.SemistableReduction.BallFamilies.MapsToUnitMultiple (R : Set K) τ v := by
  refine ⟨C v⁻¹ * τ v, fun d => ?_, ?_, ?_⟩
  · rw [coeff_C_mul]
    exact R.mul_mem hv.2.2 (hk v hv.1 d)
  · rw [map_mul, constantCoeff_C, h0, inv_mul_cancel₀ hv.2.1]
  · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hv.2.1, map_one, one_mul]

theorem coeff_mem_spanIn_of_mapsToUnitMultiple {R : Subalgebra k K} {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K)
    (hk : ∀ f ∈ R, Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn (R : Set K) (τ f)) {S : Set K} (hS : ∀ m ∈ S, Desingularization.SemistableReduction.BallFamilies.MapsToUnitMultiple (R : Set K) τ m) :
    ∀ f ∈ _root_.Desingularization.LogRegularModels.spanIn R S, ∀ d, coeff d (τ f) ∈ _root_.Desingularization.LogRegularModels.spanIn R S := by
  classical
  intro f hf
  change f ∈ Submodule.span R S at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    intro d
    obtain ⟨u, hu, -, he⟩ := hS x hx
    rw [he, coeff_C_mul, mul_comm]
    exact Submodule.smul_mem (Submodule.span R S) (⟨coeff d u, hu d⟩ : R) (Submodule.subset_span hx)
  | zero =>
    intro d
    simp only [map_zero]
    exact (Submodule.span R S).zero_mem
  | add x y _ _ hx hy =>
    intro d
    rw [map_add, map_add]
    exact (Submodule.span R S).add_mem (hx d) (hy d)
  | smul r x _ hx =>
    intro d
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul, coeff_mul]
    refine Submodule.sum_mem _ fun p _ => ?_
    exact Submodule.smul_mem (Submodule.span R S) (⟨coeff p.1 (τ r), hk r r.2 p.1⟩ : R) (hx p.2)

end

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
variable {K : Type u} [Field K] [Algebra k K]

private theorem hasCoeffsIn_one_aux {R : Subalgebra k K} {σ : Type} :
    Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn (R : Set K) (1 : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_one]
  split_ifs
  · exact R.one_mem
  · exact R.zero_mem

private theorem hasCoeffsIn_mul_aux {R : Subalgebra k K} {σ : Type} {u w : MvPowerSeries σ K}
    (hu : Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn (R : Set K) u)
    (hw : Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn (R : Set K) w) :
    Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn (R : Set K) (u * w) := by
  classical
  intro d
  rw [coeff_mul]
  exact R.sum_mem fun p _ => R.mul_mem (hu p.1) (hw p.2)

private theorem hasCoeffsIn_of_mul_eq_one_aux {R : Subalgebra k K} {σ : Type} {u H : MvPowerSeries σ K}
    (hu : Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn (R : Set K) u)
    (hu0 : constantCoeff u = 1) (hH : H * u = 1) :
    Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn (R : Set K) H := by
  let u' : MvPowerSeries σ R := fun d => ⟨coeff d u, hu d⟩
  have hmap : MvPowerSeries.map (R.val : R →+* K) u' = u := by
    ext d
    rw [coeff_map]
    rfl
  have hc : constantCoeff u' = 1 := Subtype.ext (by
    change coeff 0 u = 1
    rw [coeff_zero_eq_constantCoeff_apply, hu0])
  have hunit : IsUnit u' := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, hc]
    exact isUnit_one
  obtain ⟨v, hv⟩ := hunit
  have h1 : u * MvPowerSeries.map (R.val : R →+* K) (↑v⁻¹ : MvPowerSeries σ R) = 1 := by
    rw [← hmap, ← map_mul, ← hv, Units.mul_inv, map_one]
  have hH' : H = MvPowerSeries.map (R.val : R →+* K) (↑v⁻¹ : MvPowerSeries σ R) := by
    calc H = H * (u * MvPowerSeries.map (R.val : R →+* K) (↑v⁻¹ : MvPowerSeries σ R)) := by
          rw [h1, mul_one]
      _ = MvPowerSeries.map (R.val : R →+* K) (↑v⁻¹ : MvPowerSeries σ R) := by
          rw [← mul_assoc, hH, one_mul]
  intro d
  rw [hH', coeff_map]
  exact (coeff d (↑v⁻¹ : MvPowerSeries σ R)).2

private theorem mapsToUnitMultiple_one_aux {R : Subalgebra k K} {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K) :
    Desingularization.SemistableReduction.BallFamilies.MapsToUnitMultiple (R : Set K) τ 1 :=
  ⟨1, hasCoeffsIn_one_aux, map_one _, by rw [map_one, map_one, one_mul]⟩

private theorem mapsToUnitMultiple_mul_aux {R : Subalgebra k K} {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K) {a b : K}
    (ha : Desingularization.SemistableReduction.BallFamilies.MapsToUnitMultiple (R : Set K) τ a)
    (hb : Desingularization.SemistableReduction.BallFamilies.MapsToUnitMultiple (R : Set K) τ b) :
    Desingularization.SemistableReduction.BallFamilies.MapsToUnitMultiple (R : Set K) τ (a * b) := by
  obtain ⟨u, hu, hu0, hua⟩ := ha
  obtain ⟨w, hw, hw0, hwb⟩ := hb
  refine ⟨u * w, hasCoeffsIn_mul_aux hu hw, by rw [map_mul, hu0, hw0, one_mul], ?_⟩
  rw [map_mul, hua, hwb, map_mul]
  ring

private theorem mapsToUnitMultiple_pow_aux {R : Subalgebra k K} {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K) {a : K}
    (ha : Desingularization.SemistableReduction.BallFamilies.MapsToUnitMultiple (R : Set K) τ a) (n : ℕ) :
    Desingularization.SemistableReduction.BallFamilies.MapsToUnitMultiple (R : Set K) τ (a ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact mapsToUnitMultiple_one_aux τ
  | succ n ih => rw [pow_succ]; exact mapsToUnitMultiple_mul_aux τ ih ha

private theorem mapsToUnitMultiple_inv_aux {R : Subalgebra k K} {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K)
    (h0 : ∀ f, constantCoeff (τ f) = f) {x : K} (hx : x ≠ 0)
    (h : Desingularization.SemistableReduction.BallFamilies.MapsToUnitMultiple (R : Set K) τ x) :
    Desingularization.SemistableReduction.BallFamilies.MapsToUnitMultiple (R : Set K) τ x⁻¹ := by
  obtain ⟨u, hu, hu0, hxu⟩ := h
  have hprod : τ x⁻¹ * τ x = 1 := by rw [← map_mul, inv_mul_cancel₀ hx, map_one]
  refine ⟨τ x⁻¹ * C x, ?_, ?_, ?_⟩
  · apply hasCoeffsIn_of_mul_eq_one_aux hu hu0
    rw [mul_assoc, ← hxu, hprod]
  · rw [map_mul, h0, constantCoeff_C, inv_mul_cancel₀ hx]
  · rw [← mul_assoc, mul_comm (C x⁻¹), mul_assoc, ← map_mul, inv_mul_cancel₀ hx, map_one, mul_one]

private theorem mapsToUnitMultiple_zpow_aux {R : Subalgebra k K} {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K)
    (h0 : ∀ f, constantCoeff (τ f) = f) {x : K} (hx : x ≠ 0)
    (h : Desingularization.SemistableReduction.BallFamilies.MapsToUnitMultiple (R : Set K) τ x) (n : ℤ) :
    Desingularization.SemistableReduction.BallFamilies.MapsToUnitMultiple (R : Set K) τ (x ^ n) := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact mapsToUnitMultiple_pow_aux τ h n
  | negSucc n =>
    rw [zpow_negSucc]
    exact mapsToUnitMultiple_inv_aux τ h0 (pow_ne_zero _ hx) (mapsToUnitMultiple_pow_aux τ h (n + 1))

theorem monomial_mem_span_of_mul_free_coordinate {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hpt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R) (L : _root_.Desingularization.LogRegularModels.LogCoordinates R (π R)) {S : Set K}
    (hS : S ⊆ _root_.Desingularization.LogRegularModels.monomials π R) (a : Fin L.r → ℕ) (t : Fin L.c) (h : _root_.Desingularization.WeakFactorization.MonomialTowers.monomial L a * L.y t ∈ _root_.Desingularization.LogRegularModels.spanIn R S) :
    _root_.Desingularization.WeakFactorization.MonomialTowers.monomial L a ∈ _root_.Desingularization.LogRegularModels.spanIn R S := by
  classical
  obtain ⟨τ, h0, hT, hk⟩ :=
    ((LogCharts.LogChartProperties.existsUniqueTaylorMapAtPoint k) K π R hpt L).1 1
  have hk' := hk R.one_mem
  obtain ⟨he, hy, -⟩ := hT
  have hPe : ∀ i, Desingularization.SemistableReduction.BallFamilies.MapsToUnitMultiple (R : Set K) τ (L.e i : K) := by
    intro i
    refine ⟨1 + C 1 * X (Sum.inl i), ?_, by simp, he i⟩
    intro d
    rw [map_add, coeff_C_mul, coeff_X, one_mul]
    refine R.add_mem (hasCoeffsIn_one_aux d) ?_
    split_ifs
    · exact R.one_mem
    · exact R.zero_mem
  have hPL : ∀ b : Fin L.r → ℤ, Desingularization.SemistableReduction.BallFamilies.MapsToUnitMultiple (R : Set K) τ
      ((∏ i, L.e i ^ b i : Kˣ) : K) := by
    intro b
    rw [Units.coe_prod]
    refine Finset.prod_induction _ _ (fun _ _ => mapsToUnitMultiple_mul_aux τ) (mapsToUnitMultiple_one_aux τ) ?_
    intro i _
    rw [Units.val_zpow_eq_zpow_val]
    exact mapsToUnitMultiple_zpow_aux τ h0 (Units.ne_zero _) (hPe i) (b i)
  have hS' : ∀ m ∈ S, Desingularization.SemistableReduction.BallFamilies.MapsToUnitMultiple (R : Set K) τ m := by
    intro m hm
    obtain ⟨b, -, hb⟩ :=
      (LogCharts.LogChartProperties.monomialDivisorUnitTimesMonomial k) K π R hpt L m (hS hm)
    have hne : LogCharts.laurentMonomial L.e b ≠ 0 := by
      unfold LogCharts.laurentMonomial
      exact Units.ne_zero _
    have hL : Desingularization.SemistableReduction.BallFamilies.MapsToUnitMultiple (R : Set K) τ
        (LogCharts.laurentMonomial L.e b) := by
      unfold LogCharts.laurentMonomial
      exact hPL b
    have := mapsToUnitMultiple_mul_aux τ (mapsToUnitMultiple_of_isUnitIn τ h0 hk' hb) hL
    rwa [div_mul_cancel₀ _ hne] at this
  have hM : Desingularization.SemistableReduction.BallFamilies.MapsToUnitMultiple (R : Set K) τ
      (_root_.Desingularization.WeakFactorization.MonomialTowers.monomial L a) := by
    unfold _root_.Desingularization.WeakFactorization.MonomialTowers.monomial
    exact Finset.prod_induction _ _ (fun _ _ => mapsToUnitMultiple_mul_aux τ) (mapsToUnitMultiple_one_aux τ)
      (fun i _ => mapsToUnitMultiple_pow_aux τ (hPe i) (a i))
  set M := _root_.Desingularization.WeakFactorization.MonomialTowers.monomial L a with hMdef
  have hc := coeff_mem_spanIn_of_mapsToUnitMultiple τ hk' hS' _ h (Finsupp.single (Sum.inr (Sum.inl t)) 1)
  obtain ⟨u, hu, -, hMu⟩ := hM
  rw [map_mul, coeff_single_one_mul, h0, h0, hMu, hy t, coeff_C_mul] at hc
  have hys : coeff (Finsupp.single (Sum.inr (Sum.inl t) : Fin L.r ⊕ Fin L.c ⊕ Fin L.d) 1)
      (C (L.y t) + C 1 * X (Sum.inr (Sum.inl t))) = 1 := by
    simp [coeff_X, coeff_C]
  rw [hys] at hc
  set c := coeff (Finsupp.single (Sum.inr (Sum.inl t) : Fin L.r ⊕ Fin L.c ⊕ Fin L.d) 1) u with hcdef
  have hcR : c ∈ R := hu _
  have hyn : L.y t ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
    rw [L.maxl]
    exact Submodule.subset_span (Or.inr ⟨t, rfl⟩)
  have hunit : _root_.Desingularization.LogRegularModels.IsUnitIn R (1 + c * L.y t) := by
    have hmem : 1 + c * L.y t ∈ R := R.add_mem R.one_mem (R.mul_mem hcR hyn.1)
    by_contra hnu
    have h1 : 1 + c * L.y t ∈ _root_.Desingularization.LogRegularModels.nonUnits R := ⟨hmem, hnu⟩
    have h2 : (1 : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
      rw [L.maxl] at h1 hyn ⊢
      change _ ∈ Submodule.span R _ at h1 hyn ⊢
      have h3 := Submodule.sub_mem _ h1 (Submodule.smul_mem _ (⟨c, hcR⟩ : R) hyn)
      rw [Subalgebra.smul_def, smul_eq_mul] at h3
      simpa using h3
    exact h2.2 ⟨R.one_mem, one_ne_zero, by simpa using R.one_mem⟩
  have hc' : (1 + c * L.y t) * M ∈ _root_.Desingularization.LogRegularModels.spanIn R S := by
    convert hc using 1
    ring
  change _ ∈ Submodule.span R S at hc' ⊢
  have h4 := Submodule.smul_mem (Submodule.span R S) (⟨(1 + c * L.y t)⁻¹, hunit.2.2⟩ : R) hc'
  rw [Subalgebra.smul_def, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hunit.2.1, one_mul] at h4
  exact h4

theorem monomialHull_eq_span_presentation : MonomialHullEq k := by
  intro K _ _ X π II R P hX hR
  have hpt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R :=
    NormalizedBlowupModelProperties.isPoint_of_mem_variety hX.1 hR
  obtain ⟨Lc, hLc, n, unit, -, I0, Is, hII, -⟩ := P
  have hyR : ∀ i, Lc.y i ∈ R := fun i => by
    have hi : Lc.y i ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
      rw [Lc.maxl]
      exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
    exact hi.1
  have hS0m : _root_.Desingularization.WeakFactorization.MonomialTowers.monomial Lc '' (I0 ∪ ⋃ j, Is j) ⊆
      _root_.Desingularization.LogRegularModels.monomials π R := by
    rintro _ ⟨a, -, rfl⟩
    exact logMonomial_mem_monomials hX hR Lc hLc a
  unfold monomialHull
  apply Set.Subset.antisymm
  · refine Set.biInter_subset_of_mem ⟨hS0m, ?_⟩
    rw [hII]
    intro z hz
    change z ∈ Submodule.span R _ at hz
    change z ∈ Submodule.span R (_root_.Desingularization.WeakFactorization.MonomialTowers.monomial Lc '' (I0 ∪ ⋃ j, Is j))
    refine (Submodule.span_le.mpr ?_) hz
    rintro x (⟨a, ha, rfl⟩ | hx)
    · exact Submodule.subset_span ⟨a, Or.inl ha, rfl⟩
    · obtain ⟨j, a, ha, rfl⟩ := Set.mem_iUnion.mp hx
      have hm : _root_.Desingularization.WeakFactorization.MonomialTowers.monomial Lc a ∈
          Submodule.span R (_root_.Desingularization.WeakFactorization.MonomialTowers.monomial Lc '' (I0 ∪ ⋃ j, Is j)) :=
        Submodule.subset_span ⟨a, Or.inr (Set.mem_iUnion.mpr ⟨j, ha⟩), rfl⟩
      have h5 := Submodule.smul_mem _ (⟨Lc.y (unit j), hyR _⟩ : R) hm
      rw [Subalgebra.smul_def, smul_eq_mul, mul_comm] at h5
      exact h5
  · intro x hx
    rw [Set.mem_iInter₂]
    rintro S ⟨hSm, hIS⟩
    have hgen : ∀ g ∈ _root_.Desingularization.WeakFactorization.MonomialTowers.monomial Lc '' I0 ∪
        ⋃ j, (fun a => _root_.Desingularization.WeakFactorization.MonomialTowers.monomial Lc a * Lc.y (unit j)) '' Is j,
        g ∈ _root_.Desingularization.LogRegularModels.spanIn R S := fun g hg => by
      apply hIS
      rw [hII]
      exact Submodule.subset_span hg
    change x ∈ Submodule.span R _ at hx
    change x ∈ Submodule.span R S
    refine (Submodule.span_le.mpr ?_) hx
    rintro _ ⟨a, ha, rfl⟩
    rcases ha with ha | ha
    · exact hgen _ (Or.inl ⟨a, ha, rfl⟩)
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ha
      exact monomial_mem_span_of_mul_free_coordinate hpt Lc hSm a (unit j)
        (hgen _ (Or.inr (Set.mem_iUnion.mpr ⟨j, ⟨a, hj, rfl⟩⟩)))

end Desingularization.WeakFactorization.MonomialTowers.TowerComposition

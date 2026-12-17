import Desingularization.WeakFactorization.TorusChart.CenterTransversality.Generators
import Desingularization.Statements
namespace Desingularization.WeakFactorization.TorusChart.CenterTransversality
open Desingularization.SemistableReduction.BallPresentations

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem not_isUnit_of_valuation_lt_one {V : ValuationSubring K} {S : Subalgebra k K} (hS : ∀ x ∈ S, x ∈ V) {x : K}
    (hx : V.valuation x < 1) : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn S x := by
  intro hu
  obtain ⟨hxS, hx0, hinv⟩ := hu
  have h1 : V.valuation x⁻¹ ≤ 1 := (V.valuation_le_one_iff _).2 (hS _ hinv)
  have h2 : (1 : _) ≤ V.valuation x := by
    calc (1 : _) = V.valuation (x * x⁻¹) := by rw [mul_inv_cancel₀ hx0, map_one]
      _ = V.valuation x * V.valuation x⁻¹ := map_mul _ _ _
      _ ≤ V.valuation x * 1 := mul_le_mul_right h1 _
      _ = V.valuation x := mul_one _
  exact absurd (lt_of_le_of_lt h2 hx) (lt_irrefl _)

theorem exists_blowup_point_dominating {W : _root_.Desingularization.LogRegularModels.Model k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal W J) {R : Subalgebra k K}
    (hRW : R ∈ W) (hR : IsLocalRing R) : ∃ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W J, _root_.Desingularization.LogRegularModels.Dominates R' R := by
  classical
  obtain ⟨V, hRV, hN⟩ := exists_dominating_valuation hR
  obtain ⟨S, hSfin, -, ⟨f₀, hf₀S, hf₀⟩, hJS⟩ := exists_finite_generators hW hJ hRW
  obtain ⟨j, hjS, hjmax⟩ := Set.exists_max_image S (fun s => V.valuation s) hSfin ⟨f₀, hf₀S⟩
  have hj0 : j ≠ 0 := by
    rintro rfl
    apply hf₀
    have h := hjmax f₀ hf₀S
    simp only [map_zero] at h
    exact (Valuation.zero_iff _).1 (le_antisymm h zero_le)
  have hvj : V.valuation j ≠ 0 := (Valuation.ne_zero_iff _).2 hj0
  have hjJ : j ∈ J R := by
    rw [hJS]
    exact (Submodule.subset_span hjS : j ∈ Submodule.span R S)
  have hdiv : ∀ f ∈ J R, f / j ∈ V := by
    intro f hf
    rw [hJS] at hf
    replace hf : f ∈ Submodule.span R S := hf
    induction hf using Submodule.span_induction with
    | mem s hs =>
      rw [← ValuationSubring.valuation_le_one_iff, div_eq_mul_inv, map_mul, map_inv₀]
      calc V.valuation s * (V.valuation j)⁻¹ ≤ V.valuation j * (V.valuation j)⁻¹ :=
            mul_le_mul_left (hjmax s hs) _
        _ = 1 := mul_inv_cancel₀ hvj
    | zero => rw [zero_div]; exact V.zero_mem
    | add x y _ _ hx hy => rw [add_div]; exact add_mem hx hy
    | smul a x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
      exact mul_mem (hRV _ a.2) hx
  have hk : ∀ c : k, algebraMap k K c ∈ V := fun c => hRV _ (R.algebraMap_mem c)
  have hBV : ∀ x ∈ Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' J R), x ∈ V := by
    intro x hx
    have hle : Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' J R) ≤ valuationSubalgebra V hk :=
      Algebra.adjoin_le (by
        rintro y (hy | ⟨f, hf, rfl⟩)
        · exact hRV y hy
        · exact hdiv f hf)
    exact hle hx
  set B := Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' J R) with hB
  set A := LogRegularModels.normalization B with hA
  have hAV : ∀ x ∈ A, x ∈ V := by
    intro x hx
    have hle : A ≤ valuationSubalgebra V hk :=
      Algebra.adjoin_le (fun y hy => mem_valuation_of_isIntegral hBV hy)
    exact hle hx
  let φ : A →+* V := RingHom.codRestrict (A.val : A →+* K) V (fun x => hAV x x.2)
  let p : Ideal A := (IsLocalRing.maximalIdeal V).comap φ
  have hp : p.IsPrime := Ideal.comap_isPrime _ _
  have hpmem : ∀ b : A, b ∈ p ↔ V.valuation (b : K) < 1 := fun b =>
    ValuationSubring.valuation_lt_one_iff V (φ b)
  have hR'V : ∀ x ∈ LogRegularModels.localizationAt A p, x ∈ V := by
    intro x hx
    have hle : LogRegularModels.localizationAt A p ≤ valuationSubalgebra V hk :=
      Algebra.adjoin_le (by
        rintro y (hy | ⟨b, hb, rfl⟩)
        · exact hAV y hy
        · have h1 : V.valuation (b : K) = 1 :=
            le_antisymm ((V.valuation_le_one_iff _).2 (hAV _ b.2))
              (not_lt.1 (fun h => hb ((hpmem b).2 h)))
          show (b : K)⁻¹ ∈ V
          rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, h1, inv_one])
    exact hle hx
  have hRle : R ≤ LogRegularModels.localizationAt A p := fun x hx =>
    le_localization A p (le_normalization B (Algebra.subset_adjoin (Or.inl hx)))
  have hdom : LogRegularModels.Dominates (LogRegularModels.localizationAt A p) R := by
    refine ⟨hRle, fun x hx => ?_⟩
    exact ⟨hRle hx.1, not_isUnit_of_valuation_lt_one hR'V (hN x hx)⟩
  refine ⟨LogRegularModels.localizationAt A p, ?_, hdom⟩
  unfold LogRegularModels.normalizedBlowup
  refine ⟨R, hRW, j, hjJ, hj0, A, rfl, ?_, hdom⟩
  unfold LogRegularModels.spec
  exact ⟨p, hp, rfl⟩

theorem mul_mem_nonunits {R : Subalgebra k K} {a b : K} (ha : a ∈ R) (hb : b ∈ _root_.Desingularization.LogRegularModels.nonUnits R) : a * b ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
  obtain ⟨hbR, hbu⟩ := hb
  refine ⟨R.mul_mem ha hbR, fun hu => ?_⟩
  obtain ⟨-, h0, hinv⟩ := hu
  have ha0 : a ≠ 0 := left_ne_zero_of_mul h0
  have hb0 : b ≠ 0 := right_ne_zero_of_mul h0
  have heq : b⁻¹ = a * (a * b)⁻¹ := by field_simp
  exact hbu ⟨hbR, hb0, heq ▸ R.mul_mem ha hinv⟩

private theorem isUnitIn_iff_isUnit {R : Subalgebra k K} {x : K} (hx : x ∈ R) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R x ↔ IsUnit (⟨x, hx⟩ : R) := by
  constructor
  · rintro ⟨-, h0, hinv⟩
    exact IsUnit.of_mul_eq_one (⟨x⁻¹, hinv⟩ : R) (Subtype.ext (by simp [mul_inv_cancel₀ h0]))
  · rintro ⟨u, hu⟩
    have h : x * ((u⁻¹ : Rˣ) : R) = 1 := by
      have := congrArg Subtype.val u.mul_inv
      rw [hu] at this
      simpa using this
    refine ⟨hx, left_ne_zero_of_mul_eq_one h, ?_⟩
    rw [inv_eq_of_mul_eq_one_right h]
    exact ((u⁻¹ : Rˣ) : R).2

theorem span_subset_nonunits_of_local {R : Subalgebra k K} (hR : IsLocalRing R) {S : Set K} (h : S ⊆ _root_.Desingularization.LogRegularModels.nonUnits R) :
    _root_.Desingularization.LogRegularModels.spanIn R S ⊆ _root_.Desingularization.LogRegularModels.nonUnits R := by
  haveI := hR
  intro x (hx' : x ∈ Submodule.span R S)
  induction hx' using Submodule.span_induction with
  | mem s hs => exact h hs
  | zero => exact ⟨R.zero_mem, fun hu => hu.2.1 rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨hxR, hxu⟩ := hx
    obtain ⟨hyR, hyu⟩ := hy
    refine ⟨R.add_mem hxR hyR, fun hu => ?_⟩
    have hx2 : (⟨x, hxR⟩ : R) ∈ nonunits R := fun h => hxu (isUnitIn_iff_isUnit hxR |>.2 h)
    have hy2 : (⟨y, hyR⟩ : R) ∈ nonunits R := fun h => hyu (isUnitIn_iff_isUnit hyR |>.2 h)
    exact IsLocalRing.nonunits_add hx2 hy2 ((isUnitIn_iff_isUnit (R.add_mem hxR hyR)).1 hu)
  | smul a x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact mul_mem_nonunits a.2 hx

theorem one_notMem_nonunits (R : Subalgebra k K) : (1 : K) ∉ _root_.Desingularization.LogRegularModels.nonUnits R := by
  rintro ⟨-, hu⟩
  exact hu ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem exists_point_of_one_mem_pullback {W : _root_.Desingularization.LogRegularModels.Model k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal W J) {R : Subalgebra k K}
    (hR : IsLocalRing R) (h : (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback W J R) : ∃ x ∈ W, _root_.Desingularization.LogRegularModels.Dominates R x ∧ (1 : K) ∈ J x := by
  by_contra hcon
  push Not at hcon
  apply one_notMem_nonunits R
  refine span_subset_nonunits_of_local hR (S := {f | ∃ R₀ ∈ W, LogRegularModels.Dominates R R₀ ∧ f ∈ J R₀}) ?_ h
  rintro f ⟨R₀, hR₀, hdom, hf⟩
  have hfR₀ : f ∈ R₀ := ideal_subset_of_isIdeal hW hJ hR₀ hf
  obtain ⟨hle, hnu⟩ := id hdom
  refine ⟨hle hfR₀, fun hu => ?_⟩
  have hu₀ : LogRegularModels.IsUnitIn R₀ f := by
    by_contra hn
    exact (hnu ⟨hfR₀, hn⟩).2 hu
  obtain ⟨S, -, -, -, hJS⟩ := exists_finite_generators hW hJ hR₀
  apply hcon R₀ hR₀ hdom
  have hf' : f ∈ Submodule.span R₀ S := by rw [hJS] at hf; exact hf
  rw [hJS]
  have h1 : (1 : K) = (⟨f⁻¹, hu₀.2.2⟩ : R₀) • f := by
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact (inv_mul_cancel₀ hu₀.2.1).symm
  show (1 : K) ∈ Submodule.span R₀ S
  rw [h1]
  exact Submodule.smul_mem _ _ hf'

end Desingularization.WeakFactorization.TorusChart.CenterTransversality

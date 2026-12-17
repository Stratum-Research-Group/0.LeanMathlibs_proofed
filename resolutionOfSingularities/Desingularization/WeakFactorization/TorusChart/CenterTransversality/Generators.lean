import Desingularization.SemistableReduction.LogChartAlgebra.LocalizationAndDomination
import Desingularization.Statements
namespace Desingularization.WeakFactorization.TorusChart.CenterTransversality
open Desingularization.SemistableReduction.BallPresentations

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def valuationSubalgebra (V : ValuationSubring K) (h : ∀ c : k, algebraMap k K c ∈ V) : Subalgebra k K :=
  { V.toSubring with algebraMap_mem' := h }

theorem exists_dominating_valuation {R : Subalgebra k K} (hR : IsLocalRing R) :
    ∃ V : ValuationSubring K, (∀ x ∈ R, x ∈ V) ∧ ∀ x ∈ _root_.Desingularization.LogRegularModels.nonUnits R, V.valuation x < 1 := by
  haveI : IsLocalRing R.toSubring := hR
  obtain ⟨V, hle, hloc⟩ := LocalSubring.exists_le_valuationSubring ⟨R.toSubring⟩
  refine ⟨V, fun x hx => hle hx, ?_⟩
  rintro x ⟨hxR, hnu⟩
  have hxV : x ∈ V := hle hxR
  change V.valuation ((⟨x, hxV⟩ : V) : K) < 1
  rw [← ValuationSubring.valuation_lt_one_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have hu' : IsUnit (⟨x, hxR⟩ : R.toSubring) :=
    hloc.map_nonunit (⟨x, hxR⟩ : R.toSubring) hu
  obtain ⟨u, hux⟩ := hu'
  apply hnu
  have h1 : x * ((u⁻¹ : R.toSubringˣ) : R.toSubring).1 = 1 := by
    have := congrArg Subtype.val u.mul_inv
    rw [hux] at this
    simpa using this
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at h1
  have h2 : ((u⁻¹ : R.toSubringˣ) : R.toSubring).1 = x⁻¹ := eq_inv_of_mul_eq_one_right h1
  refine ⟨hxR, hx0, ?_⟩
  rw [← h2]
  exact ((u⁻¹ : R.toSubringˣ) : R.toSubring).2

theorem valuationSubalgebra_dominates {R : Subalgebra k K} (V : ValuationSubring K) (hRV : ∀ x ∈ R, x ∈ V)
    (hN : ∀ x ∈ _root_.Desingularization.LogRegularModels.nonUnits R, V.valuation x < 1) :
    _root_.Desingularization.LogRegularModels.Dominates (valuationSubalgebra V (fun c => hRV _ (R.algebraMap_mem c))) R := by
  refine And.intro (fun x hx => hRV x hx) ?_
  rintro x ⟨hxR, hnu⟩
  have hlt := hN x ⟨hxR, hnu⟩
  refine ⟨hRV x hxR, ?_⟩
  rintro ⟨-, hx0, hinv⟩
  have h1 : V.valuation x⁻¹ ≤ 1 := (V.valuation_le_one_iff x⁻¹).2 hinv
  have h2 : V.valuation x * V.valuation x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
  have h3 : V.valuation x * V.valuation x⁻¹ ≤ V.valuation x := by
    calc V.valuation x * V.valuation x⁻¹ ≤ V.valuation x * 1 := by gcongr
      _ = V.valuation x := mul_one _
  rw [h2] at h3
  exact absurd h3 (not_le.2 hlt)

theorem eq_of_dominated_by_common {W : _root_.Desingularization.LogRegularModels.Model k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) {R1 R2 S : Subalgebra k K} (h1 : R1 ∈ W) (h2 : R2 ∈ W)
    (hS : IsLocalRing S) (d1 : _root_.Desingularization.LogRegularModels.Dominates S R1) (d2 : _root_.Desingularization.LogRegularModels.Dominates S R2) : R1 = R2 := by
  obtain ⟨V, hSV, hN⟩ := exists_dominating_valuation hS
  obtain ⟨dV1, dV2⟩ := valuationSubalgebra_dominates V hSV hN
  obtain ⟨-, hsep⟩ := hW
  obtain ⟨a1, b1⟩ := d1
  obtain ⟨a2, b2⟩ := d2
  exact hsep R1 h1 R2 h2 _ (fun x => V.mem_or_inv_mem x)
    ⟨a1.trans dV1, b1.trans dV2⟩ ⟨a2.trans dV1, b2.trans dV2⟩

theorem le_localization (A : Subalgebra k K) (p : Ideal A) : A ≤ _root_.Desingularization.LogRegularModels.localizationAt A p := by
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem le_normalization (B : Subalgebra k K) : B ≤ _root_.Desingularization.LogRegularModels.normalization B := by
  intro x hx
  exact Algebra.subset_adjoin (isIntegral_algebraMap (R := B) (A := K) (x := (⟨x, hx⟩ : B)))

theorem exists_chart {W : _root_.Desingularization.LogRegularModels.Model k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    ∃ A, _root_.Desingularization.LogRegularModels.IsAffineChart A ∧ R ∈ _root_.Desingularization.LogRegularModels.spec A ∧ _root_.Desingularization.LogRegularModels.spec A ⊆ W := by
  obtain ⟨⟨s, -, -, hA, hWs⟩, -⟩ := hW
  subst hWs
  obtain ⟨A, hAs, hRA⟩ := Set.mem_iUnion₂.1 hR
  exact ⟨A, hA A hAs, hRA, fun y hy => Set.mem_iUnion₂.2 ⟨A, hAs, hy⟩⟩

theorem le_of_mem_spectrum {A R : Subalgebra k K} (h : R ∈ _root_.Desingularization.LogRegularModels.spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  exact le_localization A p

theorem exists_finite_generators {W : _root_.Desingularization.LogRegularModels.Model k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal W J) {R : Subalgebra k K}
    (hR : R ∈ W) : ∃ S : Set K, S.Finite ∧ S ⊆ R ∧ (∃ f ∈ S, f ≠ 0) ∧ J R = _root_.Desingularization.LogRegularModels.spanIn R S := by
  obtain ⟨A, hA, hRA, hAW⟩ := exists_chart hW hR
  obtain ⟨S, hSf, hSA, hne, hJS⟩ := hJ A hA hAW
  exact ⟨S, hSf, fun x hx => le_of_mem_spectrum hRA (hSA hx), hne, hJS R hRA⟩

theorem span_subset_self {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : _root_.Desingularization.LogRegularModels.spanIn R S ⊆ R := by
  intro x hx
  have hx' : x ∈ Submodule.span R S := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact h hy
  | zero => exact zero_mem R
  | add y z _ _ hy hz => exact add_mem hy hz
  | smul a y _ hy =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact mul_mem a.2 hy

theorem ideal_subset_of_isIdeal {W : _root_.Desingularization.LogRegularModels.Model k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal W J) {R : Subalgebra k K}
    (hR : R ∈ W) : J R ⊆ R := by
  obtain ⟨S, -, hSR, -, hJR⟩ := exists_finite_generators hW hJ hR
  rw [hJR]
  exact span_subset_self hSR

theorem mem_valuation_of_isIntegral {B : Subalgebra k K} {V : ValuationSubring K} (h : ∀ x ∈ B, x ∈ V) {x : K}
    (hx : IsIntegral B x) : x ∈ V := by
  have hxV : IsIntegral V x := by
    obtain ⟨p, hp, hpx⟩ := hx
    let f : B →+* V :=
      { toFun := fun b => ⟨b, h b b.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hf : (algebraMap V K).comp f = algebraMap B K := RingHom.ext fun _ => rfl
    refine ⟨p.map f, hp.map f, ?_⟩
    rw [Polynomial.eval₂_map, hf]
    exact hpx
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hxV
  rw [← hy]
  exact y.2

end Desingularization.WeakFactorization.TorusChart.CenterTransversality

import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.ComapBaseLaurent
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TorsorLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Polynomial Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialSubalgebraResidue
universe u

theorem isUnitIn_of_one_mem_spanIn {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {R : Subalgebra Λ K} {m : K}
    (hm : m ∈ R) (h : (1 : K) ∈ spanIn R {m}) : IsUnitIn R m := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (show (1 : K) ∈ Submodule.span R {m} from h)
  rw [Subalgebra.smul_def, smul_eq_mul] at hc
  have h0 : m ≠ 0 := by rintro rfl; rw [mul_zero] at hc; exact zero_ne_one hc
  refine ⟨hm, h0, ?_⟩
  rw [← eq_inv_of_mul_eq_one_left hc]; exact c.2

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TorsorLocalization

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Polynomial Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialSubalgebraResidue Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TorsorLocalization
universe u

theorem radiusTorsorLocallyLaurentOffBoundary_of_chartAxioms (Λ : Type u) [CommRing Λ] (hB : ChartAxioms Λ) (hV : VarietyProperties Λ) : RadiusTorsorLocallyLaurentOffBoundary Λ := by
  intro K _ _ _ K' _ _ _ _ _ j F r T F' hr hTors hHyp R' hR' h1
  obtain ⟨hT, hK', hX, hπ, -, -, -, hu⟩ := hTors
  have hR'X := hR'
  rw [hX] at hR'
  obtain ⟨A, m₁, m₂, hTD, hsp⟩ := hR'
  have huR := hu A m₁ m₂ hTD R' hsp
  obtain ⟨hAc, -, hAX, hm1A, hm2A, -, -, hNR⟩ := hTD
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  obtain ⟨hlocR', hBR', -⟩ := hB.spec_iff.1 hsp
  let B0 : Subalgebra Λ K' := Algebra.adjoin Λ (((mapToExtensionField (K' := K') A : Subalgebra Λ K') : Set K') ∪
    {algebraMap K K' (m₂ / m₁) * T ^ (s + 1), (algebraMap K K' (m₂ / m₁) * T ^ (s + 1))⁻¹})
  have hB0B : B0 ≤ radiusTorsorChart A m₁ m₂ (s + 1) T := fun x hx =>
    Algebra.subset_adjoin (show IsIntegral B0 x from isIntegral_algebraMap (x := (⟨x, hx⟩ : B0)))
  have hAB0 : ∀ a ∈ A, algebraMap K K' a ∈ B0 := fun a ha => Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)
  have huB0 : algebraMap K K' (m₂ / m₁) * T ^ (s + 1) ∈ B0 := Algebra.subset_adjoin (Or.inr (Or.inl rfl))
  have huiB0 : (algebraMap K K' (m₂ / m₁) * T ^ (s + 1))⁻¹ ∈ B0 := Algebra.subset_adjoin (Or.inr (Or.inr rfl))
  have hAR' : ∀ a ∈ A, algebraMap K K' a ∈ R' := fun a ha => hBR' (hB0B (hAB0 a ha))
  have hAdown : A ≤ comapBase (K := K) R' := fun a ha => hAR' a ha
  have hlocD : IsLocalSubalgebra (comapBase (K := K) R') := isLocalSubalgebra_comapBase hlocR'
  obtain ⟨R₁, ⟨hR₁sp, hdom⟩, -⟩ := hB.centre hlocD hAdown
  have hR₁X : R₁ ∈ F.X := hAX hR₁sp
  obtain ⟨hlocR₁, hAR₁, -⟩ := hB.spec_iff.1 hR₁sp
  obtain ⟨-, -, hfr, -, -, hIC, -⟩ := hB.pt (⟨A, hAc, hR₁sp⟩ : IsChartPoint R₁)
  have := hIC
  have hm2 : IsUnitIn R₁ m₂ := isUnitIn_of_one_mem_spanIn (hAR₁ hm2A) (by
    rw [← (hNR R₁ hR₁sp).2]; show (1 : K) ∈ (R₁ : Set K); exact one_mem R₁)
  have hdomeq : ∀ R ∈ F.X, Dominates (comapBase (K := K) R') R → R = R₁ := fun R hR hd =>
    hV.dom_eq F.var hR hR₁X hlocD hd hdom
  have hself : ∀ R0 ∈ F.X, Dominates R₁ R0 → R0 = R₁ := fun R0 h0 hd =>
    hV.dom_eq F.var h0 hR₁X hlocR₁ hd ⟨le_rfl, subset_rfl⟩
  have hpull : ∀ f ∈ pullback F.X F.π R₁, f ∈ spanIn R₁ {m₁} := by
    intro f hf
    have hle : Submodule.span R₁ {g | ∃ R0 ∈ F.X, Dominates R₁ R0 ∧ g ∈ F.π R0} ≤ Submodule.span R₁ {m₁} := by
      refine Submodule.span_le.2 ?_
      rintro g ⟨R0, h0, hd, hg⟩
      rw [hself R0 h0 hd, (hNR R₁ hR₁sp).1] at hg
      exact hg
    exact hle hf
  have hm1' : IsUnitIn R' (algebraMap K K' m₁) := by
    refine isUnitIn_of_one_mem_spanIn (hAR' m₁ hm1A) ?_
    have h1' := h1
    rw [hπ R' hR'X] at h1'
    have hle : Submodule.span R' ((algebraMap K K') '' {f | ∃ R ∈ F.X, Dominates (comapBase (K := K) R') R ∧
        f ∈ pullback F.X F.π R}) ≤ Submodule.span R' {algebraMap K K' m₁} := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨f, ⟨R, hR, hd, hf⟩, rfl⟩
      rw [hdomeq R hR hd] at hf
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (show f ∈ Submodule.span R₁ {m₁} from hpull f hf)
      refine Submodule.mem_span_singleton.2 ⟨⟨algebraMap K K' c, hdom.1 c.2⟩, ?_⟩
      rw [← hc]
      show algebraMap K K' (c : K) * algebraMap K K' m₁ = algebraMap K K' ((c : K) * m₁)
      rw [map_mul]
    exact hle h1'
  have hm1 : IsUnitIn R₁ m₁ := by
    by_contra hn
    have : m₁ ∈ nonUnitsIn (comapBase (K := K) R') := hdom.2 ⟨hAR₁ hm1A, hn⟩
    exact this.2 (isUnitIn_comapBase_of_isUnitIn_algebraMap hm1')
  have hm10 := hm1.2.1
  have hm20 := hm2.2.1
  have hc1 : m₂ / m₁ ∈ R₁ := by rw [div_eq_mul_inv]; exact mul_mem hm2.1 hm1.2.2
  have hc2 : (m₂ / m₁)⁻¹ ∈ R₁ := by rw [inv_div, div_eq_mul_inv]; exact mul_mem hm1.1 hm2.2.2
  have hηξ : ∀ z : R₁, algebraMap K K' z ∈ R' := fun z => hdom.1 z.2
  have hT0 : T ≠ 0 := by
    intro h; apply huR.2.1; rw [h, zero_pow (Nat.succ_ne_zero s), mul_zero]
  have hm10' : algebraMap K K' m₁ ≠ 0 := (_root_.map_ne_zero _).2 hm10
  have hm20' : algebraMap K K' m₂ ≠ 0 := (_root_.map_ne_zero _).2 hm20
  have hTR : T ∈ R' := by
    have hmem : algebraMap K K' (m₂ ^ s * m₁) * (algebraMap K K' (m₂ / m₁) * T ^ (s + 1)) ∈ B0 :=
      mul_mem (hAB0 _ (mul_mem (pow_mem hm2A s) hm1A)) huB0
    have hi : IsIntegral B0 (algebraMap K K' m₂ * T) := by
      refine IsIntegral.of_pow (Nat.succ_pos s) ?_
      have e : (algebraMap K K' m₂ * T) ^ (s + 1) =
          algebraMap K K' (m₂ ^ s * m₁) * (algebraMap K K' (m₂ / m₁) * T ^ (s + 1)) := by
        simp only [map_mul, map_pow, map_div₀]; field_simp; ring
      rw [e]
      exact (show IsIntegral B0 _ from isIntegral_algebraMap (x := (⟨_, hmem⟩ : B0)))
    have hmT : algebraMap K K' m₂ * T ∈ R' := hBR' (Algebra.subset_adjoin hi)
    have e : T = (algebraMap K K' m₂ * T) * algebraMap K K' m₂⁻¹ := by rw [map_inv₀]; field_simp
    rw [e]; exact mul_mem hmT (hηξ ⟨_, hm2.2.2⟩)
  have hTiR : T⁻¹ ∈ R' := by
    have hmem : algebraMap K K' (m₁ ^ s * m₂) * (algebraMap K K' (m₂ / m₁) * T ^ (s + 1))⁻¹ ∈ B0 :=
      mul_mem (hAB0 _ (mul_mem (pow_mem hm1A s) hm2A)) huiB0
    have hi : IsIntegral B0 (algebraMap K K' m₁ * T⁻¹) := by
      refine IsIntegral.of_pow (Nat.succ_pos s) ?_
      have e : (algebraMap K K' m₁ * T⁻¹) ^ (s + 1) =
          algebraMap K K' (m₁ ^ s * m₂) * (algebraMap K K' (m₂ / m₁) * T ^ (s + 1))⁻¹ := by
        have hTs : T ^ (s + 1) ≠ 0 := pow_ne_zero _ hT0
        rw [mul_pow, inv_pow]
        simp only [map_mul, map_pow, map_div₀]; field_simp; ring
      rw [e]
      exact (show IsIntegral B0 _ from isIntegral_algebraMap (x := (⟨_, hmem⟩ : B0)))
    have hmT : algebraMap K K' m₁ * T⁻¹ ∈ R' := hBR' (Algebra.subset_adjoin hi)
    have e : T⁻¹ = (algebraMap K K' m₁ * T⁻¹) * algebraMap K K' m₁⁻¹ := by rw [map_inv₀]; field_simp
    rw [e]; exact mul_mem hmT (hηξ ⟨_, hm1.2.2⟩)
  have hTu : IsUnitIn R' T := ⟨hTR, hT0, hTiR⟩
  have hdom' : ∀ z : R₁, ¬ IsUnitIn R₁ (z : K) → ¬ IsUnitIn R' (algebraMap K K' z) := fun z hz hu' =>
    (hdom.2 ⟨z.2, hz⟩).2 (isUnitIn_comapBase_of_isUnitIn_algebraMap hu')
  obtain ⟨hdown, hloc⟩ := comapBase_eq_and_isLocalizationOf_laurent hB R₁ hfr T hT hK' R' hsp hηξ hTu hAR₁ hc1 hc2 hdom'
  rw [hdown]
  refine ⟨hR₁X, ?_, hloc⟩
  rw [(hNR R₁ hR₁sp).1]
  exact Submodule.mem_span_singleton.2 ⟨⟨m₁⁻¹, hm1.2.2⟩, by rw [Subalgebra.smul_def]; exact inv_mul_cancel₀ hm10⟩

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction

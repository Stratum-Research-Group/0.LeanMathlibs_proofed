import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ChartLocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.DominatingValuationSubalgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem isUnitIn_comapBase_iff {R' : Subalgebra k K'} {x : K} : IsUnitIn (comapBase R') x ↔ IsUnitIn R' (algebraMap K K' x) := by
  constructor
  · rintro ⟨a, b, c⟩
    refine ⟨a, (map_ne_zero _).2 b, ?_⟩
    rw [← map_inv₀]
    exact c
  · rintro ⟨a, b, c⟩
    refine ⟨a, fun h => b (by rw [h, map_zero]), ?_⟩
    show algebraMap K K' x⁻¹ ∈ R'
    rw [map_inv₀]
    exact c

theorem isUnitIn_mul {R : Subalgebra k K'} {a b : K'} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact mul_mem ha.2.2 hb.2.2⟩

theorem dominates_comapBase {O' R' : Subalgebra k K'} (h : Dominates O' R') : Dominates (comapBase (K := K) O') (comapBase R') := by
  refine ⟨fun x hx => h.1 hx, ?_⟩
  rintro x ⟨hx, hu⟩
  have h2 := h.2 ⟨hx, fun hu' => hu (isUnitIn_comapBase_iff.2 hu')⟩
  exact ⟨h2.1, fun hu' => h2.2 (isUnitIn_comapBase_iff.1 hu')⟩

theorem eq_of_dominates_comapBase {X : PointSpace k K} (hX : IsNormalVariety X) {R' : Subalgebra k K'} [IsLocalRing R']
    {R₁ R₂ : Subalgebra k K} (h1 : R₁ ∈ X) (h2 : R₂ ∈ X) (d1 : Dominates (comapBase R') R₁)
    (d2 : Dominates (comapBase R') R₂) : R₁ = R₂ := by
  obtain ⟨O', hO', hd⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.exists_valuation_subalgebra_dominates (R := R')
  refine hX.2 R₁ h1 R₂ h2 (comapBase O') (fun x => ?_) (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.dominates_trans (dominates_comapBase hd) d1)
    (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.dominates_trans (dominates_comapBase hd) d2)
  rcases hO' (algebraMap K K' x) with h | h
  · exact Or.inl h
  · right
    show algebraMap K K' x⁻¹ ∈ O'
    rw [map_inv₀]
    exact h

noncomputable def subalgebraMapRingHom {A : Subalgebra k K} {B : Subalgebra k K'} (hAB : ∀ a ∈ A, algebraMap K K' a ∈ B) : A →+* B :=
  ((algebraMap K K').comp (A.val : A →ₐ[k] K).toRingHom).codRestrict B (fun a => hAB a a.2)

theorem coe_subalgebraMapRingHom {A : Subalgebra k K} {B : Subalgebra k K'} (hAB : ∀ a ∈ A, algebraMap K K' a ∈ B) (a : A) :
    (subalgebraMapRingHom hAB a : K') = algebraMap K K' (a : K) := rfl

theorem exists_dominates_comapBase_localizationAt {A : Subalgebra k K} {B : Subalgebra k K'} (hAB : ∀ a ∈ A, algebraMap K K' a ∈ B) {P : Ideal B}
    (hP : P.IsPrime) : ∃ R₀ ∈ spec A, Dominates (comapBase (localizationAt B P)) R₀ := by
  let Q := P.comap (subalgebraMapRingHom hAB)
  have hQ : Q.IsPrime := Ideal.comap_isPrime _ _
  have hin : ∀ a b : A, b ∉ Q → algebraMap K K' ((a : K) / b) ∈ localizationAt B P := by
    intro a b hb
    rw [map_div₀, div_eq_mul_inv]
    exact mul_mem (le_localizationAt B P (subalgebraMapRingHom hAB a).2) (isUnitIn_localizationAt (show subalgebraMapRingHom hAB b ∉ P from hb)).2.2
  refine ⟨localizationAt A Q, ⟨Q, hQ, rfl⟩, fun y hy => ?_, ?_⟩
  · obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hQ).1 hy
    exact hin a b hb
  · rintro y ⟨hy, hnu⟩
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hQ).1 hy
    have ha : a ∈ Q := by
      by_contra ha
      apply hnu
      refine ⟨hy, div_ne_zero (coe_ne_zero_of_not_mem ha) (coe_ne_zero_of_not_mem hb), ?_⟩
      rw [inv_div]
      exact (mem_localizationAt_iff hQ).2 ⟨b, a, ha, rfl⟩
    refine ⟨hin a b hb, fun hu => ?_⟩
    rw [isUnitIn_comapBase_iff] at hu
    apply not_isUnitIn_localizationAt_of_mem hP (show subalgebraMapRingHom hAB a ∈ P from ha)
    have hb' := isUnitIn_localizationAt (show subalgebraMapRingHom hAB b ∉ P from hb)
    have e : (subalgebraMapRingHom hAB a : K') = algebraMap K K' ((a : K) / b) * (subalgebraMapRingHom hAB b : K') := by
      rw [coe_subalgebraMapRingHom, coe_subalgebraMapRingHom, map_div₀, div_mul_cancel₀]
      exact (map_ne_zero _).2 (coe_ne_zero_of_not_mem hb)
    rw [e]
    exact isUnitIn_mul hu hb'

theorem pullToExtension_eq_spanIn {X : PointSpace k K} (hX : IsNormalVariety X) {A : Subalgebra k K} (hAX : spec A ⊆ X) {J : IdealSheaf k K}
    {m : K} (hJ : ∀ R ∈ spec A, J R = spanIn R {m}) {B : Subalgebra k K'} (hAB : ∀ a ∈ A, algebraMap K K' a ∈ B)
    {R' : Subalgebra k K'} (hR' : R' ∈ spec B) : pullToExtension X J R' = spanIn R' {algebraMap K K' m} := by
  obtain ⟨P, hP, rfl⟩ := hR'
  haveI := isLocalRing_localizationAt hP
  obtain ⟨R₀, hR₀, hd⟩ := exists_dominates_comapBase_localizationAt hAB hP
  have key : {f | ∃ R ∈ X, Dominates (comapBase (localizationAt B P)) R ∧ f ∈ J R} = J R₀ := by
    ext f
    constructor
    · rintro ⟨R, hR, hdR, hf⟩
      rwa [eq_of_dominates_comapBase hX hR (hAX hR₀) hdR hd] at hf
    · intro hf
      exact ⟨R₀, hAX hR₀, hd, hf⟩
  unfold pullToExtension
  rw [key, hJ R₀ hR₀]
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hf
    have hr : algebraMap K K' (r : K) ∈ localizationAt B P := hd.1 r.2
    refine Submodule.mem_span_singleton.2 ⟨⟨_, hr⟩, ?_⟩
    rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, map_mul]
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨m, Submodule.subset_span rfl, rfl⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension

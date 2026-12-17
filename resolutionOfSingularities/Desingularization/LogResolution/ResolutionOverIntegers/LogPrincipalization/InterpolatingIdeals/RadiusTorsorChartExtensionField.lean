import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.RadiusTorsorChartLocalToricForm
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.IntegralityDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.RadiusTorsorChartToricForm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K K₂ : Type u} [CommRing k] [Field K] [Field K₂] [Algebra k K] [Algebra k K₂] [Algebra K K₂]
  [IsScalarTower k K K₂]

theorem isUnitIn_comapBase_iff {R : Subalgebra k K₂} {x : K} : IsUnitIn (comapBase (K := K) R) x ↔ IsUnitIn R (algebraMap K K₂ x) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, (map_ne_zero _).2 h2, by rw [← map_inv₀]; exact h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun h => h2 (by rw [h, map_zero]), ?_⟩
    show algebraMap K K₂ x⁻¹ ∈ R
    rw [map_inv₀]
    exact h3

theorem dominates_comapBase {R' R₂ : Subalgebra k K₂} (h : Dominates R' R₂) : Dominates (comapBase (K := K) R') (comapBase R₂) := by
  refine ⟨fun x hx => h.1 hx, fun x ⟨hx, hn⟩ => ?_⟩
  have hn' : algebraMap K K₂ x ∈ nonUnitsIn R₂ := ⟨hx, fun hU => hn (isUnitIn_comapBase_iff.2 hU)⟩
  obtain ⟨h1, h2⟩ := h.2 hn'
  exact ⟨h1, fun hU => h2 (isUnitIn_comapBase_iff.1 hU)⟩

theorem mem_or_inv_mem_comapBase {W' : Subalgebra k K₂} (hW' : ∀ x : K₂, x ∈ W' ∨ x⁻¹ ∈ W') :
    ∀ x : K, x ∈ comapBase (K := K) W' ∨ x⁻¹ ∈ comapBase (K := K) W' := by
  intro x
  rcases hW' (algebraMap K K₂ x) with h | h
  · exact Or.inl h
  · right
    show algebraMap K K₂ x⁻¹ ∈ W'
    rw [map_inv₀]
    exact h

theorem isIntegral_of_le_mapToExtensionField {C : Subalgebra k K₂} (hC : C ≤ mapToExtensionField (K' := K₂) (⊤ : Subalgebra k K)) {x : K₂}
    (h : IsIntegral C x) : IsIntegral K x := by
  obtain ⟨P, hPm, hP⟩ := h
  have hpre : ∀ c : C, ∃ z : K, algebraMap K K₂ z = (c : K₂) := by
    intro c
    obtain ⟨z, -, hz⟩ := hC c.2
    exact ⟨z, hz⟩
  choose φf hφf using hpre
  have hinj := (algebraMap K K₂).injective
  let φ : C →+* K :=
    { toFun := φf
      map_one' := hinj (by rw [hφf]; simp)
      map_mul' := fun a b => hinj (by rw [hφf, MulMemClass.coe_mul, map_mul, hφf, hφf])
      map_zero' := hinj (by rw [hφf]; simp)
      map_add' := fun a b => hinj (by rw [hφf, AddMemClass.coe_add, map_add, hφf, hφf]) }
  refine ⟨P.map φ, hPm.map φ, ?_⟩
  rw [Polynomial.eval₂_map]
  have hc : (algebraMap K K₂).comp φ = algebraMap C K₂ := by
    ext c
    exact hφf c
  rw [hc]
  exact hP

theorem exists_algebraMap_eq_of_le_mapToExtensionField {C : Subalgebra k K₂} (hC : C ≤ mapToExtensionField (K' := K₂) (⊤ : Subalgebra k K)) {y : K₂} (hy : y ∈ C) :
    ∃ z : K, algebraMap K K₂ z = y := by
  obtain ⟨z, -, hz⟩ := hC hy
  exact ⟨z, hz⟩

theorem radiusTorsorChart_zero_le_mapToExtensionField {T : K₂} (hT : Transcendental K T) (hadj : IntermediateField.adjoin K {T} = ⊤)
    (A : Subalgebra k K) (m₁ m₂ : K) : radiusTorsorChart A m₁ m₂ 0 T ≤ mapToExtensionField (K' := K₂) (⊤ : Subalgebra k K) := by
  have hX : Algebra.adjoin k (((mapToExtensionField (K' := K₂) A : Subalgebra k K₂) : Set K₂) ∪
      {algebraMap K K₂ (m₂ / m₁) * T ^ 0, (algebraMap K K₂ (m₂ / m₁) * T ^ 0)⁻¹}) ≤ mapToExtensionField (K' := K₂) (⊤ : Subalgebra k K) := by
    refine Algebra.adjoin_le ?_
    rintro y (hy | hy | hy)
    · obtain ⟨z, -, rfl⟩ := Subalgebra.mem_map.1 hy
      exact ⟨z, trivial, rfl⟩
    · rw [hy, pow_zero, mul_one]
      exact ⟨m₂ / m₁, trivial, rfl⟩
    · rw [Set.mem_singleton_iff.1 hy, pow_zero, mul_one, ← map_inv₀]
      exact ⟨(m₂ / m₁)⁻¹, trivial, rfl⟩
  refine Algebra.adjoin_le ?_
  intro x hx
  obtain ⟨z, hz⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.IntegralTrace.exists_algebraMap_eq_of_isIntegral hT hadj (isIntegral_of_le_mapToExtensionField hX hx)
  exact ⟨z, trivial, hz⟩

theorem not_isNormalVariety_radiusTorsorOfIdeals_zero {j : ℕ} (G : TorusGrading k K j) (V : PointSpace k K) (N Dd : IdealSheaf k K) {T : K₂} (hT : Transcendental K T)
    (hadj : IntermediateField.adjoin K {T} = ⊤) {X : PointSpace k K₂} (hXv : IsNormalVariety X) (hX : X = radiusTorsorOfIdeals G V N Dd 0 T) :
    False := by
  obtain ⟨⟨s, -, ⟨A, hAs⟩, hch, hXeq⟩, -⟩ := hXv
  obtain ⟨-, hfr, -⟩ := hch A hAs
  have hRA : localizationAt A ⊥ ∈ spec A := ⟨⊥, Ideal.isPrime_bot, rfl⟩
  have hRX : localizationAt A ⊥ ∈ X := by
    rw [hXeq]
    exact Set.mem_biUnion hAs hRA
  obtain ⟨a, ha, b, hb, hb0, hab⟩ := hfr T
  have hTR : T ∈ localizationAt A ⊥ := by
    rw [hab, div_eq_mul_inv]
    refine Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl ha)) (Algebra.subset_adjoin (Or.inr ⟨⟨b, hb⟩, ?_, rfl⟩))
    rw [Ideal.mem_bot]
    intro h
    exact hb0 (congrArg Subtype.val h)
  rw [hX] at hRX
  obtain ⟨A', m₁, m₂, -, P, -, hReq⟩ := hRX
  have hle := radiusTorsorChart_zero_le_mapToExtensionField hT hadj A' m₁ m₂
  have hloc : localizationAt (radiusTorsorChart A' m₁ m₂ 0 T) P ≤ mapToExtensionField (K' := K₂) (⊤ : Subalgebra k K) := by
    refine Algebra.adjoin_le ?_
    rintro y (hy | ⟨c, -, rfl⟩)
    · exact hle hy
    · obtain ⟨z, hz⟩ := exists_algebraMap_eq_of_le_mapToExtensionField hle c.2
      rw [← hz, ← map_inv₀]
      exact ⟨z⁻¹, trivial, rfl⟩
  rw [hReq] at hTR
  obtain ⟨z, hz⟩ := exists_algebraMap_eq_of_le_mapToExtensionField hloc hTR
  exact hT (hz ▸ isAlgebraic_algebraMap z)

end
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.RadiusTorsorChartToricForm

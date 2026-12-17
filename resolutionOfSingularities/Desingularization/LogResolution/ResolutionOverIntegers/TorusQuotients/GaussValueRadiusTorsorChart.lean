import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GaussPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AdjoinElement
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPoint
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Polynomial
universe u

variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem inv_mem_and_apply_inv_eq_one (w : LocalSeminorm k K') {x : K'} (hx : x ∈ w.R) (h1 : w.v x = 1) : x⁻¹ ∈ w.R ∧ w.v x⁻¹ = 1 := by
  have hu : IsUnitIn w.R x := by
    by_contra hn
    have := (w.supp x hx).2 hn
    rw [h1] at this
    exact one_ne_zero this
  refine ⟨hu.2.2, ?_⟩
  have := w.mul x hx x⁻¹ hu.2.2
  rw [mul_inv_cancel₀ hu.2.1, w.one, h1, one_mul] at this
  exact this.symm

variable (w : LocalSeminorm k K) {t : ℝ} (ht : 0 < t) {T : K'} (hT : Transcendental K T)

theorem gaussValue_algebraMap_of_mem {a : K} (ha : a ∈ w.R) :
    algebraMap K K' a ∈ gaussPointSupport w t ht T hT ∧ gaussValue w t ht T hT (algebraMap K K' a) = w.v a :=
  gaussValue_algebraMap_coe w ht hT ⟨a, ha⟩

theorem gaussValue_algebraMap_div_mul_pow_eq_one {m₁ m₂ : K} {r : ℕ} (h₁ : IsUnitIn w.R m₁) (h₂ : m₂ ∈ w.R) (hr : t ^ r * w.v m₂ = w.v m₁) :
    algebraMap K K' (m₂ / m₁) * T ^ r ∈ gaussPointSupport w t ht T hT ∧
      gaussValue w t ht T hT (algebraMap K K' (m₂ / m₁) * T ^ r) = 1 := by
  have hq : m₂ / m₁ ∈ w.R := by
    rw [div_eq_mul_inv]
    exact mul_mem h₂ h₁.2.2
  obtain ⟨ha, hva⟩ := gaussValue_algebraMap_of_mem w ht hT (K' := K') hq
  obtain ⟨hTm, hvT⟩ := gaussValue_generator w ht hT
  have hTr : T ^ r ∈ gaussPointSupport w t ht T hT := pow_mem hTm r
  refine ⟨mul_mem ha hTr, ?_⟩
  have e := (gaussPoint w t ht T hT).mul _ ha _ hTr
  rw [gaussPoint_apply, gaussPoint_apply, gaussPoint_apply] at e
  have ep := RadiusTorsor.toFun_pow (gaussPoint w t ht T hT) hTm r
  rw [gaussPoint_apply, gaussPoint_apply] at ep
  rw [e, hva, ep, hvT]
  have hm1 : w.v m₁ * w.v m₁⁻¹ = 1 := by
    rw [← w.mul _ h₁.1 _ h₁.2.2, mul_inv_cancel₀ h₁.2.1, w.one]
  rw [div_eq_mul_inv, w.mul _ h₂ _ h₁.2.2]
  calc w.v m₂ * w.v m₁⁻¹ * t ^ r = (t ^ r * w.v m₂) * w.v m₁⁻¹ := by ring
    _ = 1 := by rw [hr, hm1]

theorem ne_zero_of_transcendental {T' : K'} (hT' : Transcendental K T') : T' ≠ 0 := fun h => hT' (h ▸ isAlgebraic_zero)

theorem radiusTorsorChart_le_valuationSubalgebra (hB : ChartAxioms k) [FaithfulSMul k K'] (hadj : IntermediateField.adjoin K {T} = ⊤)
    {A : Subalgebra k K} (hA : IsNormalAffineChart A) (hAR : A ≤ w.R) (hA1 : ∀ a ∈ A, w.v a ≤ 1)
    {m₁ m₂ : K} {r : ℕ} (hm1A : m₁ ∈ A) (hm2A : m₂ ∈ A) (h₁ : IsUnitIn w.R m₁) (h₂ : IsUnitIn w.R m₂)
    (hr : t ^ r * w.v m₂ = w.v m₁) :
    radiusTorsorChart A m₁ m₂ r T ≤ RadiusTorsor.valuationSubalgebra (gaussPoint w t ht T hT) := by
  set G := gaussPoint w t ht T hT with hG
  set u := algebraMap K K' (m₂ / m₁) * T ^ r with hu
  obtain ⟨huG, hvu⟩ := gaussValue_algebraMap_div_mul_pow_eq_one w ht hT h₁ h₂.1 hr
  obtain ⟨hiG, hvi⟩ := inv_mem_and_apply_inv_eq_one G huG hvu
  set C0 := Algebra.adjoin k (((mapToExtensionField (K' := K') A : Subalgebra k K') : Set K') ∪ {u, u⁻¹}) with hC0d
  have hC0 : C0 ≤ RadiusTorsor.valuationSubalgebra G := by
    apply Algebra.adjoin_le
    rintro x (⟨a, ha, rfl⟩ | hx)
    · obtain ⟨h1, h2⟩ := gaussValue_algebraMap_of_mem w ht hT (K' := K') (hAR ha)
      exact ⟨h1, by rw [gaussPoint_apply]; exact h2 ▸ hA1 a ha⟩
    · rcases hx with rfl | hx
      · exact ⟨huG, hvu.le⟩
      · rw [Set.mem_singleton_iff.1 hx]
        exact ⟨hiG, hvi.le⟩
  have hT0 := ne_zero_of_transcendental hT
  have hm1 : algebraMap K K' m₁ ≠ 0 := (_root_.map_ne_zero _).2 h₁.2.1
  have hm2 : algebraMap K K' m₂ ≠ 0 := (_root_.map_ne_zero _).2 h₂.2.1
  set f : K' := T * algebraMap K K' m₁ * algebraMap K K' m₂ with hf
  have hf0 : f ≠ 0 := mul_ne_zero (mul_ne_zero hT0 hm1) hm2
  have hBc : IsNormalAffineChart (adjoinElement A T) := CubeVariety.isNormalAffineChart_adjoinElement hA hT hadj
  have hmA : ∀ {m : K}, m ∈ A → algebraMap K K' m ∈ adjoinElement A T :=
    fun hm => CubeVariety.mapToExtensionField_le_adjoinElement A T (CubeVariety.algebraMap_mem_mapToExtensionField hm)
  have hfB : f ∈ adjoinElement A T := mul_mem (mul_mem (CubeVariety.mem_adjoinElement_self A T) (hmA hm1A)) (hmA hm2A)
  obtain ⟨hBch, -⟩ := hB.away_chart hBc hfB hf0
  have hfi : f⁻¹ ∈ away (adjoinElement A T) f := Algebra.subset_adjoin (Or.inr rfl)
  have hAB : adjoinElement A T ≤ away (adjoinElement A T) f := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hVarMemAway : T ∈ away (adjoinElement A T) f := hAB (CubeVariety.mem_adjoinElement_self A T)
  have hC0B : C0 ≤ away (adjoinElement A T) f := by
    apply Algebra.adjoin_le
    rintro x (hx | hx)
    · exact hAB (CubeVariety.mapToExtensionField_le_adjoinElement A T hx)
    · rcases hx with rfl | hx
      · have e : u = algebraMap K K' m₂ * T ^ r * (T * algebraMap K K' m₂ * f⁻¹) := by
          rw [hu, hf, map_div₀]; field_simp
        rw [e]
        exact mul_mem (mul_mem (hAB (hmA hm2A)) (pow_mem hVarMemAway r))
          (mul_mem (mul_mem hVarMemAway (hAB (hmA hm2A))) hfi)
      · rw [Set.mem_singleton_iff.1 hx]
        have e : u⁻¹ = algebraMap K K' m₁ * (T * algebraMap K K' m₁ * f⁻¹) *
            (algebraMap K K' m₁ * algebraMap K K' m₂ * f⁻¹) ^ r := by
          rw [hu, hf, map_div₀]; field_simp
          rw [one_div, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hT0)]
        rw [e]
        exact mul_mem (mul_mem (hAB (hmA hm1A)) (mul_mem (mul_mem hVarMemAway (hAB (hmA hm1A))) hfi))
          (pow_mem (mul_mem (mul_mem (hAB (hmA hm1A)) (hAB (hmA hm2A))) hfi) r)
  have hBO : away (adjoinElement A T) f ≤ gaussPointSupport w t ht T hT := by
    apply Algebra.adjoin_le
    rintro x (hx | hx)
    · revert x
      show adjoinElement A T ≤ gaussPointSupport w t ht T hT
      apply Algebra.adjoin_le
      rintro x (⟨a, ha, rfl⟩ | hx)
      · exact (gaussValue_algebraMap_of_mem w ht hT (K' := K') (hAR ha)).1
      · rw [Set.mem_singleton_iff.1 hx]
        exact (gaussValue_generator w ht hT).1
    · rw [Set.mem_singleton_iff.1 hx]
      refine ⟨1, X * C ⟨m₁, h₁.1⟩ * C ⟨m₂, h₂.1⟩, ?_, ?_⟩
      · rw [gaussNorm_mul w ht, gaussNorm_mul w ht, gaussNorm_X, gaussNorm_C, gaussNorm_C]
        have a1 : w.v m₁ ≠ 0 := fun h => ((w.supp _ h₁.1).1 h) h₁
        have a2 : w.v m₂ ≠ 0 := fun h => ((w.supp _ h₂.1).1 h) h₂
        exact mul_ne_zero (mul_ne_zero ht.ne' a1) a2
      · rw [evalAt_one, evalAt_mul, evalAt_mul, evalAt_X, evalAt_C, evalAt_C, one_div]
  unfold radiusTorsorChart ToricExtension.normalization
  apply Algebra.adjoin_le
  intro x hx
  have hxB : x ∈ away (adjoinElement A T) f :=
    RadiusTorsor.normalization_le_of_le hC0B hBch.2.2 (Algebra.subset_adjoin hx)
  have hxO : x ∈ gaussPointSupport w t ht T hT := hBO hxB
  exact ⟨hxO, RadiusTorsor.toFun_le_one_of_isIntegral G (fun y hy => (hC0 hy).1)
    (fun y hy => (hC0 hy).2) hxO hx⟩

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPoint

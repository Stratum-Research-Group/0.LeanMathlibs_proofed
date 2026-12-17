import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.AwayUnitElements
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Submodule

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartDatumCover

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isUnitIn_left_of_mul {R : Subalgebra k K} {x y : K} (hx : x ∈ R) (hy : y ∈ R) (h : IsUnitIn R (x * y)) : IsUnitIn R x := by
  have hx0 : x ≠ 0 := left_ne_zero_of_mul h.2.1
  have hy0 : y ≠ 0 := right_ne_zero_of_mul h.2.1
  refine ⟨hx, hx0, ?_⟩
  have e : x⁻¹ = y * (x * y)⁻¹ := by rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hy0, mul_one]
  rw [e]
  exact mul_mem hy h.2.2

theorem isUnitIn_right_of_mul {R : Subalgebra k K} {x y : K} (hx : x ∈ R) (hy : y ∈ R) (h : IsUnitIn R (x * y)) : IsUnitIn R y :=
  isUnitIn_left_of_mul hy hx (by rw [mul_comm]; exact h)

theorem isUnitIn_mul {R : Subalgebra k K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact mul_mem hx.2.2 hy.2.2⟩

theorem isUnitIn_prod {R : Subalgebra k K} {ι : Type*} (s : Finset ι) (g : ι → K) (hg : ∀ i ∈ s, IsUnitIn R (g i)) :
    IsUnitIn R (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitIn_mul (hg a (Finset.mem_insert_self a s)) (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

theorem isUnitIn_of_prod {R : Subalgebra k K} {ι : Type*} [DecidableEq ι] (s : Finset ι) (g : ι → K)
    (hgR : ∀ i ∈ s, g i ∈ R) (h : IsUnitIn R (∏ i ∈ s, g i)) {i : ι} (hi : i ∈ s) : IsUnitIn R (g i) := by
  rw [← Finset.mul_prod_erase s g hi] at h
  exact isUnitIn_left_of_mul (hgR i hi) (prod_mem fun j hj => hgR j (Finset.mem_of_mem_erase hj)) h

theorem exists_finite_divisorIdeal_eq_spanIn (hb : ChartAxioms k) {A : Subalgebra k K} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) {O : Subalgebra k K}
    (hAO : A ≤ O) (hOL : IsLocalSubalgebra O) :
    ∃ T ⊆ (A : Set K), T.Finite ∧ ∀ R'' ∈ spec A, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal {O} R'' = spanIn R'' T := by
  have hnoeth : IsNoetherianRing A := (hb.chart hA).1
  obtain ⟨T, hTq, hTf, hTspan⟩ := hb.fin_span hnoeth (S := {x | x ∈ A ∧ x ∈ nonUnitsIn O}) (fun x hx => hx.1)
  refine ⟨T, fun x hx => (hTq hx).1, hTf, fun R'' hR'' => ?_⟩
  have hAR : A ≤ R'' := NormalizedBlowupProperties.le_of_mem_spec hR''
  have hTR : spanIn R'' T ⊆ R'' := spanIn_subset (fun x hx => hAR (hTq hx).1)
  by_cases hRO : R'' ≤ O
  · ext x
    constructor
    · rintro ⟨hxR, hxN⟩
      have hxN' : x ∈ nonUnitsIn O := hxN O (Set.mem_singleton _) hRO
      obtain ⟨a, ha, d, hd, hdU, rfl⟩ := (hb.spec_iff.1 hR'').2.2 x hxR
      have haq : a ∈ spanIn A T := by
        rw [hTspan]
        refine NormalizedBlowupProperties.subset_spanIn A _ ⟨ha, ?_⟩
        have e : a = d * (a / d) := by field_simp [hdU.2.1]
        rw [e]
        exact NormalizedBlowupCalculus.mul_mem_nonUnitsIn hb hOL (hAO hd) hxN'
      have e : a / d = d⁻¹ * a := by rw [div_eq_mul_inv, mul_comm]
      rw [e]
      exact (span R'' T).smul_mem (⟨d⁻¹, hdU.2.2⟩ : R'') (NormalizedBlowupProperties.spanIn_mono hAR haq)
    · intro hx
      refine ⟨hTR hx, fun O' hO' _ => ?_⟩
      rw [Set.mem_singleton_iff.1 hO']
      have h1 : x ∈ spanIn O T := NormalizedBlowupProperties.spanIn_mono hRO hx
      have h2 : spanIn O T ⊆ spanIn O (nonUnitsIn O) := span_mono (fun y hy => (hTq hy).2)
      rw [← hb.nonU_add hOL]
      exact h2 h1
  · obtain ⟨b, hbA, hbN, hbU⟩ := exists_mem_nonUnitsIn_isUnitIn_of_not_le hb hR'' hAO hRO
    have hbT : b ∈ spanIn R'' T :=
      NormalizedBlowupProperties.spanIn_mono hAR (by rw [hTspan]; exact NormalizedBlowupProperties.subset_spanIn A _ ⟨hbA, hbN⟩)
    have h1 : (1 : K) ∈ spanIn R'' T := by
      have := (span R'' T).smul_mem (⟨b⁻¹, hbU.2.2⟩ : R'') hbT
      rwa [inv_smul_self hbU.2.1 hbU.2.2] at this
    ext x
    constructor
    · rintro ⟨hxR, -⟩
      have := (span R'' T).smul_mem (⟨x, hxR⟩ : R'') h1
      have e : (⟨x, hxR⟩ : R'') • (1 : K) = x := by
        show x * 1 = x
        rw [mul_one]
      rwa [e] at this
    · intro hx
      exact ⟨hTR hx, fun O' hO' hle => absurd (Set.mem_singleton_iff.1 hO' ▸ hle) hRO⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartDatumCover

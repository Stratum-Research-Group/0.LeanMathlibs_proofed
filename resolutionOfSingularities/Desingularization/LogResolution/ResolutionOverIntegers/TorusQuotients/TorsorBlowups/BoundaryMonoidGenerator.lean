import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.CoherentIdealSpan
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.PrincipalBoundaryGenerator
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K']

theorem setOf_mem_of_dominates_eq_of_unique {X : PointSpace k K} {J : IdealSheaf k K} {D R1 : Subalgebra k K}
    (huniq : ∀ R2 ∈ X, Dominates D R2 → R2 = R1) (hR1 : R1 ∈ X) (hd : Dominates D R1) :
    {f | ∃ R2 ∈ X, Dominates D R2 ∧ f ∈ J R2} = J R1 := by
  ext f
  constructor
  · rintro ⟨R2, hR2, hd2, hf⟩
    rwa [huniq R2 hR2 hd2] at hf
  · intro hf
    exact ⟨R1, hR1, hd, hf⟩

theorem exists_boundaryMonoid_generator_of_isPrincipalAt (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) {X : PointSpace k K} (hX : IsNormalVariety X) {J π : IdealSheaf k K}
    (hJ : IsCoherentIdeal X J) (hcos : IsCosupportedIn X J (pullback X π)) {R R' : Subalgebra k K'} (hRl : IsLocalSubalgebra R)
    (hDl : IsLocalSubalgebra (comapBase (K := K) R)) (hD'l : IsLocalSubalgebra (comapBase (K := K) R')) (hdom : Dominates R' R)
    {R1 : Subalgebra k K} (hR1 : R1 ∈ X) (hd1 : Dominates (comapBase (K := K) R) R1)
    (hP : IsPrincipalAt (pullToExtension (K' := K') X J) R) :
    ∃ g ∈ boundaryMonoid (pullback X π) (comapBase (K := K) R'),
      pullback X J (comapBase (K := K) R') = spanIn (comapBase (K := K) R') {g} := by
  haveI : FaithfulSMul k K' := faithfulSMul_of_isScalarTower (K := K)
  have hDD : Dominates (comapBase (K := K) R') (comapBase (K := K) R) := dominates_comapBase hdom
  have hd1' : Dominates (comapBase (K := K) R') R1 := dominates_trans hDD hd1
  have hu : ∀ R2 ∈ X, Dominates (comapBase (K := K) R) R2 → R2 = R1 :=
    fun R2 hR2 h => hv.dom_eq hX hR2 hR1 hDl h hd1
  have hu' : ∀ R2 ∈ X, Dominates (comapBase (K := K) R') R2 → R2 = R1 :=
    fun R2 hR2 h => hv.dom_eq hX hR2 hR1 hD'l h hd1'
  obtain ⟨g', hg'⟩ := hP
  have hgen : pullToExtension (K' := K') X J R = spanIn R ((algebraMap K K') '' J R1) := by
    unfold pullToExtension
    rw [setOf_mem_of_dominates_eq_of_unique hu hR1 hd1]
  obtain ⟨f1, hf1, hf10⟩ := exists_ne_zero_mem_of_isCoherentIdeal hv hX hJ hR1
  have hf1s : algebraMap K K' f1 ∈ spanIn R ((algebraMap K K') '' J R1) :=
    Submodule.subset_span ⟨f1, hf1, rfl⟩
  have hg0 : g' ≠ 0 := by
    intro h
    rw [← hgen, hg', h] at hf1s
    obtain ⟨r, hr⟩ := mem_spanIn_singleton_iff.1 hf1s
    rw [mul_zero] at hr
    exact hf10 ((map_eq_zero_iff _ (algebraMap K K').injective).1 hr.symm)
  obtain ⟨t, ⟨f₀, hf₀, rfl⟩, ht0, hspan⟩ := hb.gen_of_princ hRl hg0 (hgen.symm.trans hg')
  have hf₀0 : f₀ ≠ 0 := fun h => ht0 (by rw [h, map_zero])
  have key : ∀ f ∈ J R1, f / f₀ ∈ comapBase (K := K) R := by
    intro f hf
    have hfs : algebraMap K K' f ∈ spanIn R ((algebraMap K K') '' J R1) :=
      Submodule.subset_span ⟨f, hf, rfl⟩
    rw [hspan] at hfs
    obtain ⟨r, hr⟩ := mem_spanIn_singleton_iff.1 hfs
    refine (mem_comapBase (K := K)).2 ?_
    have h0 : algebraMap K K' f₀ ≠ 0 := ht0
    have e : algebraMap K K' (f / f₀) = (r : K') := by
      rw [map_div₀, ← hr, mul_div_cancel_right₀ _ h0]
    rw [e]
    exact r.2
  have hpull : pullback X J (comapBase (K := K) R') = spanIn (comapBase (K := K) R') (J R1) := by
    unfold pullback
    rw [setOf_mem_of_dominates_eq_of_unique hu' hR1 hd1']
  have hpullπ : pullback X π (comapBase (K := K) R') = spanIn (comapBase (K := K) R') (π R1) := by
    unfold pullback
    rw [setOf_mem_of_dominates_eq_of_unique hu' hR1 hd1']
  have hJR1 : J R1 ⊆ (R1 : Set K) := idealSheaf_subset_of_isCoherentIdeal X J hX hJ R1 hR1
  have hSpanEq : spanIn (comapBase (K := K) R') (J R1) = spanIn (comapBase (K := K) R') {f₀} := by
    apply Set.Subset.antisymm
    · unfold spanIn
      refine Submodule.span_le.2 (fun f hf => ?_)
      exact mem_spanIn_singleton_iff.2 ⟨⟨f / f₀, hDD.1 (key f hf)⟩, div_mul_cancel₀ f hf₀0⟩
    · unfold spanIn
      exact Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.subset_span hf₀))
  have hf₀R : f₀ ∈ comapBase (K := K) R' := hd1'.1 (hJR1 hf₀)
  refine ⟨f₀, ⟨hf₀R, hf₀0, ?_⟩, hpull.trans hSpanEq⟩
  rw [hpullπ]
  apply spanIn_subset_radicalIn hf₀R
  intro x hx
  have hx1 : x ∈ pullback X π R1 := Submodule.subset_span ⟨R1, hR1, dominates_refl R1, hx⟩
  obtain ⟨hxR1, n, hn⟩ := hcos R1 hR1 hx1
  refine ⟨hd1'.1 hxR1, n, ?_⟩
  rw [← hSpanEq]
  exact spanIn_mono_subalgebra hd1'.1 hn
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.PrincipalBoundaryGenerator

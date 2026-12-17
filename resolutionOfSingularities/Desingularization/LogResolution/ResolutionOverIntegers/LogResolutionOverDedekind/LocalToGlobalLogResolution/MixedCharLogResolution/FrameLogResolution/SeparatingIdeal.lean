import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SeparatingElement
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SeparatingIdeal

universe u
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem mem_spanIn_separatingIdeal {R O O' : Subalgebra k K} {b : K} (hbR : b ∈ R)
    (hb : (R ≤ O → b ∈ nonUnitsIn O) ∨ (R ≤ O' → b ∈ nonUnitsIn O')) : b ∈ spanIn R (separatingIdeal O O' R) := by
  apply Submodule.subset_span
  apply Submodule.subset_span
  rcases hb with hb | hb
  · refine Or.inl ⟨hbR, fun O2 h2 hle => ?_⟩
    rw [Set.mem_singleton_iff] at h2
    subst h2
    exact hb hle
  · refine Or.inr ⟨hbR, fun O2 h2 hle => ?_⟩
    rw [Set.mem_singleton_iff] at h2
    subst h2
    exact hb hle

theorem isCosupportedIn_separatingIdeal (hV : VarietyProperties k) (hI : IdealSheafProperties k) {W : PointSpace k K} (hW : IsNormalVariety W) {π : IdealSheaf k K} (hπ : IsCoherentIdeal W π)
    {O O' : Subalgebra k K} (hO : IsValuationSubalgebra O) (hO' : IsValuationSubalgebra O')
    (hoff : ∀ S ∈ W, S ≤ O → S ≤ O' → (1 : K) ∉ π S) : IsCosupportedIn W (separatingIdeal O O') π := by
  intro R hR f hf
  have hfR : f ∈ R := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties.ideal_subset (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties.isOpenSubspace_self hW) hπ hR hf
  refine ⟨hfR, ?_⟩
  by_cases hboth : R ≤ O ∧ R ≤ O'
  swap
  · refine ⟨1, ?_⟩
    rw [pow_one]
    have h1 : (1 : K) ∈ spanIn R (separatingIdeal O O' R) := mem_spanIn_separatingIdeal R.one_mem (by
      by_cases h : R ≤ O
      · exact Or.inr (fun h' => absurd ⟨h, h'⟩ hboth)
      · exact Or.inl (fun h' => absurd h' h))
    have hm := Submodule.smul_mem _ (⟨f, hfR⟩ : R) h1
    have e : ((⟨f, hfR⟩ : R) • (1 : K)) = f := by
      show f * 1 = f
      exact mul_one f
    rw [e] at hm
    exact hm
  obtain ⟨hRO, hRO'⟩ := hboth
  let I : Ideal R := Submodule.comap (Algebra.linearMap R K) (Submodule.span R (separatingIdeal O O' R))
  have hrad : (⟨f, hfR⟩ : R) ∈ I.radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro q ⟨hIq, hq⟩
    by_contra hfq
    have hS : localizationAt R q ∈ spec R := ⟨q, hq, rfl⟩
    obtain ⟨hSW, hRS⟩ := (hV.gen hW hR).1 hS
    have hinv : ∀ b : R, b ∉ q → ((b : K))⁻¹ ∈ localizationAt R q := fun b hb =>
      Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
    have hle : ∀ O2 : Subalgebra k K, R ≤ O2 →
        (∀ b ∈ R, (R ≤ O2 → b ∈ nonUnitsIn O2) → b ∈ spanIn R (separatingIdeal O O' R)) → localizationAt R q ≤ O2 := by
      intro O2 hRO2 hm
      refine Algebra.adjoin_le (Set.union_subset hRO2 ?_)
      rintro _ ⟨b, hb, rfl⟩
      have hbU : IsUnitIn O2 (b : K) := by
        by_contra hn
        exact hb (hIq (show b ∈ I from hm b b.2 (fun _ => ⟨hRO2 b.2, hn⟩)))
      exact hbU.2.2
    have hSO := hle O hRO (fun b hb h => mem_spanIn_separatingIdeal hb (Or.inl h))
    have hSO' := hle O' hRO' (fun b hb h => mem_spanIn_separatingIdeal hb (Or.inr h))
    apply hoff _ hSW hSO hSO'
    have hf0 : f ≠ 0 := fun h =>
      hfq (by
        have e : (⟨f, hfR⟩ : R) = 0 := Subtype.ext h
        rw [e]
        exact q.zero_mem)
    have hfS : f ∈ spanIn (localizationAt R q) (π R) := Submodule.subset_span hf
    have e : (1 : K) = f⁻¹ * f := (inv_mul_cancel₀ hf0).symm
    rw [e, hI.gen hW hπ hR hSW hRS]
    exact Submodule.smul_mem _ (⟨f⁻¹, hinv _ hfq⟩ : localizationAt R q) hfS
  obtain ⟨n, hn⟩ := hrad
  have h2 : (Algebra.linearMap R K) ((⟨f, hfR⟩ : R) ^ n) ∈ Submodule.span R (separatingIdeal O O' R) := hn
  rw [Algebra.linearMap_apply, map_pow] at h2
  exact ⟨n, h2⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SeparatingIdeal

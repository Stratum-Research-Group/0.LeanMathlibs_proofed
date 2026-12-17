import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.DvrMonomialUnits
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid
namespace MonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

lemma spanIn_subset {R : Subalgebra k K} {S : Set K} (hS : S ⊆ R) : spanIn R S ⊆ R := by
  suffices H : ∀ x, x ∈ Submodule.span R S → x ∈ R from fun x hx => H x hx
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx => rw [Subalgebra.smul_def]; exact R.mul_mem r.2 hx

lemma nonUnitsIn_eq_spanIn_of_maximalIdeal_eq_span (hB : ChartAxioms k) {ξ : Subalgebra k K} [IsLocalRing ξ] {ϖ : ξ}
    (h : IsLocalRing.maximalIdeal ξ = Ideal.span {ϖ}) : nonUnitsIn ξ = spanIn ξ {(ϖ : K)} := by
  have himg : ((↑) '' ({ϖ} : Set ξ) : Set K) = {(ϖ : K)} := by simp
  ext z; constructor
  · rintro ⟨hz, hnu⟩
    have h1 : (⟨z, hz⟩ : ξ) ∈ IsLocalRing.maximalIdeal ξ := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact fun hu => hnu ((hB.isU_iff _).mpr hu)
    rw [h] at h1
    have := coe_mem_spanIn_of_mem_span h1
    rwa [himg] at this
  · intro hz
    have hzξ : z ∈ ξ := spanIn_subset (by intro w hw; rw [Set.mem_singleton_iff.mp hw]; exact ϖ.2) hz
    refine ⟨hzξ, fun hu => ?_⟩
    have h1 : (⟨z, hzξ⟩ : ξ) ∈ Ideal.span {ϖ} := by
      apply mem_span_of_mem_spanIn; rw [himg]; exact hz
    rw [← h, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h1
    exact h1 ((hB.isU_iff _).mp hu)

lemma exists_mem_components_not_isUnitIn (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k)
    (hKr : KrullDomainProperty k) {X V : PointSpace k K} {π₀ : IdealSheaf k K} (hGS : IsGoodLogSetting X π₀ V) {η : Subalgebra k K} (hηV : η ∈ V)
    {f : K} (hfM : f ∈ boundaryMonoid (pullback X π₀) η) (hfN : ¬ IsUnitIn η f) :
    ∃ ξ ∈ components V (pullback X π₀) η, ¬ IsUnitIn ξ f := by
  obtain ⟨hX, hπ₀, hVv, hOv, hgood, hpX, hPS⟩ := id hGS
  have hVo : IsOpenSubspace V V := ⟨subset_rfl, fun R hR => hV.pt hVv hR⟩
  have hπ : IsCoherentIdeal V (pullback X π₀) := (hI.pull_idl hX hVo hOv hπ₀).1
  obtain ⟨A, hA, hηA, -⟩ := hV.pt hVv hηV
  obtain ⟨ξ, hξη, hdvr, hfξ⟩ := hKr.ex ⟨A, hA, hηA⟩ ⟨hfM.1, hfN⟩ hfM.2.1
  have hξ := (hV.gen hVv hηV).mp hξη
  have hfMξ := mem_boundaryMonoid_pullback_of_le hB hV hI hX hπ₀ hVv hOv hηV hξ.1 hξ.2 hfM
  have hNU := nonUnitsIn_subset_radicalIn_of_dvr hB ⟨hfMξ.1, hfξ⟩ hfMξ.2.1
  have hst : IsStratum (pullback X π₀) ξ := ⟨hgood ξ hξ.1, fun x hx => radicalIn_subset_of_subset (by
      intro z hz; rw [Set.mem_singleton_iff.mp hz]; exact ⟨⟨hfMξ.1, hfξ⟩, hfMξ⟩) (hNU hx)⟩
  obtain ⟨Aξ, hAξ, hξAξ, -⟩ := hV.pt hVv hξ.1
  have hPtξ : IsChartPoint ξ := ⟨Aξ, hAξ, hξAξ⟩
  obtain ⟨C⟩ := hgood ξ hξ.1
  have hc0 : C.c = 0 := numParameters_eq_zero hB hPtξ C hst.2
  have hLξ : IsLocalSubalgebra ξ := (hB.spec_iff.mp hξAξ).1
  let T : Set K := {g | ∃ a ∈ C.Q, a ≠ 0 ∧ g = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a}
  have hmaxT : nonUnitsIn ξ = spanIn ξ T := by
    have : IsEmpty (Fin C.c) := by rw [hc0]; infer_instance
    rw [C.maxl, Set.range_eq_empty, Set.union_empty]; rfl
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible ξ
  have hϖM := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have hϖ0 : (ϖ : K) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
  obtain ⟨t, ⟨a₁, ha₁, ha₁0, rfl⟩, -, ht⟩ :=
    hB.gen_of_princ hLξ hϖ0 (hmaxT.symm.trans (nonUnitsIn_eq_spanIn_of_maximalIdeal_eq_span hB hϖM))
  have hmaxt : nonUnitsIn ξ = spanIn ξ {Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a₁} := hmaxT.trans ht
  have hπξ : pullback X π₀ ξ ⊆ ξ := (hI.at_pt hVo hπ hξ.1).1
  obtain ⟨htM, htN⟩ := monomial_mem_boundaryMonoid hπξ C ha₁
  refine ⟨ξ, ⟨hξ.1, hξ.2, hst, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a₁, htM, (htN.mpr ha₁0).2, fun m hm => ?_⟩, hfξ⟩
  exact exists_isUnitIn_div_pow_of_dvr hB htM.1 hmaxt hm.1 hm.2.1

lemma le_of_isStratum_of_not_isUnitIn_monomial (hB : ChartAxioms k) (hV : VarietyProperties k) {π : IdealSheaf k K}
    {V : PointSpace k K} (hVv : IsNormalVariety V) {A' : Subalgebra k K} {r : ℕ} {e : Fin r → Kˣ}
    {Q : AddSubmonoid (Fin r → ℤ)} (hL : IsToricChart π A' e Q) (hA'V : spec A' ⊆ V) {ξ ηG : Subalgebra k K} (hξV : ξ ∈ V)
    (hA'ξ : A' ≤ ξ) (hst : IsStratum π ξ) (hηGs : ηG ∈ spec ξ)
    (hnu : ∀ b ∈ Q, ¬ IsUnitIn ξ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e b) → ¬ IsUnitIn ηG (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e b)) : ηG ≤ ξ := by
  have hξA' : ξ ∈ spec A' := hV.chart_mem hVv hA'V hξV hA'ξ
  have hPtξ : IsChartPoint ξ := ⟨A', hL.1, hξA'⟩
  obtain ⟨hLηG, hξηG, hloc⟩ := hB.spec_iff.mp hηGs
  obtain ⟨Cξ, φ, hCQ, hφU⟩ := (hL.2.2.2 ξ hξA')
  have hmono : ∀ z ∈ nonUnitsIn ξ ∩ boundaryMonoid π ξ, z ∈ nonUnitsIn ηG := by
    rintro z ⟨hzN, hzM⟩
    obtain ⟨b', hb', hzb⟩ := exists_isUnitIn_div_monomial Cξ hzM
    rw [hCQ] at hb'
    obtain ⟨b, hb, rfl⟩ := AddSubmonoid.mem_map.mp hb'
    have hu : IsUnitIn ξ (z / Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e b) :=
      isUnitIn_div_of_isUnitIn_div_common (monomial_ne_zero Cξ.e (φ b)) (monomial_ne_zero e b) hzb (hφU b)
    have hbn : ¬ IsUnitIn ξ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e b) := fun h => hzN.2 (isUnitIn_of_isUnitIn_div (monomial_ne_zero e b) hu h)
    refine ⟨hξηG hzN.1, fun hzU => hnu b hb hbn ?_⟩
    have h1 := isUnitIn_div hzU (isUnitIn_of_le hξηG hu)
    have e1 : z / (z / Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e b) = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e b := by field_simp [hzU.2.1]
    rwa [e1] at h1
  intro w hw
  obtain ⟨a', ha', b', hb', hb'U, rfl⟩ := hloc w hw
  have hb'ξ : IsUnitIn ξ b' := by
    by_contra hn
    obtain ⟨-, n, hn'⟩ := hst.2 ⟨hb', hn⟩
    have h2 : spanIn ξ (nonUnitsIn ξ ∩ boundaryMonoid π ξ) ⊆ nonUnitsIn ηG := by
      intro w hw
      rw [← hB.nonU_add hLηG]
      exact spanIn_subset_of_le hξηG _ (spanIn_mono hmono hw)
    exact (h2 hn').2 (isUnitIn_pow hb'U n)
  rw [div_eq_mul_inv]; exact ξ.mul_mem ha' hb'ξ.2.2
end
end MonomialCoordinates
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization

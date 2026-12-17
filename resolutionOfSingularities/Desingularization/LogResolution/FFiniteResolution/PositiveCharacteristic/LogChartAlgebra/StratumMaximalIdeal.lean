import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.DvrUniformizerPower
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
namespace BoundaryValuations
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma spanIn_subset {R : Subalgebra k K} {S : Set K} (hS : S ⊆ R) : spanIn R S ⊆ R := by
  suffices H : ∀ x, x ∈ Submodule.span R S → x ∈ R from fun x hx => H x hx
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx => rw [Subalgebra.smul_def]; exact R.mul_mem r.2 hx

lemma nonUnitsIn_eq_spanIn_of_maximalIdeal_eq_span (hB : SubalgebraSpecProperties k) {ξ : Subalgebra k K} [IsLocalRing ξ] {ϖ : ξ}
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
      apply mem_ideal_span_of_mem_spanIn; rw [himg]; exact hz
    rw [← h, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h1
    exact h1 ((hB.isU_iff _).mp hu)

lemma exists_mem_components_not_isUnitIn (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hMonomialsMemMono : LogCharts.MonomialsMemMono k) (hNoFreeParamsAtMonomialPoint : LogCharts.NoFreeParamsAtMonomialPoint k)
    (hKr : KrullProperty k) {X V : BirationalSpace k K} {π₀ : IdealSheaf k K} (hGS : IsGoodOver X π₀ V) {η : Subalgebra k K} (hηV : η ∈ V)
    {f : K} (hfM : f ∈ monomials (pullback X π₀) η) (hfN : ¬ IsUnitIn η f) :
    ∃ ξ ∈ components V (pullback X π₀) η, ¬ IsUnitIn ξ f := by
  obtain ⟨hX, hπ₀, hVv, hOv, hgood⟩ := hGS
  have hVo : IsOpenIn V V := ⟨subset_rfl, fun R hR => hV.pt hVv hR⟩
  have hπ : IsCoherentIdeal V (pullback X π₀) := (hI.pull_idl hX hVo hOv hπ₀).1
  obtain ⟨A, hA, hηA, -⟩ := hV.pt hVv hηV
  obtain ⟨ξ, hξη, hdvr, hfξ⟩ := hKr.ex ⟨A, hA, hηA⟩ ⟨hfM.1, hfN⟩ hfM.2.1
  have hξ := (hV.gen hVv hηV).mp hξη
  have hfMξ := mem_monomials_pullback_of_le hB hV hI hX hπ₀ hVv hOv hηV hξ.1 hξ.2 hfM
  have hNU := nonUnitsIn_subset_radicalIn_of_isDiscreteValuationRing hB ⟨hfMξ.1, hfξ⟩ hfMξ.2.1
  have hst : IsStratum (pullback X π₀) ξ := ⟨hgood ξ hξ.1, fun x hx => radicalIn_mono (by
      intro z hz; rw [Set.mem_singleton_iff.mp hz]; exact ⟨⟨hfMξ.1, hfξ⟩, hfMξ⟩) (hNU hx)⟩
  obtain ⟨Aξ, hAξ, hξAξ, -⟩ := hV.pt hVv hξ.1
  have hPtξ : IsPoint ξ := ⟨Aξ, hAξ, hξAξ⟩
  obtain ⟨C⟩ := hgood ξ hξ.1
  have hc0 : C.c = 0 := hNoFreeParamsAtMonomialPoint K (pullback X π₀) ξ hPtξ C hst.2
  have hLξ : IsLocalSubalgebra ξ := (hB.spec_iff.mp hξAξ).1
  let T : Set K := {g | ∃ a ∈ C.Q, a ≠ 0 ∧ g = LogCharts.laurentMonomial C.e a}
  have hmaxT : nonUnitsIn ξ = spanIn ξ T := by
    have : IsEmpty (Fin C.c) := by rw [hc0]; infer_instance
    rw [C.maxl, Set.range_eq_empty, Set.union_empty]; rfl
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible ξ
  have hϖM := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have hϖ0 : (ϖ : K) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
  obtain ⟨t, ⟨a₁, ha₁, ha₁0, rfl⟩, -, ht⟩ :=
    hB.gen_of_princ hLξ hϖ0 (hmaxT.symm.trans (nonUnitsIn_eq_spanIn_of_maximalIdeal_eq_span hB hϖM))
  have hmaxt : nonUnitsIn ξ = spanIn ξ {LogCharts.laurentMonomial C.e a₁} := hmaxT.trans ht
  have hπξ : pullback X π₀ ξ ⊆ ξ := (hI.at_pt hVo hπ hξ.1).1
  obtain ⟨htM, htN⟩ := hMonomialsMemMono K (pullback X π₀) ξ hPtξ hπξ C a₁ ha₁
  refine ⟨ξ, ⟨hξ.1, hξ.2, hst, LogCharts.laurentMonomial C.e a₁, htM, (htN.mpr ha₁0).2, fun m hm => ?_⟩, hfξ⟩
  exact exists_isUnitIn_div_pow_of_isDiscreteValuationRing hB htM.1 hmaxt hm.1 hm.2.1

lemma le_of_isStratum_of_not_isUnitIn_laurentMonomial (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hCG : LogCharts.LogChartPointHasLogCoord k) (hMonomialDivisorUnitMul : LogCharts.MonomialDivisorEqUnitMulMonomial k) {π : IdealSheaf k K}
    {V : BirationalSpace k K} (hVv : IsNormalSeparatedVariety V) {A' : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ}
    {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}
    (hL : LogCharts.IsLogChart π A' e Q y W a₀) (hA'V : spec A' ⊆ V) {ξ ηG : Subalgebra k K} (hξV : ξ ∈ V)
    (hA'ξ : A' ≤ ξ) (hst : IsStratum π ξ) (hηGs : ηG ∈ spec ξ)
    (hnu : ∀ b ∈ Q, ¬ IsUnitIn ξ (LogCharts.laurentMonomial e b) → ¬ IsUnitIn ηG (LogCharts.laurentMonomial e b)) : ηG ≤ ξ := by
  have hξA' : ξ ∈ spec A' := hV.chart_mem hVv hA'V hξV hA'ξ
  have hPtξ : IsPoint ξ := ⟨A', hL.1, hξA'⟩
  obtain ⟨hLηG, hξηG, hloc⟩ := hB.spec_iff.mp hηGs
  obtain ⟨Cξ, φ, -, hCQ, -, hφU, -⟩ := hCG K π A' r c d e Q y W a₀ hL ξ hξA'
  have hmono : ∀ z ∈ nonUnitsIn ξ ∩ monomials π ξ, z ∈ nonUnitsIn ηG := by
    rintro z ⟨hzN, hzM⟩
    obtain ⟨b', hb', hzb⟩ := hMonomialDivisorUnitMul K π ξ hPtξ Cξ z hzM
    rw [hCQ] at hb'
    obtain ⟨b, hb, rfl⟩ := AddSubmonoid.mem_map.mp hb'
    have hu : IsUnitIn ξ (z / LogCharts.laurentMonomial e b) :=
      isUnitIn_div_of_isUnitIn_div_of_isUnitIn_div (laurentMonomial_ne_zero Cξ.e (φ b)) (laurentMonomial_ne_zero e b) hzb (hφU b)
    have hbn : ¬ IsUnitIn ξ (LogCharts.laurentMonomial e b) := fun h => hzN.2 (isUnitIn_of_isUnitIn_div_of_isUnitIn (laurentMonomial_ne_zero e b) hu h)
    refine ⟨hξηG hzN.1, fun hzU => hnu b hb hbn ?_⟩
    have h1 := isUnitIn_div hzU (isUnitIn_of_le hξηG hu)
    have e1 : z / (z / LogCharts.laurentMonomial e b) = LogCharts.laurentMonomial e b := by field_simp [hzU.2.1]
    rwa [e1] at h1
  intro w hw
  obtain ⟨a', ha', b', hb', hb'U, rfl⟩ := hloc w hw
  have hb'ξ : IsUnitIn ξ b' := by
    by_contra hn
    obtain ⟨-, n, hn'⟩ := hst.2 ⟨hb', hn⟩
    have h2 : spanIn ξ (nonUnitsIn ξ ∩ monomials π ξ) ⊆ nonUnitsIn ηG := by
      intro w hw
      rw [← hB.nonU_add hLηG]
      exact spanIn_mono_subalgebra hξηG _ (spanIn_mono hmono hw)
    exact (h2 hn').2 (isUnitIn_pow hb'U n)
  rw [div_eq_mul_inv]; exact ξ.mul_mem ha' hb'ξ.2.2
end
end BoundaryValuations
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels

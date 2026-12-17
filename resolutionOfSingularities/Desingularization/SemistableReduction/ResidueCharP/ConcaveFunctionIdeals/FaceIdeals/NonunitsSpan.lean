import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdeals.NonunitsRadicalOverDvr
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdeals.BoundaryComponentValuation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata
namespace GeneratedFaces
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

lemma span_subset_of_subset {R : Subalgebra vk.integer K} {S : Set K} (hS : S ⊆ R) : span R S ⊆ R := by
  suffices H : ∀ x, x ∈ Submodule.span R S → x ∈ R from fun x hx => H x hx
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx => rw [Subalgebra.smul_def]; exact R.mul_mem r.2 hx

lemma nonunitsIn_eq_span_of_maximalIdeal_eq_span (hB : SpecLocalizationProperties vk) {ξ : Subalgebra vk.integer K} [IsLocalRing ξ] {ϖ : ξ}
    (h : IsLocalRing.maximalIdeal ξ = Ideal.span {ϖ}) : nonunitsIn ξ = span ξ {(ϖ : K)} := by
  have himg : ((↑) '' ({ϖ} : Set ξ) : Set K) = {(ϖ : K)} := by simp
  ext z; constructor
  · rintro ⟨hz, hnu⟩
    have h1 : (⟨z, hz⟩ : ξ) ∈ IsLocalRing.maximalIdeal ξ := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact fun hu => hnu ((hB.isU_iff _).mpr hu)
    rw [h] at h1
    have := coe_mem_span_of_mem_ideal_span h1
    rwa [himg] at this
  · intro hz
    have hzξ : z ∈ ξ := span_subset_of_subset (by intro w hw; rw [Set.mem_singleton_iff.mp hw]; exact ϖ.2) hz
    refine ⟨hzξ, fun hu => ?_⟩
    have h1 : (⟨z, hzξ⟩ : ξ) ∈ Ideal.span {ϖ} := by
      apply mem_ideal_span_of_mem_span; rw [himg]; exact hz
    rw [← h, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h1
    exact h1 ((hB.isU_iff _).mp hu)

lemma exists_componentsThrough_not_isUnitIn (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hMQ : LogCharts.TermMemMonomialsAndNonUnitIff vk) (hSC : LogCharts.NoFreeCoordOfRadicalMonomials vk)
    (hKr : KrullDomainProperty vk) (hD : Desingularization.SemistableReduction.LevelIdeals.IsDiscretelyValued vk) {X V : ModelSpace vk K} {π₀ : IdealSheaf vk K} (hGS : IsGoodModel X π₀ V)
    {η : Subalgebra vk.integer K} (hηV : η ∈ V)
    {f : K} (hfM : f ∈ monomials (pullback X π₀) η) (hfN : ¬ IsUnitIn η f) :
    ∃ ξ ∈ componentsThrough V (pullback X π₀) η, ¬ IsUnitIn ξ f := by
  obtain ⟨hX, hπ₀, hVv, hOv, hgood⟩ := hGS
  have hVo : IsOpenSubspace V V := ⟨subset_rfl, fun R hR => hV.pt hVv hR⟩
  have hπ : IsCoherentIdealSheaf V (pullback X π₀) := (hI.pull_idl hX hVo hOv hπ₀).1
  obtain ⟨A, hA, hηA, -⟩ := hV.pt hVv hηV
  obtain ⟨ξ, hξη, hrk1, hfξ⟩ := hKr.ex ⟨A, hA, hηA⟩ ⟨hfM.1, hfN⟩ hfM.2.1
  have hξ := (hV.gen hVv hηV).mp hξη
  obtain ⟨Aξ, hAξ, hξAξ, -⟩ := hV.pt hVv hξ.1
  have hPtξ : IsPoint ξ := ⟨Aξ, hAξ, hξAξ⟩
  have hdvr : IsDiscreteValuationRing ξ := Desingularization.SemistableReduction.LevelIdeals.isDiscreteValuationRing_of_isRankOneValuation hB hD hPtξ hrk1
  have hfMξ := mem_monomials_pullback_of_le_of_isOver hB hV hI hX hπ₀ hVv hOv hηV hξ.1 hξ.2 hfM
  have hNU := nonunitsIn_subset_radical_of_dvr hB ⟨hfMξ.1, hfξ⟩ hfMξ.2.1
  have hst : IsStratum (pullback X π₀) ξ := ⟨hgood ξ hξ.1, fun x hx => radical_subset_radical_of_subset (by
      intro z hz; rw [Set.mem_singleton_iff.mp hz]; exact ⟨⟨hfMξ.1, hfξ⟩, hfMξ⟩) (hNU hx)⟩
  obtain ⟨C⟩ := hgood ξ hξ.1
  have hc0 : C.c = 0 := hSC K (pullback X π₀) ξ hPtξ C hst.2
  have hLξ : IsLocalSubalgebra ξ := (hB.spec_iff.mp hξAξ).1
  let T : Set K := {g | ∃ q ∈ polytopeMonoid vk C.t, q.1 ≠ 0 ∧ (q.1⁻¹, -q.2) ∉ polytopeMonoid vk C.t ∧ g = monomialTerm C.e q}
  have hmaxT : nonunitsIn ξ = span ξ T := by
    have : IsEmpty (Fin C.c) := by rw [hc0]; infer_instance
    rw [C.maxl, Set.range_eq_empty, Set.union_empty]
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible ξ
  have hϖM := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have hϖ0 : (ϖ : K) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
  obtain ⟨t, ⟨a₁, ha₁, ha₁1, ha₁0, rfl⟩, -, ht⟩ :=
    hB.gen_of_princ hLξ hϖ0 (hmaxT.symm.trans (nonunitsIn_eq_span_of_maximalIdeal_eq_span hB hϖM))
  have hmaxt : nonunitsIn ξ = span ξ {monomialTerm C.e a₁} := hmaxT.trans ht
  have hπξ : pullback X π₀ ξ ⊆ ξ := (hI.at_pt hVo hπ hξ.1).1
  obtain ⟨htM, htN⟩ := hMQ K (pullback X π₀) ξ hPtξ hπξ C a₁ ha₁ ha₁1
  refine ⟨ξ, ⟨hξ.1, hξ.2, hst, monomialTerm C.e a₁, htM, (htN.mpr ha₁0).2, fun m hm => ?_⟩, hfξ⟩
  exact exists_isUnitIn_div_pow_of_dvr hB htM.1 hmaxt hm.1 hm.2.1

lemma le_of_isStratum_of_not_isUnitIn_monomialTerm (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hCG : LogCharts.PointsOfLogChartGood vk) (hMF : LogCharts.MonomialEqUnitMulTerm vk) {π : IdealSheaf vk K}
    {V : ModelSpace vk K} (hVv : IsSeparatedVariety V) {A' : Subalgebra vk.integer K} {r c d : ℕ} {e : Fin r → Kˣ}
    {Q : Set (k × (Fin r → ℤ))} {y : Fin c → K} {W : Fin d → K} {a₀ : k × (Fin r → ℤ)}
    (hL : LogCharts.IsLogChart π A' e Q y W a₀) (hA'V : spec A' ⊆ V) {ξ ηG : Subalgebra vk.integer K} (hξV : ξ ∈ V)
    (hA'ξ : A' ≤ ξ) (hst : IsStratum π ξ) (hηGs : ηG ∈ spec ξ)
    (hnu : ∀ b ∈ Q, b.1 ≠ 0 → ¬ IsUnitIn ξ (monomialTerm e b) → ¬ IsUnitIn ηG (monomialTerm e b)) : ηG ≤ ξ := by
  have hξA' : ξ ∈ spec A' := hV.chart_mem hVv hA'V hξV hA'ξ
  obtain ⟨hLηG, hξηG, hloc⟩ := hB.spec_iff.mp hηGs
  have hmono : ∀ z ∈ nonunitsIn ξ ∩ monomials π ξ, z ∈ nonunitsIn ηG := by
    rintro z ⟨hzN, hzM⟩
    obtain ⟨b, hb, hb1, hu⟩ := exists_isUnitIn_div_monomialTerm_of_isLogChart hCG hMF hL hξA' hzM
    have hb0 := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero e hb1
    have hbn : ¬ IsUnitIn ξ (monomialTerm e b) := fun h => hzN.2 (isUnitIn_of_div hb0 hu h)
    refine ⟨hξηG hzN.1, fun hzU => hnu b hb hb1 hbn ?_⟩
    have h1 := isUnitIn_div hzU (isUnitIn_mono hξηG hu)
    have e1 : z / (z / monomialTerm e b) = monomialTerm e b := by field_simp [hzU.2.1]
    rwa [e1] at h1
  intro w hw
  obtain ⟨a', ha', b', hb', hb'U, rfl⟩ := hloc w hw
  have hb'ξ : IsUnitIn ξ b' := by
    by_contra hn
    obtain ⟨-, n, hn'⟩ := hst.2 ⟨hb', hn⟩
    have h2 : span ξ (nonunitsIn ξ ∩ monomials π ξ) ⊆ nonunitsIn ηG := by
      intro w hw
      rw [← hB.nonU_add hLηG]
      exact span_subset_span_of_le hξηG _ (span_mono hmono hw)
    exact (h2 hn').2 (isUnitIn_pow hb'U n)
  rw [div_eq_mul_inv]; exact ξ.mul_mem ha' hb'ξ.2.2
end
end GeneratedFaces
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata

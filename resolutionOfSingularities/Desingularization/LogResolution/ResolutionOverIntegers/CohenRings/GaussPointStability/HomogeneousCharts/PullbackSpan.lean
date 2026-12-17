import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.PullbackSpanPower
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.PullbackSpan
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.HomogeneousNormalChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.TranscendentalLastCoordinate
universe u

section
variable {k K K' K'' : Type u} [CommRing k] [IsLocalRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K''] [FaithfulSMul k K'']
  [Algebra K K''] [Algebra K' K''] [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem pullback_comapBase_eq_spanIn (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {e mt : ℕ} {s : Fin e → k}
    {t : Fin mt → k} {φ : k →+* k} {V : PerfectCompleteValuation p O}
    {F₀ : EquivariantBoundaryVariety k K 0} {N l : ℕ} {X' : FrameOverBase F₀ l K'} {X'' : FrameOverBase F₀ (l + 1) K''} {Nn Dd : IdealSheaf k K'} {r : ℕ}
    {T : K''} {Wp Vp : PointSpace k K''} (H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorusDescentHypotheses red s t φ V F₀ N l X' X'' Nn Dd r T Wp Vp) {S : Subalgebra k K''}
    (hS : IsLocalSubalgebra S) {R₁ : Subalgebra k K''} (hR₁ : R₁ ∈ Vp) (hd : Dominates S R₁) {R₂ : Subalgebra k K''}
    (hR₂ : R₂ ∈ X''.F.X) (hd₂ : Dominates S R₂) {h₀ : K} (hh₀ : h₀ ≠ 0)
    (hpi : pullback X''.F.X X''.F.π S = spanIn S {algebraMap K K'' h₀}) :
    pullback X'.F.X X'.F.π (comapBase (K := K') S) = spanIn (comapBase (K := K') S) {algebraMap K K' h₀} := by
  obtain ⟨-, -, -, -, hbase, -, -, -, -, -, -, -, -, -, -, hu, -, -⟩ := H
  obtain ⟨-, hsncB⟩ := hbase
  obtain ⟨m₁, m₂, h1, -, hU⟩ := hu R₁ hR₁
  have hm₁ : algebraMap K' K'' m₁ ≠ 0 := by
    intro h0; apply hU.2.1; rw [map_div₀, h0, div_zero, zero_mul]
  obtain ⟨R₀', hR₀', hd₀'⟩ := WeightIdealPullback.exists_dominates_of_mem_pullToExtension (X := X'.F.X) (J := Nn)
    (by rw [h1]; exact Submodule.subset_span rfl) hm₁
  have hdS0 : Dominates (comapBase (K := K') S) R₀' := ToricExtensionRegularity.dominates_trans (ToricExtensionRegularity.dominates_comapBase hd) hd₀'
  have hlS' : IsLocalSubalgebra (comapBase (K := K') S) := CubeExtension.isLocalSubalgebra_comapBase hS
  have hlS : IsLocalSubalgebra (comapBase (K := K) S) := CubeExtension.isLocalSubalgebra_comapBase hS
  obtain ⟨R₃, hR₃, hd₃⟩ : ∃ R₃ ∈ F₀.X, Dominates (comapBase (K := K) R₀') R₃ := by
    obtain ⟨A, hA, hRA, hAX⟩ := ToricResolution.SimplicialReduction.exists_isNormalAffineChart_mem_spec_subset X'.F.var hR₀'
    obtain ⟨S', -, -, ⟨f, hfS, hf0⟩, hS'⟩ := X'.F.idl A hA hAX
    have : f ∈ X'.F.π R₀' := by rw [hS' R₀' hRA]; exact Submodule.subset_span hfS
    rw [X'.piEq R₀' hR₀'] at this
    exact WeightIdealPullback.exists_dominates_of_mem_pullToExtension this hf0
  obtain ⟨g, hg⟩ := (hsncB R₃ hR₃).2
  have hdown : pullback X'.F.X X'.F.π (comapBase (K := K') S) = spanIn (comapBase (K := K') S) {algebraMap K K' g} := by
    rw [hI.pull_at X'.F.var hR₀' hlS' hdS0, X'.piEq R₀' hR₀',
      pullToExtension_eq_spanIn hV F₀.var hR₃ (isLocalSubalgebra_comapBase_of_mem_space hB hR₀') hd₃ hg, RatioLevelIdeal.spanIn_spanIn_of_le hdS0.1]
  have hdS3 : Dominates (comapBase (K := K) S) R₃ := by
    rw [← WeightIdealPullback.comapBase_comapBase (K' := K')]; exact ToricExtensionRegularity.dominates_trans (ToricExtensionRegularity.dominates_comapBase hdS0) hd₃
  have hup : pullback X''.F.X X''.F.π S = spanIn S {algebraMap K K'' g} := by
    rw [hI.pull_at X''.F.var hR₂ hS hd₂, X''.piEq R₂ hR₂]
    by_cases hc : ∃ R₄ ∈ F₀.X, Dominates (comapBase (K := K) R₂) R₄
    · obtain ⟨R₄, hR₄, hd₄⟩ := hc
      have hd4S : Dominates (comapBase (K := K) S) R₄ := ToricExtensionRegularity.dominates_trans (ToricExtensionRegularity.dominates_comapBase hd₂) hd₄
      have he : R₄ = R₃ := hV.dom_eq F₀.var hR₄ hR₃ hlS hd4S hdS3
      subst he
      rw [pullToExtension_eq_spanIn hV F₀.var hR₄ (isLocalSubalgebra_comapBase_of_mem_space hB hR₂) hd₄ hg, RatioLevelIdeal.spanIn_spanIn_of_le hd₂.1]
    · exfalso
      have hempty : pullToExtension F₀.X F₀.π R₂ = spanIn R₂ {0} := by
        have : ((algebraMap K K'') '' {f | ∃ R ∈ F₀.X, Dominates (comapBase (K := K) R₂) R ∧ f ∈ F₀.π R}) = ∅ := by
          ext y; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨f, ⟨R₄, hR₄, hd4, -⟩, -⟩; exact hc ⟨R₄, hR₄, hd4⟩
        unfold pullToExtension; rw [this]; exact TorusQuotientPullbackPrincipal.spanIn_empty R₂
      have hmem : algebraMap K K'' h₀ ∈ spanIn S (pullToExtension F₀.X F₀.π R₂) := by
        rw [← X''.piEq R₂ hR₂, ← hI.pull_at X''.F.var hR₂ hS hd₂, hpi]; exact Submodule.subset_span rfl
      rw [hempty, RatioLevelIdeal.spanIn_spanIn_of_le hd₂.1, WeightIdealPullback.mem_spanIn_singleton_iff] at hmem
      obtain ⟨c, -, hc0⟩ := hmem
      rw [mul_zero] at hc0
      exact (map_ne_zero _).mpr hh₀ hc0
  have hgeq : spanIn S {algebraMap K K'' h₀} = spanIn S {algebraMap K K'' g} := hpi.symm.trans hup
  have hh0' : algebraMap K K'' h₀ ≠ 0 := (map_ne_zero _).mpr hh₀
  have hunit := WeightIdealNorm.isUnitIn_div_of_spanIn_eq hh0' hgeq
  have hg0 : g ≠ 0 := by rintro rfl; apply hunit.2.1; rw [map_zero, div_zero]
  have hx1 : algebraMap K K' (h₀ / g) ∈ comapBase (K := K') S := by
    change algebraMap K' K'' (algebraMap K K' (h₀ / g)) ∈ S
    rw [← IsScalarTower.algebraMap_apply, map_div₀]; exact hunit.1
  have hx2 : algebraMap K K' (g / h₀) ∈ comapBase (K := K') S := by
    change algebraMap K' K'' (algebraMap K K' (g / h₀)) ∈ S
    rw [← IsScalarTower.algebraMap_apply, map_div₀, ← inv_div]; exact hunit.2.2
  rw [hdown]
  apply spanIn_singleton_eq
  · rw [WeightIdealPullback.mem_spanIn_singleton_iff]; refine ⟨algebraMap K K' (g / h₀), hx2, ?_⟩; rw [← map_mul, div_mul_cancel₀ g hh₀]
  · rw [WeightIdealPullback.mem_spanIn_singleton_iff]; refine ⟨algebraMap K K' (h₀ / g), hx1, ?_⟩; rw [← map_mul, div_mul_cancel₀ h₀ hg0]

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.HomogeneousNormalChart

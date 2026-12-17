import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.NatCastNonUnit
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightIdealProductRange
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartExistence
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.HomogeneousNormalChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.TranscendentalLastCoordinate
universe u

section
variable {k K K' K'' : Type u} [CommRing k] [IsLocalRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K''] [FaithfulSMul k K'']
  [Algebra K K''] [Algebra K' K''] [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem exists_pow_mem_spanIn_of_mem_pullback (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {e mt : ℕ} {s : Fin e → k}
    {t : Fin mt → k} {φ : k →+* k} {V : PerfectCompleteValuation p O}
    {F₀ : EquivariantBoundaryVariety k K 0} {N l : ℕ} {X' : FrameOverBase F₀ l K'} {X'' : FrameOverBase F₀ (l + 1) K''} {Nn Dd : IdealSheaf k K'} {r : ℕ}
    {T : K''} {Wp Vp : PointSpace k K''} (H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorusDescentHypotheses red s t φ V F₀ N l X' X'' Nn Dd r T Wp Vp) :
    ∀ R ∈ Vp, ∀ f ∈ pullback X''.F.X X''.F.π R, ∃ n : ℕ, f ^ n ∈ spanIn R {T} := by
  obtain ⟨-, -, -, -, -, -, -, hr, hv, ⟨-, -, hNc⟩, ⟨hDi, -, -⟩, hWp, hVp, -, -, hu, -, -⟩ := H
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hTl : X''.v (Fin.last l) = T := by rw [hv]; exact Fin.snoc_last _ _
  intro R hR
  have hTR : T ∈ R := WeightIdealPullback.var_last_mem_of_isOpenSubspace X'' hTl hWp hVp hR
  have hloc : IsLocalSubalgebra R := by
    obtain ⟨A, -, hRA, -⟩ := hVp.2 R hR; exact (hB.spec_iff.mp hRA).1
  obtain ⟨m₁, m₂, h1, h2, hU⟩ := hu R hR
  set u := algebraMap K' K'' (m₂ / m₁) * T ^ (r + 1) with hu_def
  have hm₁ : algebraMap K' K'' m₁ ≠ 0 := by
    intro h0; apply hU.2.1; rw [hu_def, map_div₀, h0, div_zero, zero_mul]
  have hm1eq : algebraMap K' K'' m₁ = u⁻¹ * (algebraMap K' K'' m₂ * T ^ (r + 1)) := by
    have hm₂ : algebraMap K' K'' m₂ ≠ 0 := by
      intro h0; apply hU.2.1; rw [hu_def, map_div₀, h0, zero_div, zero_mul]
    have hT0 : T ≠ 0 := by
      intro h0; apply hU.2.1; rw [hu_def, h0, zero_pow (Nat.succ_ne_zero _), mul_zero]
    rw [hu_def, map_div₀]; field_simp
  obtain ⟨R', hR', hdR'⟩ := WeightIdealPullback.exists_dominates_of_mem_pullToExtension (X := X'.F.X) (J := Nn)
    (by rw [h1]; exact Submodule.subset_span rfl) hm₁
  have hm₂R : algebraMap K' K'' m₂ ∈ R :=
    WeightIdealPullback.pullToExtension_subset (fun R₁ hR₁ => ToricResolution.SimplicialReduction.isCoherentIdeal_apply_subset X'.F.var hDi hR₁) (by rw [h2]; exact Submodule.subset_span rfl)
  obtain ⟨R₃, hR₃, hd₃⟩ : ∃ R₃ ∈ F₀.X, Dominates (comapBase (K := K) R') R₃ := by
    obtain ⟨A, hA, hRA, hAX⟩ := ToricResolution.SimplicialReduction.exists_isNormalAffineChart_mem_spec_subset X'.F.var hR'
    obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hS⟩ := X'.F.idl A hA hAX
    have : f ∈ X'.F.π R' := by rw [hS R' hRA]; exact Submodule.subset_span hfS
    rw [X'.piEq R' hR'] at this
    exact WeightIdealPullback.exists_dominates_of_mem_pullToExtension this hf0
  have key : ∀ g : K, (∃ R₀ ∈ X''.F.X, Dominates R R₀ ∧ ∃ R₂ ∈ F₀.X, Dominates (comapBase (K := K) R₀) R₂ ∧
      g ∈ F₀.π R₂) → algebraMap K K'' g ∈ R ∧
      ∃ e : ℕ, (algebraMap K K'' g) ^ e ∈ Submodule.span R ({T} : Set K'') := by
    rintro g ⟨R₀, -, hd₀, R₂, hR₂, hd₂, hg⟩
    have hgR₂ : g ∈ R₂ := ToricResolution.SimplicialReduction.isCoherentIdeal_apply_subset F₀.var F₀.idl hR₂ hg
    refine ⟨hd₀.1 (hd₂.1 hgR₂), ?_⟩
    have hS2 : Dominates (comapBase (K := K) R) R₂ := ToricExtensionRegularity.dominates_trans (ToricExtensionRegularity.dominates_comapBase hd₀) hd₂
    have hS3 : Dominates (comapBase (K := K) R) R₃ := by
      rw [← WeightIdealPullback.comapBase_comapBase (K' := K')]; exact ToricExtensionRegularity.dominates_trans (ToricExtensionRegularity.dominates_comapBase hdR') hd₃
    have he : R₂ = R₃ := hV.dom_eq F₀.var hR₂ hR₃ (CubeExtension.isLocalSubalgebra_comapBase hloc) hS2 hS3
    subst he
    have h1' : algebraMap K K' g ∈ pullback X'.F.X X'.F.π R' := by
      apply Submodule.subset_span
      refine ⟨R', hR', ⟨le_rfl, subset_rfl⟩, ?_⟩
      rw [X'.piEq R' hR']; exact WeightIdealPullback.algebraMap_mem_pullToExtension hR₂ hd₃ hg
    obtain ⟨-, e, he⟩ := hNc R' hR' h1'
    have h3 := WeightIdealPullback.algebraMap_mem_pullToExtension_of_mem_spanIn (K := K') (K' := K'') hR' hdR' he
    rw [h1, WeightIdealPullback.mem_spanIn_singleton_iff] at h3
    obtain ⟨c, hc, hce⟩ := h3
    rw [map_pow, ← IsScalarTower.algebraMap_apply, hm1eq] at hce
    have hcoef : c * u⁻¹ * algebraMap K' K'' m₂ * T ^ r ∈ R :=
      mul_mem (mul_mem (mul_mem hc hU.2.2) hm₂R) (pow_mem hTR _)
    refine ⟨e, ?_⟩
    have : (algebraMap K K'' g) ^ e = (c * u⁻¹ * algebraMap K' K'' m₂ * T ^ r) * T := by
      rw [hce, pow_succ]; ring
    rw [this]
    exact Submodule.smul_mem _ (⟨_, hcoef⟩ : R) (Submodule.subset_span rfl)
  intro f hf
  have hgen : {x | ∃ R₀ ∈ X''.F.X, Dominates R R₀ ∧ x ∈ X''.F.π R₀} ⊆
      (Submodule.span R ((algebraMap K K'') '' {g | ∃ R₀ ∈ X''.F.X, Dominates R R₀ ∧ ∃ R₂ ∈ F₀.X,
        Dominates (comapBase (K := K) R₀) R₂ ∧ g ∈ F₀.π R₂}) : Set K'') := by
    rintro x ⟨R₀, hR₀, hd₀, hx⟩
    rw [X''.piEq R₀ hR₀] at hx
    apply WeightIdealPullback.mem_spanIn_of_le hd₀.1
    change x ∈ Submodule.span R₀ _ at hx
    refine Submodule.span_mono (Set.image_mono ?_) hx
    rintro g ⟨R₂, hR₂, hd₂, hg⟩; exact ⟨R₀, hR₀, hd₀, R₂, hR₂, hd₂, hg⟩
  have hf' := (Submodule.span_le.mpr hgen) hf
  obtain ⟨-, n, hn⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.mem_and_exists_pow_mem_of_mem_span R (Submodule.span R ({T} : Set K''))
    (by rintro x ⟨g, hg, rfl⟩; exact key g hg) f hf'
  exact ⟨n, hn⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.HomogeneousNormalChart

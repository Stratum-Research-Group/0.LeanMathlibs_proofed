import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.SimplicialDominates
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.ToricPrincipalization

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.StarShape Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.ToricPrincipalization.SimplicialStrata
open Desingularization.CommutativeAlgebraAndCones.RationalCones (StarSubdivisionFiniteIndexIff)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts (LocalToricStructure)

universe u

theorem existsBlowupShrinkingNonSimplicialStrata_of_starSubdivision (k : Type u) [CommRing k] {mt : ℕ} (τ : Fin mt → k) (hB : ChartAxioms k) (hVr : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k)
    (hL : LocalToricStructure k τ) (hD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.StarSubdivision.StarSubdivisionDescription k τ) (hR : Desingularization.CommutativeAlgebraAndCones.RationalCones.StarSubdivisionFiniteIndexIff) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.ExistsBlowupShrinkingNonSimplicialStrata k τ := by
  intro K _ _ _ X π₀ V hG hτ ⟨η, hη⟩
  classical
  have hηmem := hη
  obtain ⟨⟨hηV, hηst⟩, hηns, hηmin⟩ := hη
  have hX : IsNormalVariety X := hG.1
  have hπ₀ : IsCoherentIdeal X π₀ := hG.2.1
  have hV : IsNormalVariety V := hG.2.2.1
  have hVX : LiesOver V X := hG.2.2.2.1
  have hπV : IsCoherentIdeal V (pullback X π₀) := isCoherentIdeal_pullback hI hX hV hVX hπ₀
  obtain ⟨N₀, hN₀, hDN⟩ := hD K X π₀ V ⟨hG, hτ⟩ η hηV hηst (fun _ => 1) (fun _ => zero_lt_one)
    (fun m _ => exists_int_eq_weightedOrderSum hL hG hτ hηV m) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.ToricPrincipalization.SimplicialStrata.two_le_ncard_components_of_not_isSimplicial hL hG hτ hηV hηns)
  obtain ⟨hJ, hJm, hDt⟩ := hDN N₀ hN₀ (dvd_refl _)
  have hsncJ : ∀ R ∈ V, IsSncAt (pullback X π₀) R → (1 : K) ∈ starIdeal V (pullback X π₀) η (fun _ => 1) N₀ R := by
    intro R hRV hsnc
    by_cases hRη : R ≤ η
    · exfalso
      have htop := (hL.snc K X π₀ V hG hτ R hRV).1 hsnc
      exact hηns (isSimplicial_of_monomialLattice_eq_top hI hV hπV hRV hηV hRη htop)
    · exact one_mem_starIdeal_of_not_le hRη (apply_subset_of_isCoherentIdeal hI hV hπV hRV)
  have hGW : IsGoodLogSetting X π₀ (normalizedBlowup V (starIdeal V (pullback X π₀) η (fun _ => 1) N₀)) := hL.isGoodLogSetting_normalizedBlowup K X π₀ V _ hG hτ hJ hJm
    (fun R hR => (em (IsSncAt (pullback X π₀) R)).elim (fun hs => Or.inl (hsncJ R hR hs))
      (fun hs => Or.inr ((hG.2.2.2.2.2.2 R hR).resolve_right hs)))
  have hW : IsNormalVariety (normalizedBlowup V (starIdeal V (pullback X π₀) η (fun _ => 1) N₀)) := hGW.2.2.1
  have hoff : ∀ R ∈ V, ¬ R ≤ η → R ∈ normalizedBlowup V (starIdeal V (pullback X π₀) η (fun _ => 1) N₀) := fun R hR hRη =>
    (hN.of_princ hV hJ hR).2 ⟨1, starIdeal_eq_spanIn_one_of_not_le hRη (apply_subset_of_isCoherentIdeal hI hV hπV hR)⟩
  have hnoold : ∀ R ∈ V, R ∈ normalizedBlowup V (starIdeal V (pullback X π₀) η (fun _ => 1) N₀) → ¬ R ≤ η := by
    intro R hRV hRW hle
    obtain ⟨-, -, ρ, -, -, -, -, -, -, ζ, c, -, hζ, hcomps, -⟩ := hDt R hRV hle R hRW (VarietyProperties.dominates_refl R)
    have hm : ζ ∈ components (normalizedBlowup V (starIdeal V (pullback X π₀) η (fun _ => 1) N₀)) (pullback X π₀) R := by
      rw [hcomps]; exact Set.mem_insert _ _
    exact hζ (mem_of_le_of_mem_inter hVr hV hW hRV hRW hm.1 hm.2.1)
  have hover : LiesOver (normalizedBlowup V (starIdeal V (pullback X π₀) η (fun _ => 1) N₀)) V := (hN.var hV hJ).2.1.1
  have hsub : minNonSimplicialStrata (normalizedBlowup V (starIdeal V (pullback X π₀) η (fun _ => 1) N₀)) (pullback X π₀) ⊆ minNonSimplicialStrata V (pullback X π₀) := by
    rintro R' ⟨⟨hR'W, hR'st⟩, hR'ns, hR'min⟩
    by_cases hR'V : R' ∈ V
    · have hR'η := hnoold R' hR'V hR'W
      have heq := components_eq_of_not_le (π := pullback X π₀) hVr hV hW hoff hR'V hR'W hR'η
      refine ⟨⟨hR'V, hR'st⟩, fun h => hR'ns ((isSimplicial_congr heq).2 h), fun ρ hρ hle hne => ?_⟩
      obtain ⟨hρV, hρst⟩ := hρ
      have hρη : ¬ ρ ≤ η := fun h => hR'η (hle.trans h)
      have hρW := hoff ρ hρV hρη
      exact (isSimplicial_congr (components_eq_of_not_le hVr hV hW hoff hρV hρW hρη)).1 (hR'min ρ ⟨hρW, hρst⟩ hle hne)
    · exfalso
      obtain ⟨R, hRV, hd⟩ := hover R' hR'W
      have hRη : R ≤ η := by
        by_contra hRη
        have hRW := hoff R hRV hRη
        have := hVr.dom_eq hW hRW hR'W (VarietyProperties.isLocalSubalgebra_of_mem hB hW hR'W) hd (VarietyProperties.dominates_refl R')
        exact hR'V (this ▸ hRV)
      obtain ⟨-, hmono, ρ, hρV, hRρ, hR'ρ, hρη, hρst, hηρ, ζ, c, hc, hζ, hcomps, hord⟩ :=
        hDt R hRV hRη R' hR'W hd
      have hρW := hoff ρ hρV hρη
      have hne : ρ ≠ R' := fun h => hR'V (h ▸ hρV)
      have hsimp := hR'min ρ ⟨hρW, hρst⟩ hR'ρ hne
      exact hR'ns (isSimplicial_of_dominates_of_isSimplicial hB hVr hI hL hR hG hGW hτ hoff hRV hR'W hd hρV hRρ hρη hηρ hRη hc hζ hcomps hord
        hmono hsimp)
  refine ⟨_, hJ, hJm, hGW, Set.ssubset_iff_subset_ne.2 ⟨hsub, fun h => ?_⟩, ?_⟩
  · have : η ∈ minNonSimplicialStrata (normalizedBlowup V (starIdeal V (pullback X π₀) η (fun _ => 1) N₀)) (pullback X π₀) := h ▸ hηmem
    exact hnoold η hηV this.1.1 le_rfl
  · exact hsncJ

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.ToricPrincipalization

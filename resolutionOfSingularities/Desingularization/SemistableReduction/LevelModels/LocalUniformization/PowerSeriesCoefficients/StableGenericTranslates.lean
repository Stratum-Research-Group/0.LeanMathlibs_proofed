import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussPointChains
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.StableHull
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isPoint_of_mem (hV : VarietyProperties vk) {V : ModelSpace vk K} {R : Subalgebra vk.integer K} (hv : IsSeparatedVariety V) (hR : R ∈ V) :
    IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := hV.pt hv hR
  exact ⟨A, hA, hRA⟩

theorem isLocalSubalgebra_of_mem (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) {V : ModelSpace vk K} {R : Subalgebra vk.integer K} (hv : IsSeparatedVariety V)
    (hR : R ∈ V) : IsLocalSubalgebra R :=
  (hB.pt (isPoint_of_mem hV hv hR)).1

theorem isOpenSubspace_self (hV : VarietyProperties vk) {V : ModelSpace vk K} (hv : IsSeparatedVariety V) : IsOpenSubspace V V :=
  ⟨subset_rfl, fun _ hR => hV.pt hv hR⟩

theorem le_of_mem_spec (hB : SpecLocalizationProperties vk) {A R : Subalgebra vk.integer K} (h : R ∈ spec A) : A ≤ R :=
  ((hB.spec_iff).1 h).2.1

theorem span_mono {R : Subalgebra vk.integer K} {S T : Set K} (h : S ⊆ T) : span R S ⊆ span R T :=
  fun _ hx => Submodule.span_mono h hx

theorem subset_span {R : Subalgebra vk.integer K} {S : Set K} : S ⊆ span R S :=
  fun _ hx => Submodule.subset_span hx

theorem mul_mem_span {R : Subalgebra vk.integer K} {S : Set K} {a x : K} (ha : a ∈ R) (hx : x ∈ span R S) :
    a * x ∈ span R S := by
  have e : a * x = (⟨a, ha⟩ : R) • x := rfl
  rw [e]
  exact Submodule.smul_mem _ _ hx

theorem isMember_of_le (hB : SpecLocalizationProperties vk) {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) {R R' : Subalgebra vk.integer K}
    {p : LocalPresentation vk K} (hR' : IsLocalSubalgebra R') (hle : R ≤ R') (hp : IsMember c R p) : IsMember c R' p := by
  rcases hp with h | ⟨m, hm, i, rfl, R₀, hR₀, hdom⟩
  · exact Or.inl h
  · refine Or.inr ⟨m, hm, i, rfl, ?_⟩
    obtain ⟨R₁, ⟨h1, h2⟩, -⟩ := hB.centre hR' ((le_of_mem_spec hB hR₀).trans (hdom.1.trans hle))
    exact ⟨R₁, h1, h2⟩

theorem hasCoeffsIn_integralClosureIdeal_of_isStable (hIc : IntegralClosureOfIdealProperties vk) (hT : TorusPresentationProperties vk) {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V)
    {J : IdealSheaf vk K} (hinv : F.G.IsCoveredByHomogeneousCharts V) (hJ : IsStable c V J) {R : Subalgebra vk.integer K} (hR : R ∈ V) {p : LocalPresentation vk K}
    (hp : IsMember c R p) : ∀ f ∈ J R, HasCoeffsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (J R)) (p.τ f) := by
  intro f hf
  rcases hp with rfl | ⟨m, hm, hpm⟩
  · have hk : MapsCoeffsInto c.tor.τ (J R) := (hT.invIdl_iff c.isTor hinv hJ.1).1 hJ.2.1 R hR
    intro d
    exact hIc.span.2.2.1 (subset_span (hk f hf d))
  · exact hJ.2.2 m hm R hR p hpm f hf
end

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem isInvariantPoint_of_radical_eq_nonunitsIn (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hIc : IntegralClosureOfIdealProperties vk) (hT : TorusPresentationProperties vk) (hK : CoeffPreservationProperties vk) (hC : ChainProperties vk) :
    ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) {J ξ}, IsSeparatedVariety V → F.G.IsCoveredByHomogeneousCharts V → IsStable c V J → ξ ∈ V → radical ξ (J ξ) = nonunitsIn ξ →
    IsInvariantPoint c ξ := by
  intro K _ _ j F V c J ξ hv hinv hJ hξ hrad p hp
  have hk := (hC.mapsCoeffsInto_of_isMember c hv hinv hξ hp).1
  have hsub : J ξ ⊆ ξ := (hI.at_pt (isOpenSubspace_self hV hv) hJ.1 hξ).1
  have hN : IsNormal ξ := (hB.pt (isPoint_of_mem hV hv hξ)).2.1
  have := hK.krad p.τ hk hsub (fun f hf d => hIc.sub hN hsub (hasCoeffsIn_integralClosureIdeal_of_isStable hIc hT c hinv hJ hξ hp f hf d))
  rwa [hrad] at this

theorem one_mem_of_isGenericTranslate (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hIc : IntegralClosureOfIdealProperties vk) (hT : TorusPresentationProperties vk) :
    ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) {J}, IsSeparatedVariety V → F.G.IsCoveredByHomogeneousCharts V → IsStable c V J →
    ∀ z ∈ V, ∀ p, IsMember c z p → ∀ ξ, IsGenericTranslate p.τ z ξ → (1 : K) ∈ J ξ → (1 : K) ∈ J z := by
  intro K _ _ j F V c J hv hinv hJ z hz p hp ξ hgen h1
  have hξ := (hV.gen hv hz).1 hgen.1
  have hat := hI.at_pt (isOpenSubspace_self hV hv) hJ.1 hz
  have hJξ : J ξ = span ξ (J z) := hI.gen hv hJ.1 hz hξ.1 hξ.2
  obtain ⟨f, hfJ, hfu⟩ : ∃ f ∈ J z, IsUnitIn ξ f := by
    by_contra hcon
    push Not at hcon
    have hsub : J z ⊆ nonunitsIn ξ := fun f hf => ⟨hξ.2 (hat.1 hf), hcon f hf⟩
    have hlocξ : IsLocalSubalgebra ξ := isLocalSubalgebra_of_mem hB hV hv hξ.1
    have h1' : (1 : K) ∈ nonunitsIn ξ := by
      rw [← hB.nonU_add hlocξ]
      rw [hJξ] at h1
      exact span_mono hsub h1
    exact h1'.2 ⟨ξ.one_mem, one_ne_zero, by rw [inv_one]; exact ξ.one_mem⟩
  obtain ⟨d, hd⟩ := (hgen.2 f (hat.1 hfJ)).1 hfu
  have hcoef := hasCoeffsIn_integralClosureIdeal_of_isStable hIc hT c hinv hJ hz hp f hfJ d
  have hN : IsNormal z := (hB.pt (isPoint_of_mem hV hv hz)).2.1
  obtain ⟨-, n, hn⟩ := hIc.sub hN hat.1 hcoef
  have hginv : ((coeff d (p.τ f))⁻¹) ^ n ∈ z := pow_mem hd.2.2 n
  have hm := mul_mem_span hginv hn
  rw [← mul_pow, inv_mul_cancel₀ hd.2.1, one_pow, hat.2.1] at hm
  exact hm

theorem isPrincipalAt_of_isGenericTranslate (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hK : CoeffPreservationProperties vk) (hC : ChainProperties vk) :
    ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) {J}, IsSeparatedVariety V → F.G.IsCoveredByHomogeneousCharts V → IsStrictlyStable c V J →
    ∀ z ∈ V, ∀ p, IsMember c z p → ∀ ξ, IsGenericTranslate p.τ z ξ → IsPrincipalAt J ξ → IsPrincipalAt J z := by
  intro K _ _ j F V c J hv hinv hJ z hz p hp ξ hgen hpr
  obtain ⟨g, hg⟩ := hpr
  have hξ := (hV.gen hv hz).1 hgen.1
  have hat := hI.at_pt (isOpenSubspace_self hV hv) hJ.1 hz
  have hJξ : J ξ = span ξ (J z) := hI.gen hv hJ.1 hz hξ.1 hξ.2
  have hg' : span ξ (J z) = span ξ {g} := by rw [← hJξ]; exact hg
  obtain ⟨T, hTf, -, hT⟩ := hat.2.2
  obtain ⟨g', -, hg''⟩ := hK.exists_eq_span_singleton_of_isGenericTranslate p.τ p.id0 (isPoint_of_mem hV hv hz) (hC.mapsCoeffsInto_of_isMember c hv hinv hz hp).1 hgen p.lev ⟨T, hTf, hT⟩ hat.1
    hat.2.1 (hJ.2 z hz p hp) hg'
  exact ⟨g', hg''⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.StableHull

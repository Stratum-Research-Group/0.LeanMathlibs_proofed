import Desingularization.SemistableReduction.SeriesFamilies.InvariantPoint
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.PresentationChains
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.StableChains
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChartFamily
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChainLifting
import Desingularization.SemistableReduction.Patching.SncChartsAndGluing
import Desingularization.SemistableReduction.GlobalPresentations.LogBlowupsAndTaylorIdeals
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.CentersOnNormalizedBlowups.SemistableReductionHypotheses
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.InvariantPoint
open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallFamilies.StableHull
open Desingularization.SemistableReduction.BallPresentations hiding PresentationChain PresentationChain.CodimLE PresentationChain.IsGaussPoint PresentationChain.IsStable PresentationChain.IsPresentationWordAt ChainLiftsToBlowup CodimLEBlowupAndUnitIdeal PresentationFamily PresentationFamily.presentationsAt
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction.BirationalAlgebra
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isPoint_of_mem (hV : NormalVarietyProperties k) {V : Desingularization.LogRegularModels.Model k K} {R : Subalgebra k K} (hv : Desingularization.LogRegularModels.IsNormalVariety V) (hR : R ∈ V) :
    IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := hV.pt hv hR
  exact ⟨A, hA, hRA⟩

theorem isLocalSubalgebra_of_mem (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) {V : Desingularization.LogRegularModels.Model k K} {R : Subalgebra k K} (hv : Desingularization.LogRegularModels.IsNormalVariety V)
    (hR : R ∈ V) : IsLocalSubalgebra R :=
  (hB.pt (isPoint_of_mem hV hv hR)).1

theorem isOpenSubspace_self (hV : NormalVarietyProperties k) {V : Desingularization.LogRegularModels.Model k K} (hv : Desingularization.LogRegularModels.IsNormalVariety V) : Desingularization.LogRegularModels.IsOpenSubspace V V :=
  ⟨subset_rfl, fun _ hR => hV.pt hv hR⟩

theorem le_of_mem_spec (hB : SubalgebraSpectrumProperties k) {A R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec A) : A ≤ R :=
  ((hB.spec_iff).1 h).2.1

theorem spanIn_mono {R : Subalgebra k K} {S T : Set K} (h : S ⊆ T) : Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.spanIn R T :=
  fun _ hx => Submodule.span_mono h hx

theorem subset_spanIn {R : Subalgebra k K} {S : Set K} : S ⊆ Desingularization.LogRegularModels.spanIn R S :=
  fun _ hx => Submodule.subset_span hx

theorem mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {a x : K} (ha : a ∈ R) (hx : x ∈ Desingularization.LogRegularModels.spanIn R S) :
    a * x ∈ Desingularization.LogRegularModels.spanIn R S := by
  have e : a * x = (⟨a, ha⟩ : R) • x := rfl
  rw [e]
  exact Submodule.smul_mem _ _ hx

theorem isChainPresentation_of_le (hB : SubalgebraSpectrumProperties k) {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F V) {R R' : Subalgebra k K}
    {p : LocalPresentation k K} (hR' : IsLocalSubalgebra R') (hle : R ≤ R') (hp : IsChainPresentation c R p) : IsChainPresentation c R' p := by
  rcases hp with h | ⟨m, hm, i, rfl, R₀, hR₀, hdom⟩
  · exact Or.inl h
  · refine Or.inr ⟨m, hm, i, rfl, ?_⟩
    obtain ⟨R₁, ⟨h1, h2⟩, -⟩ := hB.centre hR' ((le_of_mem_spec hB hR₀).trans (hdom.1.trans hle))
    exact ⟨R₁, h1, h2⟩

theorem hasCoeffsIn_integralClosureIdeal_expand_of_isStable (hIc : IntegralClosureProperties k) (hT : HasTorusPresentations k) {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F V)
    {J : Desingularization.LogRegularModels.IdealSheaf k K} (hinv : F.G.IsCoveredByInvariantCharts V) (hJ : IsStable c V J) {R : Subalgebra k K} (hR : R ∈ V) {p : LocalPresentation k K}
    (hp : IsChainPresentation c R p) : ∀ f ∈ J R, HasCoeffsIn (Desingularization.LogRegularModels.integralClosureIdeal R (J R)) (p.τ f) := by
  intro f hf
  rcases hp with rfl | ⟨m, hm, hpm⟩
  · have hk : PreservesCoeffs c.tor.τ (J R) := (hT.invIdl_iff c.isTor hinv hJ.1).1 hJ.2.1 R hR
    intro d
    exact hIc.span.2.2.1 (subset_spanIn (hk f hf d))
  · exact hJ.2.2 m hm R hR p hpm f hf
end

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem isInvariantPoint_of_radical_eq_nonUnits (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hIc : IntegralClosureProperties k) (hT : HasTorusPresentations k) (hK : CoeffPreservationProperties k) (hC : ChainFamilyProperties k) :
    ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F V) {J ξ}, Desingularization.LogRegularModels.IsNormalVariety V → F.G.IsCoveredByInvariantCharts V → IsStable c V J → ξ ∈ V → Desingularization.LogRegularModels.radical ξ (J ξ) = Desingularization.LogRegularModels.nonUnits ξ →
    IsInvariantPoint c ξ := by
  intro K _ _ j F V c J ξ hv hinv hJ hξ hrad p hp
  have hk := (hC.mapsCoeffsInto_of_isMember c hv hinv hξ hp).1
  have hsub : J ξ ⊆ ξ := (hI.at_pt (isOpenSubspace_self hV hv) hJ.1 hξ).1
  have hN : IsNormal ξ := (hB.pt (isPoint_of_mem hV hv hξ)).2.1
  have := hK.krad p.τ hk hsub (fun f hf d => hIc.sub hN hsub (hasCoeffsIn_integralClosureIdeal_expand_of_isStable hIc hT c hinv hJ hξ hp f hf d))
  rwa [hrad] at this

theorem one_mem_of_isGenericTranslate (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hIc : IntegralClosureProperties k) (hT : HasTorusPresentations k) :
    ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F V) {J}, Desingularization.LogRegularModels.IsNormalVariety V → F.G.IsCoveredByInvariantCharts V → IsStable c V J →
    ∀ z ∈ V, ∀ p, IsChainPresentation c z p → ∀ ξ, IsGenericTranslate p.τ z ξ → (1 : K) ∈ J ξ → (1 : K) ∈ J z := by
  intro K _ _ j F V c J hv hinv hJ z hz p hp ξ hgen h1
  have hξ := (hV.gen hv hz).1 hgen.1
  have hat := hI.at_pt (isOpenSubspace_self hV hv) hJ.1 hz
  have hJξ : J ξ = Desingularization.LogRegularModels.spanIn ξ (J z) := hI.gen hv hJ.1 hz hξ.1 hξ.2
  obtain ⟨f, hfJ, hfu⟩ : ∃ f ∈ J z, Desingularization.LogRegularModels.IsUnitIn ξ f := by
    by_contra hcon
    push Not at hcon
    have hsub : J z ⊆ Desingularization.LogRegularModels.nonUnits ξ := fun f hf => ⟨hξ.2 (hat.1 hf), hcon f hf⟩
    have hlocξ : IsLocalSubalgebra ξ := isLocalSubalgebra_of_mem hB hV hv hξ.1
    have h1' : (1 : K) ∈ Desingularization.LogRegularModels.nonUnits ξ := by
      rw [← hB.nonU_add hlocξ]
      rw [hJξ] at h1
      exact spanIn_mono hsub h1
    exact h1'.2 ⟨ξ.one_mem, one_ne_zero, by rw [inv_one]; exact ξ.one_mem⟩
  obtain ⟨d, hd⟩ := (hgen.2 f (hat.1 hfJ)).1 hfu
  have hcoef := hasCoeffsIn_integralClosureIdeal_expand_of_isStable hIc hT c hinv hJ hz hp f hfJ d
  have hN : IsNormal z := (hB.pt (isPoint_of_mem hV hv hz)).2.1
  obtain ⟨-, n, hn⟩ := hIc.sub hN hat.1 hcoef
  have hginv : ((coeff d (p.τ f))⁻¹) ^ n ∈ z := pow_mem hd.2.2 n
  have hm := mul_mem_spanIn hginv hn
  rw [← mul_pow, inv_mul_cancel₀ hd.2.1, one_pow, hat.2.1] at hm
  exact hm

theorem isPrincipalAt_of_isGenericTranslate (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hK : CoeffPreservationProperties k) (hC : ChainFamilyProperties k) :
    ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F V) {J}, Desingularization.LogRegularModels.IsNormalVariety V → F.G.IsCoveredByInvariantCharts V → IsStrictlyStable c V J →
    ∀ z ∈ V, ∀ p, IsChainPresentation c z p → ∀ ξ, IsGenericTranslate p.τ z ξ → IsPrincipalAt J ξ → IsPrincipalAt J z := by
  intro K _ _ j F V c J hv hinv hJ z hz p hp ξ hgen hpr
  obtain ⟨g, hg⟩ := hpr
  have hξ := (hV.gen hv hz).1 hgen.1
  have hat := hI.at_pt (isOpenSubspace_self hV hv) hJ.1 hz
  have hJξ : J ξ = Desingularization.LogRegularModels.spanIn ξ (J z) := hI.gen hv hJ.1 hz hξ.1 hξ.2
  have hg' : Desingularization.LogRegularModels.spanIn ξ (J z) = Desingularization.LogRegularModels.spanIn ξ {g} := by rw [← hJξ]; exact hg
  obtain ⟨g', -, hg''⟩ := hK.exists_eq_span_singleton_of_isGenericTranslate p.τ p.id0 (isPoint_of_mem hV hv hz) (hC.mapsCoeffsInto_of_isMember c hv hinv hz hp).1 hgen hat.1
    hat.2.1 (hJ.2 z hz p hp) hg'
  exact ⟨g', hg''⟩

theorem isInvariantPoint_iff_isStrictlyStable_closureIdeal (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hC : ChainFamilyProperties k) :
    ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F V) {ξ}, Desingularization.LogRegularModels.IsNormalVariety V → F.G.IsCoveredByInvariantCharts V → ξ ∈ V → ξ ≠ ⊤ → (IsInvariantPoint c ξ ↔ IsStrictlyStable c V (SingularLocusIdeals.closureIdeal ξ)) := by
  intro K _ _ j F V c ξ hv hinv hξ htop
  constructor
  · intro h
    refine ⟨(hI.closure hv hξ htop).1, fun R hR p hp f hf d => ?_⟩
    simp only [SingularLocusIdeals.closureIdeal, Set.mem_setOf_eq] at hf ⊢
    have hk := (hC.mapsCoeffsInto_of_isMember c hv hinv hR hp).1
    exact ⟨hk f hf.1 d, fun hle => h p (isChainPresentation_of_le hB c (isLocalSubalgebra_of_mem hB hV hv hξ) hle hp) f (hf.2 hle) d⟩
  · rintro ⟨-, h⟩ p hp f hf d
    have hf' : f ∈ SingularLocusIdeals.closureIdeal ξ ξ := by
      simp only [SingularLocusIdeals.closureIdeal, Set.mem_setOf_eq]
      exact ⟨hf.1, fun _ => hf⟩
    have := h ξ hξ p hp f hf' d
    simp only [SingularLocusIdeals.closureIdeal, Set.mem_setOf_eq] at this
    exact this.2 le_rfl

theorem isStrictlyStable_complementIdeal_and_isCovered (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hT : HasTorusPresentations k) (hK : CoeffPreservationProperties k) (hC : ChainFamilyProperties k) :
    ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F V) {U}, Desingularization.LogRegularModels.IsNormalVariety V → F.G.IsCoveredByInvariantCharts V → Desingularization.LogRegularModels.IsOpenSubspace U V → U.Nonempty →
    (∀ z ∈ V, ∀ p, IsChainPresentation c z p → ∀ ξ, IsGenericTranslate p.τ z ξ → ξ ∈ U → z ∈ U) → IsStrictlyStable c V (complementIdeal V U) ∧ F.G.IsCoveredByInvariantCharts U := by
  intro K _ _ j F V c U hv hinv hU hne hgen
  have hc := hI.compl hv hU hne
  have hidl : Desingularization.LogRegularModels.IsCoherentIdeal V (complementIdeal V U) := hc.1
  have hone : ∀ R ∈ V, (1 : K) ∈ complementIdeal V U R ↔ R ∈ U := hc.2.1
  have hkeep : ∀ R ∈ V, ∀ p, IsChainPresentation c R p → PreservesCoeffs p.τ (complementIdeal V U R) := by
    intro R hR p hp f hf d
    simp only [complementIdeal, Set.mem_setOf_eq] at hf ⊢
    obtain ⟨hfR, hf'⟩ := hf
    have hk := (hC.mapsCoeffsInto_of_isMember c hv hinv hR hp).1
    refine ⟨hk f hfR d, fun R' hR' hle hnot => ?_⟩
    have hloc' := isLocalSubalgebra_of_mem hB hV hv hR'
    have hp' := isChainPresentation_of_le hB c hloc' hle hp
    have hk' := (hC.mapsCoeffsInto_of_isMember c hv hinv hR' hp').1
    obtain ⟨ξ, hξ⟩ := hK.exists_isGenericTranslate p.τ p.id0 (isPoint_of_mem hV hv hR') hk'
    have hξV := (hV.gen hv hR').1 hξ.1
    have hξU : ξ ∉ U := fun h => hnot (hgen R' hR' p hp' ξ hξ h)
    have hfξ := hf' ξ hξV.1 (hle.trans hξV.2) hξU
    exact ⟨hk' f (hle hfR) d, fun hu => hfξ.2 ((hξ.2 f (hle hfR)).2 ⟨d, hu⟩)⟩
  refine ⟨⟨hidl, hkeep⟩, ?_⟩
  have hinvI : F.G.IsInvariantIdeal V (complementIdeal V U) :=
    (hT.invIdl_iff c.isTor hinv hidl).2 (fun R hR => hkeep R hR c.tor (Or.inl rfl))
  have h3 : F.G.IsCoveredByInvariantCharts {R ∈ V | (1 : K) ∈ complementIdeal V U R} :=
    (hI.unit_open (isOpenSubspace_self hV hv) hidl).2.2 F.G hinv hinvI
  have heq : {R ∈ V | (1 : K) ∈ complementIdeal V U R} = U := by
    ext R
    constructor
    · rintro ⟨hR, h1⟩
      exact (hone R hR).1 h1
    · intro hR
      exact ⟨hU.1 hR, (hone R (hU.1 hR)).2 hR⟩
  rwa [heq] at h3

end Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.InvariantPoint

import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GenericTranslateSpan
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ModelProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TaylorExpansionStability
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.FiniteNormalization.TaylorExpansion.GenericTranslateSpan
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.SpanCoeffs
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra Desingularization.SemistableReduction.FiniteNormalization.TaylorExpansion
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem subset_of_span_subset_span_of_isGenericTranslate (hB : SpecLocalizationProperties vk) (hS : PowerSeriesExtensionProperties vk) : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : PowerSeriesHom vk K σ)
    {z ξ : Subalgebra vk.integer K} {I I' : Set K}, IsDeformationMap τ → IsPoint z →
    MapsCoeffsInto τ z → IsGenericTranslate τ z ξ → MapsFieldOfDefinitionToPowerSeries vk ⇑τ → (∃ S : Set K, S.Finite ∧ I' = span z S) → I ⊆ z → I' ⊆ z → span z I = I → span z I' = I' → MapsCoeffsInto τ I → MapsCoeffsInto τ I' →
    span ξ I' ⊆ span ξ I → I' ⊆ I := by
  intro K _ _ σ _ τ z ξ I I' hm hz _hzk hg _hml ⟨S, hSf, hSe⟩ _hIz hI'z hIs hI's hIk hI'k hsub
  have hzn : ∃ T' : Set K, T'.Finite ∧ span z T' = span z I' :=
    ⟨S, hSf, hSe.symm.trans hI's.symm⟩
  obtain ⟨b, hbz, hbU, hb⟩ := exists_isUnitIn_mul_mem_span_of_subset_span hB hg.1 hzn hI'z hI's (fun x hx => hsub (subset_span hx))
  obtain ⟨θ, hθC, hθ⟩ := exists_algEquiv_map_C_and_hasCoeffsIn_iff hS τ hm
  obtain ⟨d0, hd0⟩ := (hg.2 b hbz).mp hbU
  intro f hf
  have hH := hasCoeffsIn_symm_C_of_mem τ θ hθ hI's hI'k hf
  have h1 : HasCoeffsIn I (C b * θ.symm (C f)) := fun d => by
    rw [coeff_C_mul, ← hIs]
    exact hb _ (hH d)
  have h2 := (hθ I (exists_addSubgroup_coe_eq_of_span_eq hIs) hIk _).mpr h1
  rw [map_mul, hθC, θ.apply_symm_apply] at h2
  have h3 := h2 d0
  rw [coeff_mul_C] at h3
  obtain ⟨_, hu0, huinv⟩ := hd0
  have hfe : f = (coeff d0 (τ b))⁻¹ * (coeff d0 (τ b) * f) := by
    rw [← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
  rw [hfe, ← hIs]
  exact mul_mem_span huinv (by rw [hIs]; exact h3)

theorem exists_eq_span_singleton_of_subset_span_singleton (hB : SpecLocalizationProperties vk) (hS : PowerSeriesExtensionProperties vk) {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ]
    (τ : PowerSeriesHom vk K σ) {z ξ : Subalgebra vk.integer K} {I : Set K} {g : K} (hm : IsDeformationMap τ) (hz : IsPoint z) (hzk : MapsCoeffsInto τ z)
    (hg : IsGenericTranslate τ z ξ) (hfg : ∃ S : Set K, S.Finite ∧ I = span z S) (hIz : I ⊆ z) (hIs : span z I = I) (hIk : MapsCoeffsInto τ I) (hgI : g ∈ I) (hg0 : g ≠ 0)
    (hsub : I ⊆ span ξ {g}) : ∃ g' ∈ I, I = span z {g'} := by
  classical
  obtain ⟨hzl, -⟩ := hB.pt hz
  obtain ⟨S, hSf, hSe⟩ := hfg
  have hzn : ∃ T' : Set K, T'.Finite ∧ span z T' = span z I :=
    ⟨S, hSf, hSe.symm.trans hIs.symm⟩
  obtain ⟨T, hTsubI, hTf, hTs⟩ := hB.fin_span hzn hIz
  have hTf' : (hTf.toFinset : Set K) = T := hTf.coe_toFinset
  have hTfI : ∀ t ∈ hTf.toFinset, t ∈ I := fun t ht => hTsubI (hTf.mem_toFinset.mp ht)
  obtain ⟨b, hbz, hbU, hb⟩ := exists_isUnitIn_mul_mem_span_of_subset_span hB hg.1 hzn hIz hIs hsub
  obtain ⟨θ, hθC, hθ⟩ := exists_algEquiv_map_C_and_hasCoeffsIn_iff hS τ hm
  have hF : ∀ f ∈ I, ∃ F, HasCoeffsIn (z : Set K) F ∧ τ b * C f = τ g * F :=
    fun f hf => exists_hasCoeffsIn_mul_C_eq_mul τ θ hθC hθ hzk hIs hIk hb hf
  choose! F hFz hFe using hF
  obtain ⟨G, hGz, hG⟩ := exists_eq_sum_C_mul_of_hasCoeffsIn_span (R := z) hTf.toFinset (τ g)
    (by rw [hTf', hTs, hIs]; exact hIk g hgI)
  have hu := isUnit_apply_of_ne_zero τ hm hg0
  have key : τ b = ∑ t ∈ hTf.toFinset, F t * G t := by
    apply hu.mul_left_cancel
    calc τ g * τ b = τ b * ∑ t ∈ hTf.toFinset, C t * G t := by rw [mul_comm, ← hG]
      _ = ∑ t ∈ hTf.toFinset, (τ b * C t) * G t := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ => by ring
      _ = ∑ t ∈ hTf.toFinset, (τ g * F t) * G t :=
          Finset.sum_congr rfl fun t ht => by rw [hFe t (hTfI t ht)]
      _ = τ g * ∑ t ∈ hTf.toFinset, F t * G t := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ => by ring
  obtain ⟨d0, hd0⟩ := (hg.2 b hbz).mp hbU
  have hex : ∃ t ∈ hTf.toFinset, ∃ e, IsUnitIn z (coeff e (F t)) := by
    by_contra hcon
    push Not at hcon
    have hnon : HasCoeffsIn (span z (nonunitsIn z)) (∑ t ∈ hTf.toFinset, F t * G t) :=
      hasCoeffsIn_span_sum _ _ fun t ht =>
        hasCoeffsIn_span_mul (fun e => subset_span ⟨hFz t (hTfI t ht) e, hcon t ht e⟩) (hGz t)
    have h1 := hnon d0
    rw [← key, hB.nonU_add hzl] at h1
    simp only [nonunitsIn, Set.mem_ofPred_eq] at h1
    exact h1.2 hd0
  obtain ⟨t, ht, e, he⟩ := hex
  have htI := hTfI t ht
  refine ⟨t, htI, Set.Subset.antisymm ?_ ?_⟩
  · intro f hf
    have hcross : F f * C t = F t * C f := by
      apply hu.mul_left_cancel
      calc τ g * (F f * C t) = (τ b * C f) * C t := by rw [hFe f hf]; ring
        _ = (τ b * C t) * C f := by ring
        _ = τ g * (F t * C f) := by rw [hFe t htI]; ring
    have hc := congrArg (coeff e) hcross
    rw [coeff_mul_C, coeff_mul_C] at hc
    obtain ⟨_, he0, heinv⟩ := he
    have hfe : f = (coeff e (F t))⁻¹ * (coeff e (F f) * t) := by
      rw [hc, ← mul_assoc, inv_mul_cancel₀ he0, one_mul]
    rw [hfe]
    exact mul_mem_span heinv (mul_mem_span (hFz f hf e) (subset_span (Set.mem_singleton t)))
  · intro x hx
    rw [← hIs]
    exact Submodule.span_mono (Set.singleton_subset_iff.mpr htI) hx

theorem exists_eq_span_singleton_of_span_eq_span_singleton (hB : SpecLocalizationProperties vk) (hS : PowerSeriesExtensionProperties vk) : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : PowerSeriesHom vk K σ)
    {z ξ : Subalgebra vk.integer K} {I : Set K} {g : K}, IsDeformationMap τ →
    IsPoint z → MapsCoeffsInto τ z → IsGenericTranslate τ z ξ → MapsFieldOfDefinitionToPowerSeries vk ⇑τ → (∃ S : Set K, S.Finite ∧ I = span z S) →
    I ⊆ z → span z I = I → MapsCoeffsInto τ I → span ξ I = span ξ {g} →
    ∃ g' ∈ I, I = span z {g'} := by
  intro K _ _ σ _ τ z ξ I g hm hz hzk hg _hml hfg hIz hIs hIk hspan
  by_cases hg0 : g = 0
  · subst hg0
    have h0 : ∀ x ∈ I, x = 0 := fun x hx => by
      have hx' : x ∈ span ξ I := subset_span hx
      rw [hspan] at hx'
      simpa [span, Submodule.span_zero_singleton] using hx'
    refine ⟨0, by rw [← hIs]; exact zero_mem_span,
      Set.Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)⟩
    · rw [h0 x hx]
      exact zero_mem_span
    · have hx0 : x = 0 := by simpa [span, Submodule.span_zero_singleton] using hx
      rw [hx0, ← hIs]
      exact zero_mem_span
  · have hξl : IsLocalSubalgebra ξ := (hB.spec_iff.mp hg.1).1
    obtain ⟨t, htI, ht0, hts⟩ := hB.gen_of_princ hξl hg0 hspan
    exact exists_eq_span_singleton_of_subset_span_singleton vk hB hS τ hm hz hzk hg hfg hIz hIs hIk htI ht0
      (fun x hx => by rw [← hts]; exact subset_span hx)

end Desingularization.SemistableReduction.FiniteNormalization.TaylorExpansion.GenericTranslateSpan

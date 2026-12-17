import Foliation.AllRanks.Global.FieldCriterion.FieldCriterionFromKummerInvariance
import Foliation.AllRanks.Global.InvariantIdeals.DerivationConjugation

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
set_option linter.style.haveILetI false

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification LocalGoodness InvariantIdeals KummerCharts Module

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem divisorialSpanConditionKummerInvariant (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) : DivisorialSpanConditionKummerInvariant K F := by
  intro hK A P r' t G m h e hD hPA σ μ μ' _ _ hval hpg θ hθ
  classical
  haveI := hD.isAlgClosed_ambient
  haveI : IsAlgClosure K E := ⟨inferInstance, hK⟩
  let s : E ≃ₐ[K] E := σ.liftNormal E
  let s' : E ≃ₐ[k] E := s.restrictScalars k
  have hsK : ∀ a ∈ K, s' a = a := fun a ha => s.commutes ⟨a, ha⟩
  have hsK' : ∀ a ∈ K, s'.symm a = a := fun a ha => by
    conv_lhs => rw [← hsK a ha]
    exact s'.symm_apply_apply a
  have hsL : ∀ x (hx : x ∈ kummerExtension K G m h e), s' x = kummerAct σ x := fun x hx => by
    rw [kummerAct_eq_of_mem σ hx]
    exact AlgEquiv.liftNormal_commutes σ E ⟨x, hx⟩
  have hmemF : ∀ x, x ∈ fractionFieldIn (kummerChart K A G m h e) ↔ x ∈ kummerExtension K G m h e := fun x =>
    mem_fractionFieldIn_kummerChart_iff K A _ G m h e hD x
  have hsymmL : ∀ x (hx : x ∈ kummerExtension K G m h e), s'.symm x = kummerAct σ⁻¹ x := fun x hx => by
    apply s'.injective
    rw [AlgEquiv.apply_symm_apply, hsL _ (kummerAct_mem_kummerExtension σ⁻¹ hx), kummerAct_kummerAct_inv σ hx]
  have hsF : ∀ x ∈ fractionFieldIn (kummerChart K A G m h e), s' x ∈ fractionFieldIn (kummerChart K A G m h e) := by
    intro x hx
    rw [hmemF] at hx ⊢
    rw [hsL x hx]
    exact kummerAct_mem_kummerExtension σ hx
  have hsF' : ∀ x ∈ fractionFieldIn (kummerChart K A G m h e), s'.symm x ∈ fractionFieldIn (kummerChart K A G m h e) := by
    intro x hx
    rw [hmemF] at hx ⊢
    rw [hsymmL x hx]
    exact kummerAct_mem_kummerExtension σ⁻¹ hx
  have hmap' : (kummerChart K A G m h e).map s'.symm.toAlgHom = (kummerChart K A G m h e) := by
    ext y
    constructor
    · rintro hy
      obtain ⟨c, hc, rfl⟩ := Subalgebra.mem_map.1 hy
      show s'.symm c ∈ (kummerChart K A G m h e)
      rw [hsymmL c hc.2]
      exact kummerAct_mem_kummerChart K A G m h e hD.mem_functionField σ⁻¹ hc
    · intro hy
      refine Subalgebra.mem_map.2 ⟨kummerAct σ y, kummerAct_mem_kummerChart K A G m h e hD.mem_functionField σ hy, ?_⟩
      show s'.symm (kummerAct σ y) = y
      rw [hsymmL _ (kummerAct_mem_kummerExtension σ hy.2), kummerAct_inv_kummerAct σ hy.2]
  have hμv : ∀ z (hz : z ∈ fractionFieldIn (kummerChart K A G m h e)), μ' ⟨s' z, hsF z hz⟩ = μ ⟨z, hz⟩ := fun z hz =>
    hval ⟨z, hz⟩ ⟨s' z, hsF z hz⟩ (hsL z ((hmemF z).1 hz))
  have hO : ∀ z (hz : z ∈ fractionFieldIn (kummerChart K A G m h e)), (s' z ∈ valuationRingIn (fractionFieldIn (kummerChart K A G m h e)) μ' ↔ z ∈ valuationRingIn (fractionFieldIn (kummerChart K A G m h e)) μ) := by
    intro z hz
    constructor
    · rintro ⟨_, h2⟩
      exact ⟨hz, by rw [← hμv z hz]; exact h2⟩
    · rintro ⟨_, h2⟩
      exact ⟨hsF z hz, by rw [hμv z hz]; exact h2⟩
  have hM : ∀ z (hz : z ∈ fractionFieldIn (kummerChart K A G m h e)), (s' z ∈ valuationMaximalIdealIn (fractionFieldIn (kummerChart K A G m h e)) μ' ↔ z ∈ valuationMaximalIdealIn (fractionFieldIn (kummerChart K A G m h e)) μ) := by
    intro z hz
    constructor
    · rintro ⟨_, h2⟩
      exact ⟨hz, by rw [← hμv z hz]; exact h2⟩
    · rintro ⟨_, h2⟩
      exact ⟨hsF z hz, by rw [hμv z hz]; exact h2⟩
  obtain ⟨hθF, hθP, hθO, hθM⟩ := hθ
  have hθ' : conjDerivation s' θ ∈ foliationValuationLattice K F (fractionFieldIn (kummerChart K A G m h e)) μ' := by
    refine ⟨conjDerivation_mem_extendedFoliation K F s' hsK θ hθF, fun a ha => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · rw [conjDerivation_apply]
      exact hsF _ (hθP _ (hsF' a ha))
    · rw [conjDerivation_apply]
      have hz := hsF' x hx.1
      have h1 : s'.symm x ∈ valuationRingIn _ μ := (hO _ hz).1 (by rw [AlgEquiv.apply_symm_apply]; exact hx)
      have h2 := hθO _ h1
      exact (hO _ h2.1).2 h2
    · rw [conjDerivation_apply]
      have hz := hsF' x hx.1
      have h1 : s'.symm x ∈ valuationMaximalIdealIn _ μ := (hM _ hz).1 (by rw [AlgEquiv.apply_symm_apply]; exact hx)
      have h2 := hθM _ h1
      exact (hM _ h2.1).2 h2
  obtain ⟨n, c, δ, hc, hδ, hsum⟩ := hpg hθ'
  have hback : θ = conjDerivation s'.symm (conjDerivation s' θ) := by
    ext x
    simp [conjDerivation_apply]
  have hPfix : ∀ p ∈ P, s'.symm p = p := fun p hp => hsK' p (hD.mem_functionField p (hPA hp))
  refine ⟨n, fun i => s'.symm (c i), fun i => conjDerivation s'.symm (δ i), fun i => ?_, fun i => ?_, ?_⟩
  · have hz := hsF' _ (hc i).1
    exact (hO _ hz).1 (by rw [AlgEquiv.apply_symm_apply]; exact hc i)
  · have := conjDerivation_mem_foliationLogDerivationExtensions_of_fixes K F s'.symm hsK' (kummerChart K A G m h e) P hPfix (δ i) (hδ i)
    rwa [hmap'] at this
  · let Φ : Derivation k E E →+ Derivation k E E :=
      { toFun := conjDerivation s'.symm, map_zero' := conjDerivation_zero _, map_add' := conjDerivation_add _ }
    have hΦ : conjDerivation s'.symm (∑ i, c i • δ i) = ∑ i, conjDerivation s'.symm (c i • δ i) := map_sum Φ _ _
    rw [hback, hsum, hΦ]
    simp only [conjDerivation_smul]

theorem descentSt_holds {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K}
    {π : IdealSheaf k K} : GoodKummerChartDescends K F X π :=
  descentSt_of_divisorialSpanConditionKummerInvariant (divisorialSpanConditionKummerInvariant K F)

theorem kummerChartGoodOfHenselianCover_holds {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K}
    {π : IdealSheaf k K} : KummerChartGoodOfHenselianCover K F X π :=
  kummerChartGoodOfHenselianCover_of_divisorialSpanConditionKummerInvariant (divisorialSpanConditionKummerInvariant K F)

end Foliation.AllRanks.Global.FieldCriterion

import Mathlib
import Foliation.CodimOne.ClosedForms.CommutingSemisimpleParts

universe u v

open MvPowerSeries Foliation.CodimOne.PowerSeries Polynomial

namespace Foliation.CodimOne.ClosedForms

open ClosedForms

theorem existsTorusDataOfModule : ExistsTorusDataOfModule.{u, v} := by
  intro K _ _ _ σ _ _ B TT q hTT hm b hb hli hc hSs
  obtain ⟨hTTΛ, -, hinv⟩ := hTT
  obtain ⟨Ss, hSsJ, hSsli⟩ := hSs
  have hm' : ∀ Y : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K), Y ∈ TT → ∀ f,
      Y f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) := hm
  have hinv' : ∀ D : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K), D ∈ TT →
      ∀ E : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K), E ∈ TT → ⁅D, E⁆ ∈ TT := hinv
  obtain ⟨Y, S, N, hYT, hYb, hJ, hSN, hScomm, hgood⟩ := exists_commuting_semisimpleParts hinv' hm' hb hli hc q le_rfl
  have hYb' : ∀ j, Y j - b j ∈ (IsLocalRing.maximalIdeal (MvPowerSeries σ K) • TT :
      Submodule (MvPowerSeries σ K) (Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))) := fun j => by
    have := hYb j; rwa [show Fin.castLE le_rfl j = j from Fin.ext rfl] at this
  choose Z hZT hZS hZb using fun j => exists_lie_eq_zero_lift hb S hgood hScomm (b j) (hb.1 j)
  obtain ⟨hcm, hZbasis⟩ := isBasisOfDerivationSubmodule_of_sub_mem_maximalIdeal_smul hb hZb
  have hSm : ∀ j, ∀ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K),
      S j f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) :=
    fun j => (isSemisimplePartMatrix_linearPartMatrix _ _ _ (hJ j) (hSN j)).2.1
  have hlinY : ∀ j, linearPartMatrix K (Y j) = linearPartMatrix K (b j) := fun j => by
    have := linearPartMatrix_eq_zero_of_mem_maximalIdeal_smul hm' hb _ (hYb' j); rwa [linearPartMatrix_sub, sub_eq_zero] at this
  have hlinZ : ∀ j, linearPartMatrix K (Z j) = linearPartMatrix K (b j) := fun j => by
    have := linearPartMatrix_eq_zero_of_mem_maximalIdeal_smul hm' hb _ (hZb j); rwa [linearPartMatrix_sub, sub_eq_zero] at this
  have hlinS : ∀ j, linearPartMatrix K (S j) = Ss j := fun j => by
    have h1 := (isSemisimplePartMatrix_linearPartMatrix _ _ _ (hJ j) (hSN j)).1
    rw [hlinY j] at h1
    exact isSemisimplePartMatrix_unique _ _ _ h1 (hSsJ j)
  have hlinN : ∀ j, linearPartMatrix K (Z j - S j) = linearPartMatrix K (b j) - Ss j := fun j => by
    rw [linearPartMatrix_sub, hlinZ, hlinS]
  have hnil : ∀ j, IsNilpotent (linearPartMatrix K (Z j - S j)) := fun j => by rw [hlinN]; exact (hSsJ j).2.1
  have hcommN : ∀ i j, Commute (linearPartMatrix K (Z i - S i)) (linearPartMatrix K (Z j - S j)) := by
    intro i j
    rw [hlinN, hlinN]
    obtain ⟨pi, hpi⟩ := exists_aeval_eq_of_isSemisimplePartMatrix _ _ (hSsJ i)
    obtain ⟨pj, hpj⟩ := exists_aeval_eq_of_isSemisimplePartMatrix _ _ (hSsJ j)
    rw [hpi, hpj]
    have h1 : Commute (linearPartMatrix K (b i)) (linearPartMatrix K (b j)) := hc i j
    have h2 := commute_aeval_right_of_commute _ _ h1 pj
    have h3 := (commute_aeval_right_of_commute _ _ h1.symm pi).symm
    have h4 := (commute_aeval_right_of_commute _ _ h2.symm pi).symm
    exact (h1.sub_right h2).sub_left (h3.sub_right h4)
  have hYm : ∀ j, ∀ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K),
      Y j f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) := fun j f _ => hm' _ (hYT j) f
  have hLoc : ∀ j, IsAdicSemisimple K (S j) := fun j => ⟨hSm j, fun n => by
    obtain ⟨τX, τS, τN, -, hτS, -, -, hss, -, -⟩ := (hJ j).2 n
    exact ⟨τS, hτS, hss⟩⟩
  obtain ⟨-, -, hD, -⟩ := derivation_jordanDecomposition.{u, v, 0} K σ (0 : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))
    (fun f _ => by rw [Derivation.zero_apply]; exact zero_mem _)
  obtain ⟨z, w, hz, hzw, hzB⟩ := hD (Fin q) S B hLoc hScomm
  have hstab : ∀ j, ∀ bb ∈ B, S j (MvPowerSeries.X bb) ∈ Ideal.span {(MvPowerSeries.X bb : MvPowerSeries σ K)} := by
    intro j bb hbb
    have hB := ((derivation_jordanDecomposition.{u, v, 0} K σ (Y j) (hYm j)).2.1 (S j) (N j) (hJ j)).1
    refine hB ((Ideal.span {(MvPowerSeries.X bb : MvPowerSeries σ K)}).restrictScalars K) (Foliation.CodimOne.ClosedForms.isAdicClosed_restrictScalars_of_moduleFinite _) ?_ (MvPowerSeries.X bb)
      (Ideal.subset_span rfl)
    intro f hf
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.1 hf
    show Y j (g * MvPowerSeries.X bb) ∈ Ideal.span {(MvPowerSeries.X bb : MvPowerSeries σ K)}
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_left _ _ ((show ∀ i : B, Y j (MvPowerSeries.X (i : σ)) ∈ Ideal.span {(MvPowerSeries.X (i : σ) : MvPowerSeries σ K)}
        from hTTΛ (hYT j)) ⟨bb, hbb⟩))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
  have hzB' := hzB hstab
  have hNm : ∀ j, ∀ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K),
      (Z j - S j) f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) := fun j f hf => by
    rw [Derivation.sub_apply]; exact sub_mem (hm' _ (hZT j) f) (hSm j f hf)
  have hSSD : ∀ j, IsSemisimplePartDerivation K (Z j) (S j) := by
    intro j
    have hZm : ∀ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K),
        Z j f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) := fun f _ => hm' _ (hZT j) f
    refine ⟨by ext f; simp, fun n => ?_⟩
    obtain ⟨τX, τS, τN, -, hτS, -, -, hss, -, -⟩ := (hJ j).2 n
    set τZ := PowerSeriesAdic.inducedQuotEnd (IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n) (Z j).toLinearMap
      (Foliation.CodimOne.ClosedForms.derivation_apply_mem_maximalIdeal_pow_of_apply_mem_maximalIdeal (Z j) hZm n) with hτZ
    have hτZi : InducesOnQuotient K σ (IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n) (Z j).toLinearMap τZ :=
      PowerSeriesAdic.inducesOnQuotient_inducedQuotEnd _ _ _
    have hτNi : InducesOnQuotient K σ (IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n) (Z j - S j).toLinearMap
        (τZ - τS) := fun f => by
      rw [LinearMap.sub_apply, hτZi f, hτS f, ← Submodule.Quotient.mk_sub]; rfl
    refine ⟨τZ, τS, τZ - τS, hτZi, hτS, hτNi, (add_sub_cancel τS τZ).symm, hss, ?_, ?_⟩
    · exact (derivation_jordanDecomposition.{u, v, 0} K σ (Z j - S j) (hNm j)).2.2.2 (hnil j) n _ hτNi
    · have hcSZ : Commute τS τZ := by
        refine LinearMap.ext fun x => ?_
        obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        simp only [Module.End.mul_apply]
        rw [hτZi f, hτS, hτS f, hτZi]
        congr 1
        have := congrArg (fun D : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K) => D f) (hZS j j)
        simp only [Derivation.commutator_apply, Derivation.zero_apply, sub_eq_zero] at this
        simpa using this
      exact hcSZ.sub_right (Commute.refl τS)
  have hbr : ∀ i j (d : ℕ), ∀ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ d,
      ⁅Z i - S i, Z j - S j⁆ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ (d + 1) := by
    intro i j d f hf
    have e : ⁅Z i - S i, Z j - S j⁆ = ⁅Z i, Z j⁆ := by
      rw [sub_lie, lie_sub, lie_sub, ← lie_skew (Z i) (S j), hZS i j, hZS j i, hScomm i j]
      simp
    rw [e]
    exact apply_mem_pow_succ_of_mem_maximalIdeal_smul hm' _ (lie_mem_maximalIdeal_smul hinv' hm' hb hli hc _ (hZT i) _ (hZT j)) d f hf
  refine ⟨S, z, Z, w, ⟨hScomm, ?_, hz, hzw, ?_, hZbasis, fun i j => hZS j i, ?_, ?_, hnil, hcommN, hSSD⟩,
    hcm, fun d => exists_length_prod_raises_order (fun j => Z j - S j) hNm hnil hbr d⟩
  · apply linearIndependent_weights_of_linearIndependent_linearPartMatrix z hz S hSm w hzw
    have : (fun j => linearPartMatrix K (S j)) = Ss := _root_.funext hlinS
    rw [this]; exact hSsli
  · intro bb hbb
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 (hzB' bb hbb)
    exact ⟨g, isUnit_of_coord_eq_mul_X z hz bb g hg.symm, hg.symm⟩
  · intro i D hD
    have := (hgood i).1 0 D (by rwa [maximalIdeal_pow_zero_smul]); rwa [maximalIdeal_pow_zero_smul] at this
  · intro i j
    rw [lie_sub, hZS j i, hScomm i j, sub_self]

end Foliation.CodimOne.ClosedForms

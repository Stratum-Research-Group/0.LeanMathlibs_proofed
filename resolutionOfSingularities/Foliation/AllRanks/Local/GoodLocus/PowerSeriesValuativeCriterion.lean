import Mathlib
import Foliation.AllRanks.Local.GoodLocus.LinearPartsPowerSeries
import Foliation.AllRanks.Local.GoodLocus.PowerSeriesValuationBound
import Foliation.AllRanks.Local.GoodLocus.LieAlgebraJordanLemmas
import Foliation.CodimOne.ClosedForms.InvolutiveModuleTorusData
import Foliation.CodimOne.ClosedForms.LogFrobeniusIteration
import Foliation.CodimOne.ClosedForms.TorusBasisAndJacobian
import Foliation.CodimOne.PowerSeries.FracDerivationLogFrame

universe u v

open IsLocalRing Foliation.Statement.RationalCharts MvPowerSeries Foliation.CodimOne.PowerSeries Foliation.CodimOne.ClosedForms

namespace Foliation.AllRanks.Local.GoodLocus

theorem valuation_coeffs_nonneg_powerSeries_of_linearPartMatrix_basis (hL2 : PowerSeriesStronglyGoodActionFaithfulAbelian.{u, v}) : PowerSeriesStronglyGoodCoefficientsNonneg.{u, v} := by
  intro K _ _ _ σ _ _ B TT ρ hTT hSG δ hδ μ hμ0 hμ1 cc hθ
  classical

  obtain ⟨c, a, Ψ, TT', -, -, hTT', hM', Ds, hDs, hDsT, hExtT, -, hspan⟩ :=
    LogFrobenius.isFreeInvolutiveLogModule_iterated_straightening K σ B TT ρ hTT
  have hSG' : IsStronglyGood TT' :=
    (isotropy_conormal_of_powerSeries_splitting K σ B TT c a (ρ - a) Ψ TT' Ds hTT' hM' hDs hDsT hExtT hspan).2.2.2.2.1 hSG
  obtain ⟨b0, hb0⟩ := hTT'.2.1
  obtain ⟨hli, hcomm, hss⟩ := hL2 K (B ⊕ Fin c) TT' hTT'.2.2 hM' hSG' (ρ - a) b0 hb0
  obtain ⟨S, z, Z, w, hTD, -, hLd⟩ :=
    existsTorusDataOfModule K (B ⊕ Fin c) (standardBoundary B c) TT' (ρ - a) hTT' hM' b0 hb0 hli hcomm hss
  obtain ⟨-, hwli, hzc, hSz, -, hZb, -, -, hSN, -⟩ := hTD
  let Y : Fin (ρ - a) → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K) := fun k => coeffwiseExtension Ψ (Z k)
  have hY : ∀ k, IsCoeffwiseExtension Ψ (Z k) (Y k) := fun k => isCoeffwiseExtension_coeffwiseExtension Ψ (Z k)
  have hYT : ∀ k, Y k ∈ TT := fun k => hExtT _ (hZb.1 k) _ (hY k)
  choose P Q hPQ using fun j => exists_rep_pderiv_w_extension Ψ hZb hY hspan (hδ.1 j)
  choose α hα _ using fun t => hδ.2 (Ds t) (hDsT t)
  choose β hβ _ using fun k => hδ.2 (Y k) (hYT k)
  have hid : ∀ j l, ∑ t, P j t * α t l + ∑ k, Q j k * β k l = if j = l then 1 else 0 := by
    intro j
    have e1 : δ j = ∑ l, (∑ t, P j t * α t l + ∑ k, Q j k * β k l) • δ l := by
      calc δ j = ∑ t, P j t • Ds t + ∑ k, Q j k • Y k := hPQ j
        _ = ∑ t, P j t • ∑ l, α t l • δ l + ∑ k, Q j k • ∑ l, β k l • δ l := by
          refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun t _ => by rw [← hα t])
            (Finset.sum_congr rfl fun k _ => by rw [← hβ k])
        _ = ∑ l, (∑ t, P j t * α t l + ∑ k, Q j k * β k l) • δ l := by
          simp only [Finset.smul_sum, smul_smul, add_smul, Finset.sum_smul, Finset.sum_add_distrib]
          congr 1 <;> exact Finset.sum_comm
    have e2 : δ j = ∑ l, (if j = l then (1 : MvPowerSeries σ K) else 0) • δ l := by simp
    obtain ⟨_, _, huniq⟩ := hδ.2 (δ j) (hδ.1 j)
    have := (huniq _ e1).trans (huniq _ e2).symm
    exact fun l => congrFun this l

  let alg := algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ)
  let g : Fin a → FormalMeromorphic K σ := fun t => ∑ j, cc j * alg (P j t)
  let h : Fin (ρ - a) → FormalMeromorphic K σ := fun k => ∑ j, cc j * alg (Q j k)
  have hδf : ∀ j f, δ j f = ∑ t, P j t * Ds t f + ∑ k, Q j k * Y k f := fun j f => by
    rw [hPQ j]; exact rep_pderiv_w_extension_apply (P j) (Q j) f
  have hθf : ∀ f, ∑ j, cc j * fractionRingDerivation (δ j) (alg f) = ∑ t, g t * alg (Ds t f) + ∑ k, h k * alg (Y k f) := by
    intro f
    simp only [alg, fractionRingDerivation_algebraMap, hδf, map_add, map_sum, map_mul, _root_.mul_add, Finset.mul_sum,
      Finset.sum_add_distrib, g, h, Finset.sum_mul]
    congr 1 <;> rw [Finset.sum_comm] <;> simp [_root_.mul_assoc]
  have hcc : ∀ l, cc l = ∑ t, g t * alg (α t l) + ∑ k, h k * alg (β k l) := by
    intro l
    have : ∑ t, g t * alg (α t l) + ∑ k, h k * alg (β k l) =
        ∑ j, cc j * alg (∑ t, P j t * α t l + ∑ k, Q j k * β k l) := by
      simp only [g, h, Finset.sum_mul, map_add, map_sum, map_mul, _root_.mul_add, Finset.mul_sum, Finset.sum_add_distrib,
        _root_.mul_assoc]
      congr 1 <;> exact Finset.sum_comm
    rw [this]
    simp [hid, apply_ite alg]

  have hDw : ∀ s t, Ds s (adjoinedVariable Ψ t) = if t = s then 1 else 0 := fun s t => pderiv_w_apply_adjoinedVariable Ψ (hDs s) t
  have hYw : ∀ k t, Y k (adjoinedVariable Ψ t) = 0 := fun k t => (hY k).1 t
  have hg : ∀ t, 0 ≤ μ (g t) := by
    intro t
    have e : ∑ s, g s * alg (Ds s (adjoinedVariable Ψ t)) + ∑ k, h k * alg (Y k (adjoinedVariable Ψ t)) = g t := by
      simp [hDw, hYw, apply_ite alg]
    calc (0 : WithTop ℤ) ≤ μ (alg (adjoinedVariable Ψ t)) := hμ0 _
      _ ≤ μ (∑ j, cc j * fractionRingDerivation (δ j) (alg (adjoinedVariable Ψ t))) := hθ _
      _ = μ (g t) := by rw [hθf, e]

  let φ : MvPowerSeries (B ⊕ Fin c) K →+* FormalMeromorphic K σ := alg.comp (straighteningInclusionAlgHom Ψ).toRingHom
  have hφ : ∀ f, φ f = alg (straighteningInclusion Ψ f) := fun f => by
    simp [φ, LogFrobenius.straighteningInclusion_eq_straighteningInclusionAlgHom]
  have hφinj : Function.Injective φ := by
    intro x y hxy
    rw [hφ, hφ] at hxy
    have e := congrArg (fun r => killCompl (Function.Embedding.inl : (B ⊕ Fin c) ↪ (B ⊕ Fin c) ⊕ Fin a) (Ψ r))
      (IsFractionRing.injective (MvPowerSeries σ K) (FormalMeromorphic K σ) hxy)
    simpa only [LogFrobenius.killCompl_equiv_apply_straighteningInclusion] using e
  have h0' : ∀ f, 0 ≤ μ (φ f) := fun f => by rw [hφ]; exact hμ0 _
  have h1' : ∀ f ∈ maximalIdeal (MvPowerSeries (B ⊕ Fin c) K), 0 < μ (φ f) := fun f hf => by
    rw [hφ]; exact hμ1 _ (straighteningInclusion_mem_maximalIdeal Ψ hf)
  have hz0 : ∀ i, z i ≠ 0 := by
    intro i hzi
    have hu := isUnit_det_jacobianAtZero z hzc
    rw [Matrix.det_eq_zero_of_row_eq_zero i (fun k => by simp [jacobianAtZero, hzi])] at hu
    exact not_isUnit_zero hu
  have hDinc : ∀ t f, Ds t (straighteningInclusion Ψ f) = 0 := fun t f => pderiv_w_apply_straighteningInclusion Ψ (hDs t) f
  have hYinc : ∀ k f, Y k (straighteningInclusion Ψ f) = straighteningInclusion Ψ (Z k f) := fun k f => (hY k).2 f
  have hθ' : ∀ f, μ (φ f) ≤ μ (∑ k, h k * φ (Z k f)) := by
    intro f
    have e0 := hθ (straighteningInclusion Ψ f)
    rw [hθf] at e0
    have e : ∑ t, g t * alg (Ds t (straighteningInclusion Ψ f)) + ∑ k, h k * alg (Y k (straighteningInclusion Ψ f)) = ∑ k, h k * φ (Z k f) := by
      simp [hDinc, hYinc, hφ]
    rw [hφ]; rwa [e] at e0
  have hh := valuation_coeffs_nonneg_of_torus_data φ hφinj μ h0' h1' S Z w z hwli hz0 (coord_mem_maximalIdeal z hzc) hSz hSN hLd h hθ'

  intro l
  rw [hcc l]
  refine le_trans (le_min ?_ ?_) (AddValuation.map_add _ _ _)
  · refine AddValuation.map_le_sum μ (fun t _ => ?_)
    rw [AddValuation.map_mul]; exact add_nonneg (hg t) (hμ0 _)
  · refine AddValuation.map_le_sum μ (fun k _ => ?_)
    rw [AddValuation.map_mul]; exact add_nonneg (hh k) (hμ0 _)

theorem valuation_coeffs_nonneg_powerSeries : PowerSeriesStronglyGoodCoefficientsNonneg.{u, v} :=
  valuation_coeffs_nonneg_powerSeries_of_linearPartMatrix_basis (linearPartMatrix_basis_commute_indep_of_jordan_facts commute_of_lieSubalgebra_without_nilpotents jordanParts_linear_commute_of_commuting_family)

theorem linearPartMatrix_basis_commute_indep : PowerSeriesStronglyGoodActionFaithfulAbelian.{u, v} :=
  linearPartMatrix_basis_commute_indep_of_jordan_facts commute_of_lieSubalgebra_without_nilpotents jordanParts_linear_commute_of_commuting_family

end Foliation.AllRanks.Local.GoodLocus

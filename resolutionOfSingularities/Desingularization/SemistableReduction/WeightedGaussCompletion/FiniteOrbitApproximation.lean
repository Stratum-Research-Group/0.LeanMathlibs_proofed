import Desingularization.SemistableReduction.WeightedGaussCompletion.FiniteResidueImage
open Polynomial Filter Topology
open Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

theorem exists_finset_norm_sub_lt_one_orbit (S : SimpleRootSetup K) (Γ : Subgroup (S.compositum ≃+* S.compositum)) (hgood : ∀ γ ∈ Γ, IsResiduallyTrivialIsometry S γ)
    (hL : ∀ γ ∈ Γ, ∀ y : S.compositum, (y : K) ∈ S.L → γ y = y)
    (hP : ∀ γ ∈ Γ, ∀ y : S.compositum, (y : K) ∈ S.P → (γ y : K) ∈ S.P ∧ (y ≠ 0 → ‖(γ y : K) - y‖ < ‖(y : K)‖))
    (y : S.compositum) (hy1 : ‖(y : K)‖ ≤ 1)
    (hfinR : {r : Desingularization.NonarchimedeanAnalysis.NormResidueField K | ∃ σ ∈ imageFixingIsometrySubgroup S, r = residue (σ ⟨y, S.compositum_le_compositumClosureAdjoinRoot y.2⟩ : K)}.Finite) :
    ∃ T : Finset K, ∀ γ ∈ Γ, ∃ t ∈ T, ‖(γ y : K) - t‖ < 1 := by
  classical
  have hstab : ∀ δ (hδ : δ ∈ Γ), (∀ i, ‖((hgood δ hδ).extension (S.liftedCofactor.coeff i) : K) - S.liftedCofactor.coeff i‖ < 1) →
      residue (δ y : K) ∈ {r : Desingularization.NonarchimedeanAnalysis.NormResidueField K | ∃ σ ∈ imageFixingIsometrySubgroup S, r = residue (σ ⟨y, S.compositum_le_compositumClosureAdjoinRoot y.2⟩ : K)} := by
    intro δ hδ hst
    have hδ' : δ⁻¹ ∈ Γ := Γ.inv_mem hδ
    obtain ⟨σ, hσ, hag⟩ := (hgood δ hδ).exists_mem_imageFixingIsometrySubgroup_extending hst (hL δ hδ) fun z hz =>
      ⟨(hP δ hδ z hz).1, (hP δ⁻¹ hδ' z hz).1, (hP δ hδ z hz).2⟩
    exact ⟨σ, hσ, by rw [hag]⟩
  set R := {r : Desingularization.NonarchimedeanAnalysis.NormResidueField K | ∃ σ ∈ imageFixingIsometrySubgroup S, r = residue (σ ⟨y, S.compositum_le_compositumClosureAdjoinRoot y.2⟩ : K)}
  set Dset := {dd : (Desingularization.NonarchimedeanAnalysis.NormResidueField K)[X] | dd.Monic ∧ dd ∣ residuePolynomial S.g}
  have hDfin : Dset.Finite := setOf_monic_dvd_finite _ (residuePolynomial_monic_of_monic S.chartGerm).1.ne_zero
  set repF : (Desingularization.NonarchimedeanAnalysis.NormResidueField K)[X] → (S.compositum ≃+* S.compositum) := fun dd =>
    if h : ∃ γ, ∃ hγ : γ ∈ Γ, (hgood γ hγ).reducedConjCofactor = dd then Classical.choose h else 1
  have hrepF : ∀ dd, (∃ γ, ∃ hγ : γ ∈ Γ, (hgood γ hγ).reducedConjCofactor = dd) →
      ∃ h : repF dd ∈ Γ, (hgood _ h).reducedConjCofactor = dd := by
    intro dd h
    simp only [repF, dif_pos h]
    exact Classical.choose_spec h
  set aF : Desingularization.NonarchimedeanAnalysis.NormResidueField K → S.compositum := fun r =>
    if h : ∃ δ, ∃ hδ : δ ∈ Γ, (∀ i, ‖((hgood δ hδ).extension (S.liftedCofactor.coeff i) : K) - S.liftedCofactor.coeff i‖ < 1) ∧
      residue (δ y : K) = r then Classical.choose h y else 0
  have haF : ∀ r, (∃ δ, ∃ hδ : δ ∈ Γ, (∀ i, ‖((hgood δ hδ).extension (S.liftedCofactor.coeff i) : K) - S.liftedCofactor.coeff i‖ < 1) ∧
      residue (δ y : K) = r) → ∃ δ ∈ Γ, aF r = δ y ∧ residue (δ y : K) = r := by
    intro r h
    simp only [aF, dif_pos h]
    obtain ⟨hδ, -, hr⟩ := Classical.choose_spec h
    exact ⟨_, hδ, rfl, hr⟩
  refine ⟨(hDfin.toFinset ×ˢ hfinR.toFinset).image fun q => ((repF q.1) (aF q.2) : K), ?_⟩
  intro γ hγ
  set dd := (hgood γ hγ).reducedConjCofactor
  obtain ⟨hγ', hN'⟩ := hrepF dd ⟨γ, hγ, rfl⟩
  set γ' := repF dd
  set δ := γ.trans γ'.symm
  have hδ : δ ∈ Γ := by
    have : δ = γ'⁻¹ * γ := by ext x; rfl
    rw [this]; exact Γ.mul_mem (Γ.inv_mem hγ') hγ
  have hst := (hgood γ hγ).norm_extension_sub_lt_one_of_reducedConjCofactor_eq (hgood γ' hγ') (hgood δ hδ) hN'.symm
  set r := residue (δ y : K)
  have hrR : r ∈ R := hstab δ hδ hst
  obtain ⟨δ₀, hδ₀, haeq, hδ₀r⟩ := haF r ⟨δ, hδ, hst, rfl⟩
  refine ⟨(γ' (aF r) : K), Finset.mem_image.2 ⟨(dd, r), Finset.mem_product.2
    ⟨hDfin.mem_toFinset.2 ((hgood γ hγ).reducedConjCofactor_monic_dvd), hfinR.mem_toFinset.2 hrR⟩, rfl⟩, ?_⟩
  have hγy : γ y = γ' (δ y) := by
    change γ y = γ' (γ'.symm (γ y)); rw [RingEquiv.apply_symm_apply]
  rw [hγy, ← Subfield.coe_sub, ← map_sub, (hgood γ' hγ').iso, Subfield.coe_sub, haeq]
  have h1 : ‖(δ y : K)‖ ≤ 1 := by rw [(hgood δ hδ).iso]; exact hy1
  have h2 : ‖(δ₀ y : K)‖ ≤ 1 := by rw [(hgood δ₀ hδ₀).iso]; exact hy1
  exact (residue_eq_residue_iff h1 h2).1 hδ₀r.symm

end Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

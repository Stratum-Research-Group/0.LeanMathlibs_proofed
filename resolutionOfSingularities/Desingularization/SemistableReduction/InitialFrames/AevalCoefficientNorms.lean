import Desingularization.SemistableReduction.InitialFrames.IsometricFieldRange
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.CoefficientBaseChange
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {P Q : Type u} [NormedField P] [NormedField Q] {σ τ : Type}

theorem coeff_aeval_eq_sum_of_support_subset {R : Type u} [CommRing R] (y : σ → MvPowerSeries τ R) (G : MvPolynomial σ R)
    (s : Finset (σ →₀ ℕ)) (hs : G.support ⊆ s) (I' : τ →₀ ℕ) :
    coeff I' (MvPolynomial.aeval y G) = ∑ d ∈ s, G.coeff d * coeff I' (d.prod fun l e => y l ^ e) := by
  conv_lhs => rw [G.as_sum]
  rw [map_sum, map_sum]
  rw [Finset.sum_subset hs]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      MvPowerSeries.coeff_smul]
  · intro d _ hd
    rw [MvPolynomial.notMem_support_iff.1 hd]; simp

theorem map_finsuppProd_pow (i : P →+* Q) (y : σ → MvPowerSeries τ P) (d : σ →₀ ℕ) :
    MvPowerSeries.map i (d.prod fun l e => y l ^ e) = d.prod fun l e => (MvPowerSeries.map i (y l)) ^ e := by
  simp [Finsupp.prod, map_prod, map_pow]

theorem exists_norm_coeff_le_norm_coeff_aeval_map (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) (π : Q →ₗ[i.fieldRange] i.fieldRange)
    (hπ1 : ∀ c : i.fieldRange, π c = c) (hπ2 : ∀ x, ‖π x‖ ≤ ‖x‖) (y : σ → MvPowerSeries τ P)
    (hJ : ∀ (G : MvPolynomial σ P) I, ∃ I', ‖G.coeff I‖ ≤ ‖coeff I' (MvPolynomial.aeval y G)‖)
    (G : MvPolynomial σ Q) (I : σ →₀ ℕ) :
    ∃ I', ‖G.coeff I‖ ≤ ‖coeff I' (MvPolynomial.aeval (fun l => MvPowerSeries.map i (y l)) G)‖ := by
  classical
  by_cases h0 : G.coeff I = 0
  · exact ⟨0, by rw [h0, norm_zero]; exact norm_nonneg _⟩
  set g := G.coeff I with hg
  set G₁ : MvPolynomial σ Q := g⁻¹ • G with hG₁
  have h1 : G₁.coeff I = 1 := by rw [hG₁, MvPolynomial.coeff_smul, smul_eq_mul, inv_mul_cancel₀ h0]
  have hρ : ∀ x, ∃ b, i b = (π x : Q) := fun x => RingHom.mem_fieldRange.1 (π x).2
  choose ρ hρ using hρ
  set Gp : MvPolynomial σ P := ∑ d ∈ G₁.support, MvPolynomial.monomial d (ρ (G₁.coeff d)) with hGp
  have hGpc : ∀ d ∈ G₁.support, Gp.coeff d = ρ (G₁.coeff d) := by
    intro d hd
    rw [hGp, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']; simp [hd]
  have hGps : Gp.support ⊆ G₁.support := by
    intro d hd
    by_contra hd'
    rw [MvPolynomial.mem_support_iff, hGp, MvPolynomial.coeff_sum] at hd
    apply hd
    refine Finset.sum_eq_zero fun d' hd'' => ?_
    rw [MvPolynomial.coeff_monomial, if_neg]
    rintro rfl; exact hd' hd''
  have hI : I ∈ G₁.support := by rw [MvPolynomial.mem_support_iff, h1]; exact one_ne_zero
  obtain ⟨I', hI'⟩ := hJ Gp I
  refine ⟨I', ?_⟩
  have key : i (coeff I' (MvPolynomial.aeval y Gp)) =
      (π (coeff I' (MvPolynomial.aeval (fun l => MvPowerSeries.map i (y l)) G₁)) : Q) := by
    rw [coeff_aeval_eq_sum_of_support_subset y Gp G₁.support hGps, coeff_aeval_eq_sum_of_support_subset _ G₁ G₁.support subset_rfl, map_sum, map_sum]
    simp only [AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [hGpc d hd, map_mul, hρ, ← map_finsuppProd_pow, MvPowerSeries.coeff_map]
    have hm : i (coeff I' (d.prod fun l e => y l ^ e)) ∈ i.fieldRange := RingHom.mem_fieldRange.2 ⟨_, rfl⟩
    have : G₁.coeff d * i (coeff I' (d.prod fun l e => y l ^ e)) =
        (⟨_, hm⟩ : i.fieldRange) • G₁.coeff d := by
      rw [mul_comm]; rfl
    rw [this, map_smul, smul_eq_mul]; push_cast; ring
  have hρ1 : ‖ρ (G₁.coeff I)‖ = 1 := by
    rw [← hi, hρ, h1]
    have := hπ1 1
    simp only [OneMemClass.coe_one] at this
    rw [this]; simp
  rw [hGpc I hI, hρ1, ← hi, key] at hI'
  have h2 := hI'.trans (hπ2 _)
  rw [hG₁, map_smul, MvPowerSeries.coeff_smul, norm_mul, norm_inv] at h2
  rwa [le_inv_mul_iff₀ (norm_pos_iff.2 h0), mul_one] at h2

end
end Desingularization.SemistableReduction.AffinoidFrames.CoefficientBaseChange

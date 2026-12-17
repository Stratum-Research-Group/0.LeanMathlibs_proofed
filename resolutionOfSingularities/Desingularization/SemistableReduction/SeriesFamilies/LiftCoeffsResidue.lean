import Desingularization.SemistableReduction.SeriesFamilies.AppendExponentsBoxSums
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.AddedVariables
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BallFamilies.PolynomialsOnBoxes
universe u

section
variable {L : Type u} [Field L] {σ β : Type}

theorem sum_pairMonomial_append_ne_zero {ρ : ℕ} (F G : Fin ρ → MvPowerSeries σ L) (F₀ G₀ : MvPowerSeries (σ ⊕ β) L)
    (hR : ∀ D (g : (Fin ρ →₀ ℕ) → L), (∃ α ∈ box ρ D, g α ≠ 0) → ∑ α ∈ box ρ D, C (g α) * pairMonomial D F G α ≠ 0)
    (hG : inrDegreeZeroPart G₀ ≠ 0) (ht : F₀ * inrDegreeZeroPart G₀ - G₀ * inrDegreeZeroPart F₀ ≠ 0) (D : ℕ) (g : (Fin (ρ + 1) →₀ ℕ) → L)
    (hg : ∃ ν ∈ box (ρ + 1) D, g ν ≠ 0) :
    ∑ ν ∈ box (ρ + 1) D, C (g ν) * pairMonomial D (Fin.append (fun i => rename Sum.inl (F i)) (fun _ : Fin 1 => F₀))
      (Fin.append (fun i => rename Sum.inl (G i)) (fun _ : Fin 1 => G₀)) ν ≠ 0 := by
  have : IsDomain (MvPowerSeries (σ ⊕ β) L) := NoZeroDivisors.to_isDomain _
  rw [sum_box_pairMonomial_append_eq_sum_range]
  refine sum_mul_pow_mul_pow_ne_zero inrDegreeZeroPartRingHom F₀ G₀ (inrDegreeZeroPart_idem F₀) (inrDegreeZeroPart_idem G₀) hG ht D
    (fun j => rename Sum.inl (∑ α ∈ box ρ D, C (g (appendExponents α (Finsupp.single 0 j))) * pairMonomial D F G α))
    (fun j => inrDegreeZeroPart_rename_inl _) ?_
  obtain ⟨ν, hν, hgν⟩ := hg
  obtain ⟨h1, h2⟩ := (mem_box_add_iff ν).mp hν
  refine ⟨rightExponents ν 0, (mem_box _).mp h2 0, rename_inl_ne_zero (hR D _ ⟨leftExponents ν, h1, ?_⟩)⟩
  rw [single_zero_apply_zero_eq_self, appendExponents_leftExponents_rightExponents]; exact hgν
end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] (z : Subalgebra k K) {τ : Type}

def liftCoeffs (F : MvPowerSeries τ K) (hF : HasCoeffsIn (z : Set K) F) : MvPowerSeries τ z := fun d => ⟨coeff d F, hF d⟩

theorem coeff_liftCoeffs (F : MvPowerSeries τ K) (hF : HasCoeffsIn (z : Set K) F) (d : τ →₀ ℕ) :
    coeff d (liftCoeffs z F hF) = ⟨coeff d F, hF d⟩ := rfl

theorem map_liftCoeffs (F : MvPowerSeries τ K) (hF : HasCoeffsIn (z : Set K) F) :
    MvPowerSeries.map z.val.toRingHom (liftCoeffs z F hF) = F := by
  ext d; rw [coeff_map]; rfl

theorem liftCoeffs_eq_of_map_eq (F : MvPowerSeries τ K) (hF : HasCoeffsIn (z : Set K) F) (Y : MvPowerSeries τ z)
    (hY : MvPowerSeries.map z.val.toRingHom Y = F) : liftCoeffs z F hF = Y := by
  ext d
  rw [coeff_liftCoeffs]
  show coeff d F = z.val.toRingHom (coeff d Y)
  rw [← coeff_map, hY]

theorem liftCoeffs_congr {F F' : MvPowerSeries τ K} (e : F = F') (hF : HasCoeffsIn (z : Set K) F) (hF' : HasCoeffsIn (z : Set K) F') :
    liftCoeffs z F hF = liftCoeffs z F' hF' := by subst e; rfl

theorem hasCoeffsIn_C (a : K) (ha : a ∈ z) : HasCoeffsIn (z : Set K) (C a : MvPowerSeries τ K) := by
  classical
  intro d; rw [coeff_C]; split_ifs
  · exact ha
  · exact z.zero_mem

theorem hasCoeffsIn_sum {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries τ K) (hF : ∀ i ∈ s, HasCoeffsIn (z : Set K) (F i)) :
    HasCoeffsIn (z : Set K) (∑ i ∈ s, F i) := by
  intro d; rw [map_sum]; exact Subalgebra.sum_mem _ fun i hi => hF i hi d

variable [IsLocalRing z]

theorem hasUnitCoeff_iff_map_residue_ne_zero (F : MvPowerSeries τ K) (hF : HasCoeffsIn (z : Set K) F) :
    HasUnitCoeff z F ↔ MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z F hF) ≠ 0 := by
  constructor
  · rintro ⟨d, hd⟩ h0
    have h1 := congrArg (coeff d) h0
    rw [coeff_map, map_zero, coeff_liftCoeffs] at h1
    have hu : IsUnit (⟨coeff d F, hF d⟩ : z) := (isUnitIn_iff_isUnit z _).mp hd
    exact (IsLocalRing.mem_maximalIdeal _).mp ((IsLocalRing.residue_eq_zero_iff _).mp h1) hu
  · intro h
    obtain ⟨d, hd⟩ : ∃ d, coeff d (MvPowerSeries.map (IsLocalRing.residue z) (liftCoeffs z F hF)) ≠ 0 := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      exact h (by ext d; rw [hc d, map_zero])
    rw [coeff_map, coeff_liftCoeffs] at hd
    exact ⟨d, isUnitIn_of_residue_ne_zero z _ hd⟩

end
end Desingularization.SemistableReduction.BallFamilies.AddedVariables

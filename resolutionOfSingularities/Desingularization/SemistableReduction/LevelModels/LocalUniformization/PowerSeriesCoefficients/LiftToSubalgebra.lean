import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BoxExponentSums
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.DegreeZeroInRight
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PairMonomials
universe u

section
variable {L : Type u} [Field L] {σ β : Type}

theorem sum_pairMonomial_append_ne_zero {ρ : ℕ} (F G : Fin ρ → MvPowerSeries σ L) (F₀ G₀ : MvPowerSeries (σ ⊕ β) L)
    (hR : ∀ D (g : (Fin ρ →₀ ℕ) → L), (∃ α ∈ boxExponents ρ D, g α ≠ 0) → ∑ α ∈ boxExponents ρ D, C (g α) * pairMonomial D F G α ≠ 0)
    (hG : degreeZeroInRight G₀ ≠ 0) (ht : F₀ * degreeZeroInRight G₀ - G₀ * degreeZeroInRight F₀ ≠ 0) (D : ℕ) (g : (Fin (ρ + 1) →₀ ℕ) → L)
    (hg : ∃ ν ∈ boxExponents (ρ + 1) D, g ν ≠ 0) :
    ∑ ν ∈ boxExponents (ρ + 1) D, C (g ν) * pairMonomial D (Fin.append (fun i => rename Sum.inl (F i)) (fun _ : Fin 1 => F₀))
      (Fin.append (fun i => rename Sum.inl (G i)) (fun _ : Fin 1 => G₀)) ν ≠ 0 := by
  have : IsDomain (MvPowerSeries (σ ⊕ β) L) := NoZeroDivisors.to_isDomain _
  rw [sum_boxExponents_succ_pairMonomial_eq_sum_range]
  refine sum_mul_pow_mul_pow_sub_ne_zero degreeZeroInRightRingHom F₀ G₀ (degreeZeroInRight_degreeZeroInRight F₀) (degreeZeroInRight_degreeZeroInRight G₀) hG ht D
    (fun j => rename Sum.inl (∑ α ∈ boxExponents ρ D, C (g (appendExponents α (Finsupp.single 0 j))) * pairMonomial D F G α))
    (fun j => degreeZeroInRight_rename_inl _) ?_
  obtain ⟨ν, hν, hgν⟩ := hg
  obtain ⟨h1, h2⟩ := (mem_boxExponents_add_iff ν).mp hν
  refine ⟨rightExponents ν 0, (mem_boxExponents _).mp h2 0, rename_inl_ne_zero (hR D _ ⟨leftExponents ν, h1, ?_⟩)⟩
  rw [single_zero_apply_zero_fin_one, appendExponents_leftExponents_rightExponents]
  exact hgν
end

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K] (z : Subalgebra vk.integer K) {τ : Type}

def liftToSubalgebra (F : MvPowerSeries τ K) (hF : HasCoeffsIn (z : Set K) F) : MvPowerSeries τ z := fun d => ⟨coeff d F, hF d⟩

theorem coeff_liftToSubalgebra (F : MvPowerSeries τ K) (hF : HasCoeffsIn (z : Set K) F) (d : τ →₀ ℕ) :
    coeff d (liftToSubalgebra z F hF) = ⟨coeff d F, hF d⟩ := rfl

theorem map_liftToSubalgebra (F : MvPowerSeries τ K) (hF : HasCoeffsIn (z : Set K) F) :
    MvPowerSeries.map z.val.toRingHom (liftToSubalgebra z F hF) = F := by
  ext d
  rw [coeff_map]
  rfl

theorem liftToSubalgebra_unique (F : MvPowerSeries τ K) (hF : HasCoeffsIn (z : Set K) F) (Y : MvPowerSeries τ z)
    (hY : MvPowerSeries.map z.val.toRingHom Y = F) : liftToSubalgebra z F hF = Y := by
  ext d
  rw [coeff_liftToSubalgebra]
  show coeff d F = z.val.toRingHom (coeff d Y)
  rw [← coeff_map, hY]

theorem liftToSubalgebra_congr {F F' : MvPowerSeries τ K} (e : F = F') (hF : HasCoeffsIn (z : Set K) F) (hF' : HasCoeffsIn (z : Set K) F') :
    liftToSubalgebra z F hF = liftToSubalgebra z F' hF' := by
  subst e
  rfl

theorem hasCoeffsIn_C (a : K) (ha : a ∈ z) : HasCoeffsIn (z : Set K) (C a : MvPowerSeries τ K) := by
  classical
  intro d
  rw [coeff_C]
  split_ifs
  · exact ha
  · exact z.zero_mem

theorem hasCoeffsIn_sum {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries τ K) (hF : ∀ i ∈ s, HasCoeffsIn (z : Set K) (F i)) :
    HasCoeffsIn (z : Set K) (∑ i ∈ s, F i) := by
  intro d
  rw [map_sum]
  exact Subalgebra.sum_mem _ fun i hi => hF i hi d

variable [IsLocalRing z]

theorem hasUnitCoeff_iff_map_residue_ne_zero (F : MvPowerSeries τ K) (hF : HasCoeffsIn (z : Set K) F) :
    HasUnitCoeff z F ↔ MvPowerSeries.map (IsLocalRing.residue z) (liftToSubalgebra z F hF) ≠ 0 := by
  constructor
  · rintro ⟨d, hd⟩ h0
    have h1 := congrArg (coeff d) h0
    rw [coeff_map, map_zero, coeff_liftToSubalgebra] at h1
    have hu : IsUnit (⟨coeff d F, hF d⟩ : z) := (isUnitIn_iff_isUnit z _).mp hd
    exact (IsLocalRing.mem_maximalIdeal _).mp ((IsLocalRing.residue_eq_zero_iff _).mp h1) hu
  · intro h
    obtain ⟨d, hd⟩ : ∃ d, coeff d (MvPowerSeries.map (IsLocalRing.residue z) (liftToSubalgebra z F hF)) ≠ 0 := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      exact h (by ext d; rw [hc d, map_zero])
    rw [coeff_map, coeff_liftToSubalgebra] at hd
    exact ⟨d, isUnitIn_of_residue_ne_zero z _ hd⟩

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.DegreeZeroInRight

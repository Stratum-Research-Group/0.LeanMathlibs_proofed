import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GaussNormBounds
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussNorms
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable {σ : Type} {R : Subalgebra k K} {ν : K → ℝ}

lemma exists_max_coeff {F : MvPowerSeries σ K} (hN : IsNoetherianRing R) (h : IsNonarchimedeanMulSeminorm R ν) (hF : HasCoeffsIn R F) :
    ∃ d₀, ∀ d, ν (coeff d F) ≤ ν (coeff d₀ F) := by
  classical
  let c : (σ →₀ ℕ) → R := fun d => ⟨coeff d F, hF d⟩
  have hfg : (Ideal.span (Set.range c)).FG := IsNoetherian.noetherian _
  obtain ⟨s, hs, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 hfg
  have key : ∀ t : ℝ, 0 ≤ t → (∀ x ∈ s, ν (x : K) ≤ t) → ∀ d, ν (coeff d F) ≤ t := by
    intro t ht hx d
    have hd : c d ∈ Submodule.span R (s : Set R) := by
      rw [← hspan]; exact Submodule.subset_span ⟨d, rfl⟩
    change ν ((c d : R) : K) ≤ t
    suffices H : ∀ y ∈ Submodule.span R (s : Set R), ν ((y : R) : K) ≤ t from H _ hd
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx' => exact hx x hx'
    | zero => simp [h.zero, ht]
    | add x y _ _ hx1 hy1 =>
      rw [Subalgebra.coe_add]; exact (h.add _ x.2 _ y.2).trans (max_le hx1 hy1)
    | smul a x _ hx1 =>
      rw [smul_eq_mul, Subalgebra.coe_mul, h.mul _ a.2 _ x.2]
      calc ν a * ν x ≤ 1 * t := mul_le_mul (h.le_one _ a.2) hx1 (h.nonneg _) zero_le_one
        _ = t := one_mul t
  rcases s.eq_empty_or_nonempty with hE | hne
  · refine ⟨0, fun d => ?_⟩
    exact (key 0 le_rfl (by simp [hE]) d).trans (h.nonneg _)
  · obtain ⟨x₀, hx₀, hmax⟩ := s.exists_max_image (fun x : R => ν (x : K)) hne
    obtain ⟨d₀, hd₀⟩ := hs hx₀
    refine ⟨d₀, key _ (h.nonneg _) ?_⟩
    intro x hx
    have := hmax x hx
    rw [← hd₀] at this
    exact this

theorem exists_gaussNorm_eq_coeff {F : MvPowerSeries σ K} (hN : IsNoetherianRing R) (h : IsNonarchimedeanMulSeminorm R ν) (hF : HasCoeffsIn R F) :
    ∃ d, gaussNorm ν F = ν (coeff d F) := by
  obtain ⟨d₀, hd₀⟩ := exists_max_coeff hN h hF
  exact ⟨d₀, le_antisymm (gaussNorm_le_of_forall_coeff_le hd₀) (coeff_le_gaussNorm_of_forall_coeff_le hd₀ d₀)⟩

lemma exists_minimal_coeff_eq_gaussNorm (m : MonomialOrder σ) {F : MvPowerSeries σ K} (hN : IsNoetherianRing R) (h : IsNonarchimedeanMulSeminorm R ν)
    (hF : HasCoeffsIn R F) : ∃ d₀, ν (coeff d₀ F) = gaussNorm ν F ∧ ∀ d, m.toSyn d < m.toSyn d₀ → ν (coeff d F) < gaussNorm ν F := by
  obtain ⟨d, hd⟩ := exists_gaussNorm_eq_coeff hN h hF
  have hwf : WellFounded (InvImage (· < ·) m.toSyn) := InvImage.wf _ wellFounded_lt
  obtain ⟨d₀, hd₀, hmin⟩ := hwf.has_min {d | ν (coeff d F) = gaussNorm ν F} ⟨d, hd.symm⟩
  refine ⟨d₀, hd₀, fun d' hd' => lt_of_le_of_ne ((coeff_le_gaussNorm_and_le_one h hF).1 d') ?_⟩
  intro heq
  exact hmin d' heq hd'

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussNorms

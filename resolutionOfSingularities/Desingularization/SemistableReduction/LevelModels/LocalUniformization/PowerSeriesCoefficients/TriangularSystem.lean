import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PowerSeriesDeformation
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.VanishesBelowDegree

section
variable {K : Type*} [CommRing K] {σ ι : Type*}
variable (t : (σ →₀ ℕ) → Finset ι) (g : (σ →₀ ℕ) → ι → (σ →₀ ℕ)) (φ : (σ →₀ ℕ) → ι → K →+ K)
  (hg : ∀ d, ∀ i ∈ t d, (g d i).degree < d.degree)

noncomputable def triangularSolution (G : MvPowerSeries σ K) : MvPowerSeries σ K :=
  fun d => WellFounded.fix (measure Finsupp.degree).wf (C := fun _ => K)
    (fun d rec => coeff d G - ∑ i ∈ (t d).attach, φ d i (rec (g d i) (hg d i i.2))) d

theorem coeff_triangularSolution (G : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    coeff d (triangularSolution t g φ hg G) = coeff d G - ∑ i ∈ t d, φ d i (coeff (g d i) (triangularSolution t g φ hg G)) := by
  have h : ∀ e, coeff e (triangularSolution t g φ hg G) =
      WellFounded.fix (measure (Finsupp.degree : (σ →₀ ℕ) → ℕ)).wf (C := fun _ => K)
        (fun d rec => coeff d G - ∑ i ∈ (t d).attach, φ d i (rec (g d i) (hg d i i.2))) e := by
    intro e
    rw [coeff_apply]
    rfl
  rw [h, WellFounded.fix_eq, ← Finset.sum_attach (t d)]
  simp only [h]

variable (T : MvPowerSeries σ K →+ MvPowerSeries σ K)
  (hT : ∀ F d, coeff d (T F) = coeff d F + ∑ i ∈ t d, φ d i (coeff (g d i) F))
include hg hT

theorem coeff_triangularMap_mem_iff (S : AddSubgroup K) (hS : ∀ d, ∀ i ∈ t d, ∀ x ∈ S, φ d i x ∈ S) (F : MvPowerSeries σ K) :
    (∀ d, coeff d (T F) ∈ S) ↔ (∀ d, coeff d F ∈ S) := by
  constructor
  · intro h d
    induction hn : d.degree using Nat.strong_induction_on generalizing d with
    | _ n ih =>
      have e := hT F d
      have : coeff d F = coeff d (T F) - ∑ i ∈ t d, φ d i (coeff (g d i) F) := by rw [e]; ring
      rw [this]
      refine S.sub_mem (h d) (S.sum_mem fun i hi => hS d i hi _ (ih _ ?_ _ rfl))
      rw [← hn]; exact hg d i hi
  · intro h d
    rw [hT]
    exact S.add_mem (h d) (S.sum_mem fun i hi => hS d i hi _ (h _))

theorem triangularMap_injective : Function.Injective T := by
  rw [injective_iff_map_eq_zero]
  intro F hF
  ext d
  induction hn : d.degree using Nat.strong_induction_on generalizing d with
  | _ n ih =>
    have e := hT F d
    rw [hF] at e
    have hs : ∑ i ∈ t d, φ d i (coeff (g d i) F) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [ih _ (by rw [← hn]; exact hg d i hi) _ rfl]
      simp
    rw [hs] at e
    simpa using e.symm

theorem triangularMap_surjective : Function.Surjective T := by
  intro G
  refine ⟨triangularSolution t g φ hg G, ?_⟩
  ext d
  rw [hT, coeff_triangularSolution t g φ hg G d]
  ring

theorem triangularMap_bijective : Function.Bijective T := ⟨triangularMap_injective t g φ hg T hT, triangularMap_surjective t g φ hg T hT⟩
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.VanishesBelowDegree

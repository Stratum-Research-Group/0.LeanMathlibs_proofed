import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.SeparabilityCriteria
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPolynomial
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogCoordinatesWithResidueBasis
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem aeval_cons_eq_sum_finSuccEquiv {d : ℕ} (ν : K') (V : Fin d → K') (p : MvPolynomial (Fin (d + 1)) k) :
    aeval (Fin.cons ν V : Fin (d + 1) → K') p =
      ∑ n ∈ (finSuccEquiv k d p).support, aeval V ((finSuccEquiv k d p).coeff n) * ν ^ n := by
  have h : (aeval (Fin.cons ν V : Fin (d + 1) → K') : MvPolynomial (Fin (d + 1)) k →ₐ[k] K') =
      (((Polynomial.aeval ν).restrictScalars k).comp (Polynomial.mapAlgHom (aeval V))).comp
        (finSuccEquiv k d).toAlgHom := by
    ext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [finSuccEquiv_X_zero]
    · simp [finSuccEquiv_X_succ]
  rw [h]
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
    Polynomial.coe_mapAlgHom, Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_map]
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  rfl

theorem isUnitIn_map_iff (i : K →ₐ[k] K') (R₀ : Subalgebra vk.integer K) (S : Subalgebra vk.integer K') (ν : K')
    (hH1 : ∀ (s : Finset ℕ) (a : ℕ → K), (∀ n, a n ∈ R₀) →
      (IsUnitIn S (∑ n ∈ s, i (a n) * ν ^ n) ↔ ∃ n ∈ s, IsUnitIn R₀ (a n)))
    {a : K} (ha : a ∈ R₀) : IsUnitIn S (i a) ↔ IsUnitIn R₀ a := by
  have := hH1 {0} (fun _ => a) (fun _ => ha)
  simpa using this

theorem isUnitIn_aeval_cons_of_isPrimitive (i : K →ₐ[k] K') (R₀ : Subalgebra vk.integer K) (S : Subalgebra vk.integer K') (ν : K') {d : ℕ}
    (W : Fin d → K)
    (hH1 : ∀ (s : Finset ℕ) (a : ℕ → K), (∀ n, a n ∈ R₀) →
      (IsUnitIn S (∑ n ∈ s, i (a n) * ν ^ n) ↔ ∃ n ∈ s, IsUnitIn R₀ (a n)))
    (hW : IsResidueTranscendenceBasis R₀ W) (p : MvPolynomial (Fin (d + 1)) k) (hp : IsPrimitive vk p) :
    IsUnitIn S (aeval (Fin.cons ν (fun l => i (W l)) : Fin (d + 1) → K') p) := by
  have hWR : ∀ l, W l ∈ R₀ := fun l => by simpa using (hW.1 (X l) (CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.isPrimitive_X l)).1
  have hA : ∀ g : MvPolynomial (Fin d) k, (∀ m, vk (g.coeff m) ≤ 1) → aeval W g ∈ R₀ := fun g hg => by
    obtain ⟨g₀, rfl⟩ := CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.exists_map_eq_of_valuation_coeff_le_one g hg
    have : aeval W g₀ ∈ Algebra.adjoin vk.integer (Set.range W) := by
      rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨g₀, rfl⟩
    rw [CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.aeval_map_algebraMap]
    exact (Algebra.adjoin_le (by rintro _ ⟨l, rfl⟩; exact hWR l)) this
  rw [aeval_cons_eq_sum_finSuccEquiv]
  set P := finSuccEquiv k d p with hPdef
  have e : ∀ n, aeval (fun l => i (W l)) (P.coeff n) = i (aeval W (P.coeff n)) := fun n =>
    (comp_aeval_apply (f := W) i (P.coeff n)).symm
  simp only [e]
  have hcoef : ∀ n m, (P.coeff n).coeff m = p.coeff (m.cons n) := fun n m => finSuccEquiv_coeff_coeff m p n
  refine (hH1 P.support (fun n => aeval W (P.coeff n)) (fun n => hA _ (fun m => by rw [hcoef]; exact hp.1 _))).2 ?_
  obtain ⟨m0, hm0⟩ := hp.2
  have hPr : IsPrimitive vk (P.coeff (m0 0)) :=
    ⟨fun m => by rw [hcoef]; exact hp.1 _, m0.tail, by rw [hcoef, Finsupp.cons_tail]; exact hm0⟩
  have hne : P.coeff (m0 0) ≠ 0 := by
    intro h
    obtain ⟨m, hm⟩ := hPr.2
    rw [h] at hm; simp at hm
  exact ⟨m0 0, Polynomial.mem_support_iff.2 hne, hW.1 _ hPr⟩

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogCoordinatesWithResidueBasis

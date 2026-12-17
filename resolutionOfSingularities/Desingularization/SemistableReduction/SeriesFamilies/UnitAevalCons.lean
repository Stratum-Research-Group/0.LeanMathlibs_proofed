import Desingularization.SemistableReduction.SeriesFamilies.SeparableSimpleRoot
open MvPolynomial
namespace Desingularization.SemistableReduction.BallFamilies.ExistsLogCoordinatesWithResidueParameter
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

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

theorem isUnitIn_map_iff (i : K →ₐ[k] K') (R₀ : Subalgebra k K) (S : Subalgebra k K') (ν : K')
    (hH1 : ∀ (s : Finset ℕ) (a : ℕ → K), (∀ n, a n ∈ R₀) →
      (Desingularization.LogRegularModels.IsUnitIn S (∑ n ∈ s, i (a n) * ν ^ n) ↔ ∃ n ∈ s, Desingularization.LogRegularModels.IsUnitIn R₀ (a n)))
    {a : K} (ha : a ∈ R₀) : Desingularization.LogRegularModels.IsUnitIn S (i a) ↔ Desingularization.LogRegularModels.IsUnitIn R₀ a := by
  have := hH1 {0} (fun _ => a) (fun _ => ha)
  simpa using this

theorem isUnitIn_aeval_cons_of_ne_zero (i : K →ₐ[k] K') (R₀ : Subalgebra k K) (S : Subalgebra k K') (ν : K') {d : ℕ}
    (W : Fin d → K)
    (hH1 : ∀ (s : Finset ℕ) (a : ℕ → K), (∀ n, a n ∈ R₀) →
      (Desingularization.LogRegularModels.IsUnitIn S (∑ n ∈ s, i (a n) * ν ^ n) ↔ ∃ n ∈ s, Desingularization.LogRegularModels.IsUnitIn R₀ (a n)))
    (hW : Desingularization.LogRegularModels.IsResidueTranscendenceBasis R₀ W) (p : MvPolynomial (Fin (d + 1)) k) (hp : p ≠ 0) :
    Desingularization.LogRegularModels.IsUnitIn S (aeval (Fin.cons ν (fun l => i (W l)) : Fin (d + 1) → K') p) := by
  have hWR : ∀ l, W l ∈ R₀ := fun l => by simpa using (hW.1 (X l) (X_ne_zero l)).1
  have hA : ∀ g : MvPolynomial (Fin d) k, aeval W g ∈ R₀ := fun g => by
    have : aeval W g ∈ Algebra.adjoin k (Set.range W) := by
      rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨g, rfl⟩
    exact (Algebra.adjoin_le (by rintro _ ⟨l, rfl⟩; exact hWR l)) this
  rw [aeval_cons_eq_sum_finSuccEquiv]
  set P := finSuccEquiv k d p with hPdef
  have e : ∀ n, aeval (fun l => i (W l)) (P.coeff n) = i (aeval W (P.coeff n)) := fun n =>
    (comp_aeval_apply (f := W) i (P.coeff n)).symm
  simp only [e]
  refine (hH1 P.support (fun n => aeval W (P.coeff n)) (fun n => hA _)).2 ?_
  have hP : P ≠ 0 := by
    rw [hPdef]; intro h; apply hp
    exact (finSuccEquiv k d).injective (by rw [h, map_zero])
  obtain ⟨n, hn⟩ := Polynomial.support_nonempty.2 hP
  exact ⟨n, hn, hW.1 _ (Polynomial.mem_support_iff.1 hn)⟩

end
end Desingularization.SemistableReduction.BallFamilies.ExistsLogCoordinatesWithResidueParameter

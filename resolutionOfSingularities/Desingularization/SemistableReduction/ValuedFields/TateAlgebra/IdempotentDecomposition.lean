import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.RestrictedSeriesMap
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RestrictedEvaluation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation

lemma sum_comm_four_indices {α β γ δ M : Type*} [AddCommMonoid M] (s : Finset α) (t : Finset β) (s' : Finset γ)
    (t' : Finset δ) (f : α → β → γ → δ → M) :
    ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ s', ∑ d ∈ t', f a b c d =
      ∑ c ∈ s', ∑ d ∈ t', ∑ a ∈ s, ∑ b ∈ t, f a b c d := by
  calc _ = ∑ a ∈ s, ∑ c ∈ s', ∑ d ∈ t', ∑ b ∈ t, f a b c d :=
          Finset.sum_congr rfl fun a _ =>
            Finset.sum_comm.trans (Finset.sum_congr rfl fun c _ => Finset.sum_comm)
    _ = ∑ c ∈ s', ∑ a ∈ s, ∑ d ∈ t', ∑ b ∈ t, f a b c d := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_comm

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {p : ℕ} [hp : Fact p.Prime]
  {F : Type u} [NormedField F] [IsUltrametricDist F] {E : Type u} [Field E] [CharP E p]
  {ι : F →+* E} {x : σ → E} {j m : ℕ} {u : Fin j → F} {yt : Fin m → MvPolynomial σ F}

theorem exists_decomposition (hu : IsOrthogonalBasis p u) (hx : ∀ a, x a ∈ termSet p ι x u yt) {a : MvPowerSeries σ F}
    (ha : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted a) : ∃ t : (Fin j → Fin p) → (Fin m → Fin p) → MvPowerSeries σ F,
      (∀ I L, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (t I L)) ∧
      ∀ (R : Type u) [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R] [CharP R p]
        (φ : F →+* R) (w : σ → R), (∀ c, ‖φ c‖ ≤ ‖c‖) → ‖(1 : R)‖ ≤ 1 → (∀ a, ‖w a‖ ≤ 1) →
        (∀ G : MvPolynomial σ F, MvPolynomial.eval₂ ι x G = 0 → MvPolynomial.eval₂ φ w G = 0) →
        evalRing φ w a = ∑ I, ∑ L, φ (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial u I) * (∏ l, MvPolynomial.eval₂ φ w (yt l) ^ (L l : ℕ)) *
          evalRing φ w (t I L) ^ p := by
  classical
  let Q : (Fin j → Fin p) × (σ → Fin p) → MvPolynomial σ F := fun IJ =>
    MvPolynomial.C (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial u IJ.1) * ∏ a, MvPolynomial.X a ^ (IJ.2 a : ℕ)
  choose s hs using fun IJ => exists_relation (ι := ι) (x := x) (yt := yt) (fun c => hu.1 c) hx (Q IJ)
  let t : (Fin j → Fin p) → (Fin m → Fin p) → MvPowerSeries σ F := fun I' L =>
    ∑ I, ∑ J : σ → Fin p, ((s (I, J) I' L : MvPolynomial σ F) : MvPowerSeries σ F) * beta hu a I J
  have hrt : ∀ I J I' L, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (((s (I, J) I' L : MvPolynomial σ F) : MvPowerSeries σ F) *
      beta hu a I J) := fun I J I' L => isRestricted_mul (isRestricted_coe _) (isRestricted_residualSeries hu ha I J)
  refine ⟨t, fun I' L => isRestricted_sum _ _ fun I _ => isRestricted_sum _ _ fun J _ => hrt I J I' L, ?_⟩
  intro R _ _ _ _ φ w hφ h1 hw hrel
  have key : ∀ I J, φ (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial u I) * (∏ x, w x ^ (J x : ℕ)) = ∑ I', ∑ L, φ (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial u I') *
      (∏ l, MvPolynomial.eval₂ φ w (yt l) ^ (L l : ℕ)) *
        MvPolynomial.eval₂ φ w (s (I, J) I' L) ^ p := by
    intro I J
    have h := hrel _ (hs (I, J))
    rw [MvPolynomial.eval₂_sub, sub_eq_zero] at h
    simpa only [Q, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
      MvPolynomial.eval₂_prod, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X] using h
  have hev : ∀ I' L, evalRing φ w (t I' L) = ∑ I, ∑ J : σ → Fin p,
      MvPolynomial.eval₂ φ w (s (I, J) I' L) * evalRing φ w (beta hu a I J) := by
    intro I' L
    simp only [t]
    rw [evalRestricted_sum hφ h1 hw _ _ (fun I _ => isRestricted_sum _ _ fun J _ => hrt I J I' L)]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [evalRestricted_sum hφ h1 hw _ _ (fun J _ => hrt I J I' L)]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [evalRestricted_mul hφ h1 hw (isRestricted_coe _) (isRestricted_residualSeries hu ha I J), evalRestricted_coe]
  rw [evalRestricted_decompose hφ h1 hw hu ha]
  simp only [key, hev, sum_pow_char, mul_pow, Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm_four_indices]
  refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun L _ =>
    Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  ring

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RestrictedEvaluation

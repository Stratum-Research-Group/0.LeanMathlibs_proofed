import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.PointDistance
open scoped NNReal Topology
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FinitenessEstimates

lemma separation_mono {H : Type u} [Field H] {K₁ K₂ : Subfield H} (h : K₁ ≤ K₂) {x : H}
    (hx : IsSeparable K₁ x) : IsSeparable K₂ x := by
  let f : K₁ →+* K₂ := Subfield.inclusion h
  have hp : ((minpoly K₁ x).map f).Separable :=
    Polynomial.Separable.map (show (minpoly K₁ x).Separable from hx)
  refine hp.of_dvd (minpoly.dvd K₂ x ?_)
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hc : (algebraMap K₂ H).comp f = algebraMap K₁ H := RingHom.ext fun _ => rfl
  rw [hc, ← Polynomial.aeval_def]
  exact minpoly.aeval K₁ x

section
variable {p j : ℕ} {P : Type u} [NormedField P] {G : GlobalFrame p j P} {H : Type u} [NormedField H]
  {m₀ : ℕ} {M : Matrix (Fin m₀) (Fin m₀) G.E}

lemma matrix_eq_expansion {A : Type u} [Field A] (ψ : A →+* H) (S₁ S₂ : G.E →+* A) :
    M.map (ψ.comp S₂) * (M.map (ψ.comp S₁))⁻¹ = (M.map S₂ * (M.map S₁)⁻¹).map ψ := by
  have h : ∀ S : G.E →+* A, M.map (ψ.comp S) = (M.map S).map ψ := fun S => by
    rw [Matrix.map_map]; rfl
  rw [h, h, matrix_map_inv, Matrix.map_mul]

lemma dist_map_le {A : Type u} [Field A] (i φ : A →+* H) (hφ : ∀ a, ‖φ a‖ = ‖i a‖) (S₁ S₂ : G.E →+* A)
    {c : ℝ} (h : LengthLe G M (i.comp S₁) (i.comp S₂) c) : LengthLe G M (φ.comp S₁) (φ.comp S₂) c := by
  refine ⟨h.1, fun a b => ?_⟩
  have h1 := (h.2 a b).1
  have h2 := (h.2 a b).2
  rw [matrix_eq_expansion] at h1 h2 ⊢
  rw [matrix_eq_expansion]
  simp only [Matrix.map_apply] at h1 h2 ⊢
  rw [hφ, hφ]
  exact ⟨h1, h2⟩

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.FinitenessEstimates

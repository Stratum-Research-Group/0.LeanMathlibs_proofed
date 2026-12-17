import Desingularization.SemistableReduction.TaylorPolydiscs.TransitionBound
open scoped NNReal Topology
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Filter

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.TransitionBound

lemma isSeparable_of_le {H : Type u} [Field H] {K₁ K₂ : Subfield H} (h : K₁ ≤ K₂) {x : H}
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
variable {p j : ℕ} {P : Type u} [NormedField P] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P} {H : Type u} [NormedField H]
  {m₀ : ℕ} {M : Matrix (Fin m₀) (Fin m₀) G.E}

lemma map_mul_inv_map_comp {A : Type u} [Field A] (ψ : A →+* H) (S₁ S₂ : G.E →+* A) :
    M.map (ψ.comp S₂) * (M.map (ψ.comp S₁))⁻¹ = (M.map S₂ * (M.map S₁)⁻¹).map ψ := by
  have h : ∀ S : G.E →+* A, M.map (ψ.comp S) = (M.map S).map ψ := fun S => by
    rw [Matrix.map_map]; rfl
  rw [h, h, matrix_map_inv, Matrix.map_mul]

lemma transitionBound_map {A : Type u} [Field A] (i φ : A →+* H) (hφ : ∀ a, ‖φ a‖ = ‖i a‖) (S₁ S₂ : G.E →+* A)
    {c : ℝ} (h : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M (i.comp S₁) (i.comp S₂) c) : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M (φ.comp S₁) (φ.comp S₂) c := by
  refine ⟨h.1, fun a b => ?_⟩
  have h1 := (h.2 a b).1
  have h2 := (h.2 a b).2
  rw [map_mul_inv_map_comp] at h1 h2 ⊢
  rw [map_mul_inv_map_comp]
  simp only [Matrix.map_apply] at h1 h2 ⊢
  rw [hφ, hφ]
  exact ⟨h1, h2⟩

end

end Desingularization.SemistableReduction.UniversalPolydiscs.TransitionBound

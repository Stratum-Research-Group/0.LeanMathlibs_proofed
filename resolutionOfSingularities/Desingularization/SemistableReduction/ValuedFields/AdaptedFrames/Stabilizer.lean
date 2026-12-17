import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.IntermediateFieldEmbedding
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.AutomorphismNormalization
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

def zeroLocus (a : Automorphisms j P) : Prop := ∀ m, constantCoeff (a.1 m) = 0

lemma const_comp_automorphism (b : Automorphisms j P) (hb : zeroLocus b) {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded f) :
    constantCoeff (comparison b.1 f) = constantCoeff f := by
  obtain ⟨ρ, h0, h1, ha⟩ := isAdmissible_of_isAutomorphism b.2
  rw [const_comp ha h0 h1 hf]
  have e : (fun m => constantCoeff (b.1 m)) = fun _ => (0 : P) := funext hb
  rw [e]
  exact evalAt_zero f

lemma stabilizer_mul {a b : Automorphisms j P} (ha : zeroLocus a) (hb : zeroLocus b) : zeroLocus (a * b) := fun m => by
  rw [mul_val, const_comp_automorphism b hb (a.2.1 m).1.isBounded, ha]

lemma stabilizer_inv {a : Automorphisms j P} (ha : zeroLocus a) : zeroLocus a⁻¹ := fun m => by
  have := congrArg (fun b : Automorphisms j P => constantCoeff (b.1 m)) (inv_mul_cancel a)
  simp only [mul_val, one_val, constantCoeff_X] at this
  rwa [const_comp_automorphism a ha ((a⁻¹).2.1 m).1.isBounded] at this

lemma stabilizer_inducedMap (g : P ≃+* P) (hg : ∀ x, ‖g x‖ = ‖x‖) {a : Automorphisms j P} (ha : zeroLocus a) : zeroLocus (inducedHom g hg a) :=
  fun m => by
    rw [inducedMap_val, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      ha, map_zero]

lemma conj_eq_self (g : P ≃+* P) (hg : ∀ x, ‖g x‖ = ‖x‖) (hg' : ∀ x, ‖g.symm x‖ = ‖x‖)
    (W Sg T D1 : Automorphisms j P) (r2 : T * (inducedHom g hg W⁻¹ * Sg * W) = 1) :
    inducedHom g.symm hg' (Sg * (W * D1 * W⁻¹) * Sg⁻¹) * W = W * inducedHom g.symm hg' (T⁻¹ * D1 * T) := by
  have hx : inducedHom g hg W⁻¹ * Sg * W = T⁻¹ := eq_inv_of_mul_eq_one_right r2
  have hT : T = (inducedHom g hg W⁻¹ * Sg * W)⁻¹ := by rw [hx, inv_inv]
  rw [hT]
  simp only [mul_inv_rev, inv_inv, map_mul, map_inv, inducedMap_symm]
  group

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.AutomorphismNormalization

import Desingularization.LogResolution.OrthonormalFrames.BoundedSeriesSubalgebra
open scoped NNReal
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.DeckTransformations.BoundedSeriesSubalgebra
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [IsAlgClosed Q] {σ : Type} [LinearOrder σ]
  [Finite σ] {Kj : Subfield Q} (KKj : Subfield Q) (ζ : {f : MvPowerSeries σ Kj // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} → KKj)
  (hadd : ∀ f g h, h.1 = f.1 + g.1 → ζ h = ζ f + ζ g)
  (hmul : ∀ f g h, h.1 = f.1 * g.1 → ζ h = ζ f * ζ g)
  (hC : ∀ (c : Kj) f, f.1 = C c → (ζ f : Q) = c)

include hadd hmul hC in
theorem one_le_norm_eval_div_boundedSeriesAlgHom (hiso : ∀ f, ‖ζ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm f.1) (F : Polynomial Kj) (hm : F.Monic)
    (hroot : ∀ z ∈ (F.map Kj.subtype).roots, ∀ c ∈ Kj, 1 ≤ ‖z - c‖) (a b : boundedSeriesSubalgebra (σ := σ) Kj)
    (hb : ‖boundedSeriesAlgHom KKj ζ hadd hmul hC b‖ = 1) :
    1 ≤ ‖(F.map Kj.subtype).eval (boundedSeriesAlgHom KKj ζ hadd hmul hC a / boundedSeriesAlgHom KKj ζ hadd hmul hC b)‖ := by
  set z := boundedSeriesAlgHom KKj ζ hadd hmul hC
  set Fq := F.map Kj.subtype
  set d := F.natDegree
  have hd : Fq.natDegree = d := Polynomial.natDegree_map _
  have hb0 : z b ≠ 0 := by
    intro h
    rw [h, norm_zero] at hb
    exact zero_ne_one hb
  set H : boundedSeriesSubalgebra (σ := σ) Kj := MvPolynomial.aeval ![a, b] (F.homogenize d)
  have e1 : z H = Fq.eval (z a / z b) * (z b) ^ d := by
    have h1 : z H = MvPolynomial.aeval ![z a, z b] (F.homogenize d) := by
      have := MvPolynomial.comp_aeval_apply (R := Kj) z (f := ![a, b]) (F.homogenize d)
      show z (MvPolynomial.aeval ![a, b] (F.homogenize d)) = _
      have hx : (fun i => z (![a, b] i)) = ![z a, z b] := by
        funext i
        fin_cases i <;> rfl
      rw [this, hx]
    rw [h1, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map, ← Polynomial.homogenize_map]
    have := Polynomial.eval_homogenize (p := F.map (algebraMap Kj Q)) (n := d)
      (by rw [Polynomial.natDegree_map]) ![z a, z b] (by simpa using hb0)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rw [this]
    simp only [Fq, Polynomial.eval_map]
    rfl
  have e2 : ‖z H‖ = Desingularization.NonarchimedeanAnalysis.supNorm (H : MvPowerSeries σ Kj) := by
    rw [boundedSeriesAlgHom_apply]
    exact hiso _
  have e3 : (MvPowerSeries.map Kj.subtype (H : MvPowerSeries σ Kj)) =
      (Fq.roots.map fun w => MvPowerSeries.map Kj.subtype a.1 -
        MvPowerSeries.C w * MvPowerSeries.map Kj.subtype b.1).prod := by
    rw [coe_aeval_boundedSeriesSubalgebra]
    have : (fun i => ((![a, b] i : boundedSeriesSubalgebra (σ := σ) Kj) : MvPowerSeries σ Kj)) = ![a.1, b.1] := by
      funext i
      fin_cases i <;> rfl
    rw [this, map_subtype_aeval_homogenize, ← hd, aeval_homogenize_eq_prod_roots Fq (hm.map _)]
  have hbs : Desingularization.NonarchimedeanAnalysis.supNorm (MvPowerSeries.map Kj.subtype b.1) = 1 := by
    rw [supNorm_map_subtype, ← hiso ⟨b.1, b.2⟩]
    exact hb
  have e4 := (hasBoundedCoeffs_and_one_le_supNorm_prod _ _ (hasBoundedCoeffs_map_subtype a.2) (hasBoundedCoeffs_map_subtype b.2) hbs Fq.roots fun w hw => by
    exact supNorm_map_le_supNorm_sub_C_mul w (hroot w hw) a.1 b.1 a.2 b.2).2
  rw [← e3, supNorm_map_subtype, ← e2, e1, norm_mul, norm_pow, hb, one_pow, mul_one] at e4
  exact e4

include hadd hmul hC in
theorem one_le_norm_eval_of_forall_root_far (hiso : ∀ f, ‖ζ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm f.1) (hfull : ∀ r : ℝ, 0 < r → ∃ c ∈ Kj, ‖c‖ = r)
    (hdense : ∀ (x : KKj) (e : ℝ), 0 < e → ∃ f g, ‖x - ζ f / ζ g‖ < e)
    (F : Polynomial Kj) (hm : F.Monic) (hF : ∀ i, ‖F.coeff i‖ ≤ 1)
    (hroot : ∀ z ∈ (F.map Kj.subtype).roots, ∀ c ∈ Kj, 1 ≤ ‖z - c‖) (y : Q) (hy : y ∈ KKj)
    (hy1 : ‖y‖ ≤ 1) : 1 ≤ ‖(F.map Kj.subtype).eval y‖ := by
  set z := boundedSeriesAlgHom KKj ζ hadd hmul hC
  obtain ⟨f, g, hfg⟩ := hdense ⟨y, hy⟩ 1 one_pos
  have hfg' : ‖y - (ζ f : Q) / ζ g‖ < 1 := by simpa using hfg
  have key : ∃ a b : boundedSeriesSubalgebra (σ := σ) Kj, ‖y - z a / z b‖ < 1 ∧ ‖z b‖ = 1 := by
    by_cases hg : (ζ g : Q) = 0
    · refine ⟨0, 1, ?_, by simp⟩
      simpa [hg] using hfg'
    obtain ⟨c, hcK, hc⟩ := hfull ‖(ζ g : Q)‖⁻¹ (by positivity)
    have hc0 : c ≠ 0 := by
      intro h
      rw [h, norm_zero] at hc
      exact (inv_ne_zero (norm_ne_zero_iff.2 hg)) hc.symm
    refine ⟨algebraMap Kj _ ⟨c, hcK⟩ * ⟨f.1, f.2⟩, algebraMap Kj _ ⟨c, hcK⟩ * ⟨g.1, g.2⟩, ?_, ?_⟩
    · rw [map_mul, map_mul, AlgHom.commutes, boundedSeriesAlgHom_apply, boundedSeriesAlgHom_apply]
      have : (algebraMap Kj Q ⟨c, hcK⟩) = c := rfl
      rw [this, mul_div_mul_left _ _ hc0]
      exact hfg'
    · rw [map_mul, AlgHom.commutes, boundedSeriesAlgHom_apply, norm_mul]
      have : (algebraMap Kj Q ⟨c, hcK⟩) = c := rfl
      rw [this, hc]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hg)
  obtain ⟨a, b, hab, hb⟩ := key
  have hw : ‖z a / z b‖ ≤ 1 := by
    have : z a / z b = y - (y - z a / z b) := by ring
    rw [this]
    exact norm_sub_le_of_norm_le hy1 hab.le
  have h1 := one_le_norm_eval_div_boundedSeriesAlgHom KKj ζ hadd hmul hC hiso F hm hroot a b hb
  have hFq : ∀ i, ‖(F.map Kj.subtype).coeff i‖ ≤ 1 := fun i => by
    rw [Polynomial.coeff_map]
    exact hF i
  have h2 := norm_eval_sub_eval_le _ hFq hy1 hw
  by_contra hlt
  push_neg at hlt
  have : (F.map Kj.subtype).eval (z a / z b) =
      (F.map Kj.subtype).eval y - ((F.map Kj.subtype).eval y - (F.map Kj.subtype).eval (z a / z b)) := by
    ring
  rw [this] at h1
  exact absurd h1 (not_le.2 (by
    rw [sub_eq_add_neg]
    exact norm_add_lt_of_norm_lt hlt (by rw [norm_neg]; exact lt_of_le_of_lt h2 hab)))

end
end Desingularization.LogResolution.DeckTransformations.BoundedSeriesSubalgebra

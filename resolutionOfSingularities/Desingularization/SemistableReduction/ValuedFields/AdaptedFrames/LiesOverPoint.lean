import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.FiberSums
open scoped NNReal Topology
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.QuotientPointTruncation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : ExtensionKind}

theorem lift_rel (Y : ChartDatum p η t j hj κ)
    (hT1 : ∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h)
    (hT2 : ∀ h : Y.S.M, η h ∈ Y.KKj)
    (hT3 : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → SupportedIn {m : Fin n | (m : ℕ) < j} (Y.tayj x))
    {r : ℕ} (C : Fin r → P) (h : Fin r → Y.S.M) (hC : ∀ s, C s ∈ Y.Kj)
    (h0 : ∑ s, C s * η (h s) = 0) : ∑ s, C s • Y.Hj.ex (h s) = 0 := by
  set xc : Fin r → Y.KKj := fun s => ⟨C s, Y.Kj_le (hC s)⟩
  set xe : Fin r → Y.KKj := fun s => ⟨η (h s), hT2 (h s)⟩
  have w0 : (∑ s, xc s * xe s : Y.KKj) = 0 := Subtype.ext (by push_cast; exact h0)
  have e1 : ∑ s, Y.tayj (xc s) * Y.S.Φ (h s) = 0 := by
    have := congrArg Y.tayj w0
    rw [map_sum, map_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, hT1 (h s) (xe s) rfl]
  have e2 : ∑ s, C s • Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (Y.S.Φ (h s)) = 0 := by
    have := congrArg (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j)) e1
    have hz : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (0 : series n P) = 0 := by ext I; rfl
    rw [hz] at this
    rw [← this]
    ext I
    rw [map_sum, coeff_fiber, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← coeff_fiber, fiber_mul_varsIn (hT3 (xc s) (hC s)), Y.tayj_c, map_smul]
  obtain ⟨e, Ψ, ⟨cc, hcc, hcc0, hccΨ⟩, hΨ⟩ := Y.Hj_over
  have e3 : ∑ s, C s • Ψ (h s) = 0 := by
    ext I
    rw [map_sum, map_zero]
    have := congrArg (coeff (Finsupp.mapDomain e I)) e2
    rw [map_sum, map_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, map_smul, hΨ]
  have hGb : IsBounded (∑ s, C s • Y.Hj.ex (h s)) :=
    hasBoundedCoeffs_sum _ _ fun s _ => hasBoundedCoeffs_smul _ (exists_bound Y (h s))
  have e4 : subst cc (∑ s, C s • Y.Hj.ex (h s)) = 0 := by
    rw [subst_sum_smul hcc0]; simp_rw [hccΨ]; exact e3
  refine eq_zero_of_supNorm_eq_zero hGb ?_
  rw [← supNorm_subst_automorphism hcc hcc0 hGb, e4, supNorm_zero]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : ExtensionKind}

theorem lies_over_point (Y : ChartDatum p η t j hj κ) {z : Fin (n - j) → P} (hz : ∀ l, ‖z l‖ < 1) :
    ∃ b₀ : Fin n → P, (∀ m, ‖b₀ m‖ < 1) ∧ (∀ m : Fin j, b₀ (Fin.castLE hj m) = 0) ∧
      ∀ h, evalAt z (Y.Hj.ex h) = evalAt b₀ (Y.S.Φ h) := by
  have := completeSpace_of_inverseLimit Y
  obtain ⟨e, Ψ, ⟨cc, hcc, hcc0, hccΨ⟩, hΨ⟩ := Y.Hj_over
  obtain ⟨G, hG, hG1, -⟩ := Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedSeriesAlgebra.inverse_mem_integers cc (integral_of_isAutomorphism hcc hcc0) (det_linearPart_of_isAutomorphism hcc)
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_radius hz
  have hGint : ∀ l, IntegralSet (G l) := fun l I => hG.1 l I
  set z' : Fin (n - j) → P := fun l => evalAt z (G l) with hz'def
  have hz' : ∀ l, ‖z' l‖ < 1 := fun l =>
    lt_of_le_of_lt (norm_eval_le_of_isConstant (hG.2 l) (hGint l) hρ0 hρ1.le hρ) hρ1
  have hccint : ∀ l, IntegralSet (cc l) := fun l I => (hcc.1 l).1 I
  have hzz : (fun l => evalAt z' (cc l)) = z := by
    funext l
    rw [hz'def, ← eval_subst hG.2 hGint hz ((hcc.1 l).1.isBounded),
      ← subst_X (R := P) (hasSubst_of_constantCoeff_zero hcc0) l, hG1, eval_X]
  have hg : Function.Injective (Subtype.val ∘ e : Fin (n - j) → Fin n) :=
    Subtype.val_injective.comp e.injective
  refine ⟨Function.extend (Subtype.val ∘ e) z' 0, fun m => ?_, fun m => ?_, fun h => ?_⟩
  · by_cases hm : ∃ x, (Subtype.val ∘ e) x = m
    · obtain ⟨x, rfl⟩ := hm; rw [hg.extend_apply]; exact hz' x
    · rw [Function.extend_apply' _ _ _ hm]; simp
  · rw [Function.extend_apply']
    · rfl
    · rintro ⟨x, hx⟩
      have h1 := (e x).2
      have h2 : ((Subtype.val ∘ e) x : ℕ) = (Fin.castLE hj m : ℕ) := by rw [hx]
      simp at h2; omega
  · rw [eval_extend hg, ← hzz, ← eval_subst hcc0 hccint hz' (exists_bound Y h), hccΨ]
    congr 1
    ext I
    rw [hΨ, coeff_fiber, ← Finsupp.mapDomain_comp]
    rfl

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.QuotientPointTruncation

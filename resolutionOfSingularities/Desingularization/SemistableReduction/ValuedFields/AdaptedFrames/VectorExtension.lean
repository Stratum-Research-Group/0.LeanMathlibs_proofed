import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.PointEvaluation
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckMapConstruction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {P : Type u} [NormedField P] {n j : ℕ}

def valuationExtension (v : valuationVector n j → P) : Fin n → P := fun i => if h : j ≤ (i : ℕ) then v ⟨i, h⟩ else 0

lemma vectorExtension_castLE (hj : j ≤ n) (v : valuationVector n j → P) (m : Fin j) : valuationExtension v (Fin.castLE hj m) = 0 := by
  simp only [valuationExtension, Fin.castLE, Fin.val_mk]
  rw [dif_neg (not_le.2 m.2)]

lemma eval_vectorExtension (v : valuationVector n j → P) (f : series n P) : evalAt (valuationExtension v) f = evalAt v (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) f) := by
  have h1 : valuationExtension v ∘ Subtype.val = v := funext fun i => by simp [valuationExtension, i.2]
  rw [eval_extend Subtype.val_injective _ (fun i hi => ?_) f, h1]
  · rfl
  · unfold valuationExtension
    rw [dif_neg]
    intro h
    exact hi ⟨⟨i, h⟩, rfl⟩

lemma norm_vectorExtension_lt {v : valuationVector n j → P} (hv : ∀ i, ‖v i‖ < 1) (i : Fin n) : ‖valuationExtension v i‖ < 1 := by
  unfold valuationExtension
  split_ifs
  · exact hv _
  · simp

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}
  {B₀ : IntermediateField k K}

lemma hull_fiber (S : ChartPredatum p η t j) (H : NormalHull η S.M B₀ (n - j)) (e : Fin (n - j) ≃ valuationVector n j)
    (Ψ : S.M →ₐ[k] series (n - j) P) (hO : LiesOver H Ψ)
    (hΨ : ∀ h I, coeff I (Ψ h) = coeff (Finsupp.mapDomain e I) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (S.Φ h)))
    {ζ₀ : Fin (n - j) → P} (hζ₀ : ∀ l, ‖ζ₀ l‖ < 1) :
    ∃ v : valuationVector n j → P, (∀ i, ‖v i‖ < 1) ∧ ∀ h, evalAt ζ₀ (H.ex h) = evalAt (valuationExtension v) (S.Φ h) := by
  obtain ⟨cv, hcA, hc0, hcex⟩ := hO
  have hs := BoundedSeriesAlgebra.isAutomorphism_integralSubst hcA hc0
  obtain ⟨G, hG, h1, -⟩ := BoundedSeriesAlgebra.inverse_mem_integers cv hs.1 hs.2
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_radius hζ₀
  have hGA : IsAdmissible ρ G := fun m => ⟨hG.1 m, by rw [hG.2 m, norm_zero]; exact hρ0⟩
  have hcvA : IsAdmissible ρ cv := fun m => ⟨(hcA.1 m).1, by rw [hc0 m, norm_zero]; exact hρ0⟩
  set w : Fin (n - j) → P := fun l => evalAt ζ₀ (G l) with hw
  have hwρ : ∀ l, ‖w l‖ ≤ ρ := norm_evalAt_le hGA hρ0 hρ1.le hρ
  have hcw : ∀ l, evalAt w (cv l) = ζ₀ l := fun l => by
    have e1 := evalAt_comp hGA hρ0 hρ1 hρ (hcA.1 l).1.isBounded
    rw [comp_eq_subst hG.2] at e1
    have : subst G (cv l) = X l := by
      have := h1 (X l)
      rwa [MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero hc0)] at this
    rw [this, eval_X] at e1
    exact e1.symm
  refine ⟨w ∘ e.symm, fun i => (hwρ _).trans_lt hρ1, fun h => ?_⟩
  rw [eval_vectorExtension]
  rw [eval_extend e.injective (w ∘ e.symm) (fun i hi => absurd ⟨e.symm i, by simp⟩ hi)]
  have hser : (show MvPowerSeries (Fin (n - j)) P from
      fun J => coeff (Finsupp.mapDomain e J) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (S.Φ h))) = Ψ h := by
    ext I
    exact (hΨ h I).symm
  rw [hser, Function.comp_assoc, e.symm_comp_self, Function.comp_id, ← hcex h,
    ← comp_eq_subst hc0, evalAt_comp hcvA hρ0 hρ1 hwρ (isBounded_of_restrict (H.restr h))]
  congr 1
  funext l
  exact (hcw l).symm

theorem separated_of_close (hbig : LargeAction k P) (S : ChartPredatum p η t j) (hj : j ≤ n) (hP : polynomialHom S hj)
    (H : NormalHull η S.M B₀ (n - j)) (e : Fin (n - j) ≃ valuationVector n j)
    (Ψ : S.M →ₐ[k] series (n - j) P) (hO : LiesOver H Ψ)
    (hΨ : ∀ h I, coeff I (Ψ h) = coeff (Finsupp.mapDomain e I) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (S.Φ h)))
    {a' a'' : Fin j → P} (ha' : IsInDomain a') (ha'' : IsInDomain a'') {ζ' ζ'' : Fin (n - j) → P}
    (hζ' : ∀ l, ‖ζ' l‖ ≤ 1) (hζ'' : ∀ l, ‖ζ'' l‖ ≤ 1)
    (hQ' : ∀ h, evalAt (polynomialExtension hj a') (S.Φ h) = evalAt ζ' (H.ex h))
    (hQ'' : ∀ h, evalAt (polynomialExtension hj a'') (S.Φ h) = evalAt ζ'' (H.ex h))
    (hclose : ∀ l, ‖ζ'' l - ζ' l‖ < 1) : a' = a'' := by
  let Q'' := pointHom S (polynomialExtension hj a'') (norm_extension_lt hj ha'')
  obtain ⟨g, hgG, hg, ζ₀, hζ₀, hg0⟩ :=
    restriction_succ hbig H hζ' hζ'' hclose Q'' (fun h => by rw [pointEvalHom_apply, hQ''])
  obtain ⟨v, hv, hvΦ⟩ := hull_fiber S H e Ψ hO hΨ hζ₀
  have hga : ∀ h : S.M, g (η h) = evalAt (polynomialExtension hj a') (S.Φ h) := fun h => by rw [hg, hQ']
  obtain ⟨-, hiff⟩ := hP.1 g (polynomialExtension hj a') (mem_subgroup_equiv hgG) (norm_extension_lt hj ha') hga
  have hb : ∀ h : S.M, g (evalAt (0 : Fin n → P) (S.Φ h)) = evalAt (polynomialExtension hj a') (S.Φ h) :=
    fun h => by
      rw [eval_zero_point, S.vc.const h]
      exact hga h
  have hc : ∀ h : S.M, g (evalAt (valuationExtension v) (S.Φ h)) = evalAt (polynomialExtension hj a'') (S.Φ h) := fun h => by
    rw [← hvΦ, ← hg0, AlgEquiv.apply_symm_apply, pointEvalHom_apply]
  have := (hiff 0 (polynomialExtension hj a') (valuationExtension v) (polynomialExtension hj a'') (fun _ => by simp)
    (norm_extension_lt hj ha') (norm_vectorExtension_lt hv) (norm_extension_lt hj ha'') hb hc).1.1
    (fun m => by rw [vectorExtension_castLE hj]; rfl)
  funext m
  have := this m
  rwa [extension_castLE, extension_castLE] at this

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckMapConstruction

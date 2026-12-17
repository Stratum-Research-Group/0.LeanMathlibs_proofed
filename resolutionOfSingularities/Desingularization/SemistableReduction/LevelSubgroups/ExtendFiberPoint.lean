import Desingularization.SemistableReduction.LevelSubgroups.EvaluationMonoidHom
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.DeckConstruction
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section
variable {P : Type u} [NormedField P] {n j : ℕ}

def extendFiberPoint (v : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → P) : Fin n → P := fun i => if h : j ≤ (i : ℕ) then v ⟨i, h⟩ else 0

lemma extendFiberPoint_castLE (hj : j ≤ n) (v : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → P) (m : Fin j) : extendFiberPoint v (Fin.castLE hj m) = 0 := by
  simp only [extendFiberPoint, Fin.castLE, Fin.val_mk]
  rw [dif_neg (not_le.2 m.2)]

lemma evalTsum_extendFiberPoint (v : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) : Desingularization.NonarchimedeanAnalysis.evalTsum (extendFiberPoint v) f = Desingularization.NonarchimedeanAnalysis.evalTsum v (restrictToFrameVariables (j := j) f) := by
  have h1 : extendFiberPoint v ∘ Subtype.val = v := funext fun i => by simp [extendFiberPoint, i.2]
  rw [Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.evalTsum_eq_evalTsum_comp_of_injective Subtype.val_injective _ (fun i hi => ?_) f, h1]
  · rfl
  · unfold extendFiberPoint; rw [dif_neg]; intro h; exact hi ⟨⟨i, h⟩, rfl⟩

lemma norm_extendFiberPoint_lt_one {v : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → P} (hv : ∀ i, ‖v i‖ < 1) (i : Fin n) : ‖extendFiberPoint v i‖ < 1 := by
  unfold extendFiberPoint; split_ifs
  · exact hv _
  · simp

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}
  {B₀ : IntermediateField k K}

lemma exists_fiberPoint_of_mem_residuePolydisc (S : PowerSeriesModel p η t j) (H : PolydiscHull η S.M B₀ (n - j)) (e : Fin (n - j) ≃ Desingularization.NonarchimedeanAnalysis.FrameIndex n j)
    (Ψ : S.M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P) (hO : HasResiduePolydisc H Ψ)
    (hΨ : ∀ h I, coeff I (Ψ h) = coeff (Finsupp.mapDomain e I) (restrictToFrameVariables (j := j) (S.Φ h)))
    {ζ₀ : Fin (n - j) → P} (hζ₀ : ∀ l, ‖ζ₀ l‖ < 1) :
    ∃ v : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → P, (∀ i, ‖v i‖ < 1) ∧ ∀ h, Desingularization.NonarchimedeanAnalysis.evalTsum ζ₀ (H.ex h) = Desingularization.NonarchimedeanAnalysis.evalTsum (extendFiberPoint v) (S.Φ h) := by
  obtain ⟨cv, hcA, hc0, hcex⟩ := hO
  have hs := Desingularization.PolydiscAutomorphisms.SubstitutionInverse.isIntegralZeroConst_of_isPolydiscAutomorphism hcA hc0
  obtain ⟨G, hG, h1, -⟩ := Desingularization.PolydiscAutomorphisms.SubstitutionInverse.exists_integral_subst_inverse_of_norm_det_eq_one cv hs.1 hs.2
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hζ₀
  have hGA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ G := fun m => ⟨hG.1 m, by rw [hG.2 m, norm_zero]; exact hρ0⟩
  have hcvA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ cv := fun m => ⟨(hcA.1 m).1, by rw [hc0 m, norm_zero]; exact hρ0⟩
  set w : Fin (n - j) → P := fun l => Desingularization.NonarchimedeanAnalysis.evalTsum ζ₀ (G l) with hw
  have hwρ : ∀ l, ‖w l‖ ≤ ρ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_apply_le hGA hρ0 hρ1.le hρ
  have hcw : ∀ l, Desingularization.NonarchimedeanAnalysis.evalTsum w (cv l) = ζ₀ l := fun l => by
    have e1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hGA hρ0 hρ1 hρ (hcA.1 l).1.hasBoundedCoeffs
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hG.2] at e1
    have : subst G (cv l) = X l := by
      have := h1 (X l)
      rwa [MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero hc0)] at this
    rw [this, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X] at e1
    exact e1.symm
  refine ⟨w ∘ e.symm, fun i => (hwρ _).trans_lt hρ1, fun h => ?_⟩
  rw [evalTsum_extendFiberPoint]
  rw [Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.evalTsum_eq_evalTsum_comp_of_injective e.injective (w ∘ e.symm) (fun i hi => absurd ⟨e.symm i, by simp⟩ hi)]
  have hser : (show MvPowerSeries (Fin (n - j)) P from
      fun J => coeff (Finsupp.mapDomain e J) (restrictToFrameVariables (j := j) (S.Φ h))) = Ψ h := by
    ext I; exact (hΨ h I).symm
  rw [hser, Function.comp_assoc, e.symm_comp_self, Function.comp_id, ← hcex h,
    ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hc0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hcvA hρ0 hρ1 hwρ (Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.hasBoundedCoeffs_of_isRestricted (H.restr h))]
  congr 1
  funext l
  exact (hcw l).symm

theorem eq_of_hullPoints_norm_sub_lt_one (hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (S : PowerSeriesModel p η t j) (hj : j ≤ n) (hP : IsFiberPreservingUnderIsometries S hj)
    (H : PolydiscHull η S.M B₀ (n - j)) (e : Fin (n - j) ≃ Desingularization.NonarchimedeanAnalysis.FrameIndex n j)
    (Ψ : S.M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P) (hO : HasResiduePolydisc H Ψ)
    (hΨ : ∀ h I, coeff I (Ψ h) = coeff (Finsupp.mapDomain e I) (restrictToFrameVariables (j := j) (S.Φ h)))
    {a' a'' : Fin j → P} (ha' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a') (ha'' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a'') {ζ' ζ'' : Fin (n - j) → P}
    (hζ' : ∀ l, ‖ζ' l‖ ≤ 1) (hζ'' : ∀ l, ‖ζ'' l‖ ≤ 1)
    (hQ' : ∀ h, Desingularization.NonarchimedeanAnalysis.evalTsum (extendBasePoint hj a') (S.Φ h) = Desingularization.NonarchimedeanAnalysis.evalTsum ζ' (H.ex h))
    (hQ'' : ∀ h, Desingularization.NonarchimedeanAnalysis.evalTsum (extendBasePoint hj a'') (S.Φ h) = Desingularization.NonarchimedeanAnalysis.evalTsum ζ'' (H.ex h))
    (hclose : ∀ l, ‖ζ'' l - ζ' l‖ < 1) : a' = a'' := by
  let Q'' := evalMonoidHom S (extendBasePoint hj a'') (norm_extendBasePoint_lt_one hj ha'')
  obtain ⟨g, hgG, hg, ζ₀, hζ₀, hg0⟩ :=
    exists_isometry_mem_openPolydisc_of_close hbig H hζ' hζ'' hclose Q'' (fun h => by rw [evalMonoidHom_apply, hQ''])
  obtain ⟨v, hv, hvΦ⟩ := exists_fiberPoint_of_mem_residuePolydisc S H e Ψ hO hΨ hζ₀
  have hga : ∀ h : S.M, g (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum (extendBasePoint hj a') (S.Φ h) := fun h => by rw [hg, hQ']
  obtain ⟨-, hiff⟩ := hP.1 g (extendBasePoint hj a') (norm_apply_of_mem_group hgG) (norm_extendBasePoint_lt_one hj ha') hga
  have hb : ∀ h : S.M, g (Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin n → P) (S.Φ h)) = Desingularization.NonarchimedeanAnalysis.evalTsum (extendBasePoint hj a') (S.Φ h) := fun h => by
    rw [Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.evalTsum_zero, S.vc.const h]; exact hga h
  have hc : ∀ h : S.M, g (Desingularization.NonarchimedeanAnalysis.evalTsum (extendFiberPoint v) (S.Φ h)) = Desingularization.NonarchimedeanAnalysis.evalTsum (extendBasePoint hj a'') (S.Φ h) := fun h => by
    rw [← hvΦ, ← hg0, AlgEquiv.apply_symm_apply, evalMonoidHom_apply]
  have := (hiff 0 (extendBasePoint hj a') (extendFiberPoint v) (extendBasePoint hj a'') (fun _ => by simp)
    (norm_extendBasePoint_lt_one hj ha') (norm_extendFiberPoint_lt_one hv) (norm_extendBasePoint_lt_one hj ha'') hb hc).1.1
    (fun m => by rw [extendFiberPoint_castLE hj]; rfl)
  funext m
  have := this m
  rwa [extendBasePoint_castLE, extendBasePoint_castLE] at this

end
end Desingularization.SemistableReduction.AnalyticFrames.DeckConstruction

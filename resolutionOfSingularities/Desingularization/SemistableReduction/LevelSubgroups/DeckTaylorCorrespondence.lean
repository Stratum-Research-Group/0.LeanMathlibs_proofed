import Desingularization.SemistableReduction.LevelSubgroups.DeckTaylorShift
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.AdmissibleAutomorphismAction
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma eval_zero_eq_constantCoeff (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → P) f = constantCoeff f := by
  classical
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, tsum_eq_single 0]
  · simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval]
  · intro I hI
    obtain ⟨m, hm⟩ : ∃ m, I m ≠ 0 := by
      by_contra hc; push_neg at hc; exact hI (Finsupp.ext hc)
    have : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (0 : Fin j → P) I = 0 := by
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod]
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hm) (by simp [hm])
    rw [this, mul_zero]

lemma det_ne_zero_of_constantCoeff_jacobian_ne_zero {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β) ≠ 0) :
    (Matrix.of fun a b => coeff (Finsupp.single b 1) (β a)).det ≠ 0 := by
  have e : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β) = (Matrix.of fun a b => coeff (Finsupp.single b 1) (β a)).det := by
    rw [Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian, RingHom.map_det]
    congr 1; ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv]
    simp
  rwa [← e]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  {hj : j ≤ n} {Y : LevelData p η t j hj .top} {U : FrameSetting k p η j}

lemma embedding_base_mem_levelField (m : Fin j) : η (t (Fin.castLE hj m)) ∈ Y.Kj := by
  set h₀ : Y.S₀.M := ⟨t (Fin.castLE hj m), Y.S₀.base_mem ⟨Fin.castLE hj m, m.2⟩⟩
  have honly : Desingularization.NonarchimedeanAnalysis.VarsSubset {m' : Fin n | (m' : ℕ) < j} (Y.S₀.Φ h₀) := Y.S₀.base ⟨Fin.castLE hj m, m.2⟩
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Y.S₀.Φ h₀) := ⟨_, fun I => Y.S₀.vc.contr h₀ I⟩
  set fF : Y.O := ⟨Y.S₀.Φ h₀, (Y.O_eq _).2 hb⟩
  have := seriesEvaluation_mem_levelField Y (frameCoeff hj (Y.S₀.Φ h₀) 0) fF (extendVars_fiberCoeff_zero hj honly).symm
  rwa [Y.ξ_L h₀ fF rfl] at this

variable (hSt : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x))
  (hT1 : ∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h)

include hSt hT1 in
theorem eq_deckTaylorShift (hU : UniversalPolydiscs.TaylorMapUniquenessDisplacement.{u} p) (hK : Y.Kj = U.K')
    (hjac : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap Y.S hj)) ≠ 0) {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ)
    {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (hi : IsInducedBy Y U δ₀ δ) (hd : displacementNorm δ₀ < 1)
    {δ₁ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ₁ : IsDeckTransformation Y.S hj δ₁) (h0 : ∀ m, constantCoeff (δ₁ m) = (deckDifference hK hδ₀ m : P)) :
    δ₁ = deckTaylorShift hSt hK hδ₀ := by
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.T.big.sph
  have hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (deckTaylorShift hSt hK hδ₀) (baseMap Y.S hj m) = baseMap Y.S hj m := by
    intro m
    have hmem : η (t (Fin.castLE hj m)) ∈ U.K' := by rw [← hK]; exact embedding_base_mem_levelField m
    set xη : U.K' := ⟨_, hmem⟩
    have hTβ : taylorRingHom hSt hK xη = baseMap Y.S hj m := by
      rw [taylorRingHom_apply hSt hK xη ⟨_, Y.Kj_le (embedding_base_mem_levelField m)⟩ rfl]
      unfold baseTaylor baseMap
      rw [hT1 ⟨t (Fin.castLE hj m), Y.S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ _ rfl]
    have hres : restrictSubfield h xη = xη := Subtype.ext (by
      rw [coe_restrictSubfield]; exact congrArg Subtype.val (h.apply_range_eq (t (Fin.castLE hj m))))
    rw [← hTβ, subst_deckTaylorShift_taylorRingHom hSt hU hK h hδ₀ hi hd, hres]
  obtain ⟨σ, hσ, h1, h2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hδ₁.1
  obtain ⟨ρ2, h02, h12, a2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hσ
  obtain ⟨ρ3, h03, h13, a3⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hδ₁.1
  have a1 := admissible_deckTaylorShift hSt hK hδ₀ hd
  set ρ := max (max (displacementNorm δ₀) 0) (max ρ2 ρ3)
  have hρ0 : 0 ≤ ρ := le_max_of_le_right (le_max_of_le_left h02)
  have hρ1 : ρ < 1 := max_lt (max_lt hd (by norm_num)) (max_lt h12 h13)
  have A1 : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (deckTaylorShift hSt hK hδ₀) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le a1 (le_max_left _ _)
  have A2 : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ σ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le a2 (le_max_of_le_right (le_max_left _ _))
  have A3 : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ δ₁ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le a3 (le_max_of_le_right (le_max_right _ _))
  have hσd : IsDeckTransformation Y.S hj σ := isDeckTransformation_of_inverse Y.S hj hδ₁ hσ h1 h2
  have hbσ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (σ m) := fun m => (hσ.1 m).1.hasBoundedCoeffs
  have hb1 : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ₁ m) := fun m => (hδ₁.1.1 m).1.hasBoundedCoeffs
  have h00 : ∀ i, ‖(0 : Fin j → P) i‖ ≤ ρ := fun i => by simpa using hρ0
  have hc0 : ∀ m, constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (deckTaylorShift hSt hK hδ₀) (σ m)) = 0 := by
    intro m
    rw [← eval_zero_eq_constantCoeff, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp A1 hρ0 hρ1 h00 (hbσ m)]
    have e : (fun i => Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → P) (deckTaylorShift hSt hK hδ₀ i)) =
        fun i => Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → P) (δ₁ i) := by
      funext i
      rw [eval_zero_eq_constantCoeff, eval_zero_eq_constantCoeff, h0 i]
      show constantCoeff (X i + taylorRingHom hSt hK (deckDifference hK hδ₀ i)) = _
      rw [map_add, constantCoeff_X, zero_add, constantCoeff_taylorRingHom]
    rw [e, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp A3 hρ0 hρ1 h00 (hbσ m), h1 m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]; rfl
  have hfix : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun i => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (deckTaylorShift hSt hK hδ₀) (σ i)) (baseMap Y.S hj m) = baseMap Y.S hj m := by
    intro m
    rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp A1 A2 hρ0 hρ1 (isBounded_baseMap Y.S hj m), hσd.2.1 m, hβ m]
  have hX := eq_X_of_cmp_eq_self_of_det_ne_zero hc0 hfix (det_ne_zero_of_constantCoeff_jacobian_ne_zero hjac)
  funext m
  calc δ₁ m = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun i => X i) (δ₁ m) := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self _).symm
    _ = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun i => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (deckTaylorShift hSt hK hδ₀) (σ i)) (δ₁ m) := by
        congr 1; funext i; exact (hX i).symm
    _ = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (deckTaylorShift hSt hK hδ₀) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (δ₁ m)) := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp A1 A2 hρ0 hρ1 (hb1 m)).symm
    _ = deckTaylorShift hSt hK hδ₀ m := by rw [h2 m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]

include hSt hT1 in
theorem taylorCorresponds_and_displacementNorm_eq (hU : UniversalPolydiscs.TaylorMapUniquenessDisplacement.{u} p) (hT : UniversalPolydiscs.ExistsUniqueTaylorMap.{u} p) (hK : Y.Kj = U.K')
    (hjac : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap Y.S hj)) ≠ 0) {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ)
    {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (hi : IsInducedBy Y U δ₀ δ) (hd : displacementNorm δ₀ < 1)
    {δ₁ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ₁ : IsDeckTransformation Y.S hj δ₁) (h0 : ∀ m, constantCoeff (δ₁ m) = (deckDifference hK hδ₀ m : P)) :
    TaylorCorresponds Y U δ δ₁ ∧ displacementNorm δ₁ = displacement U δ := by
  rw [eq_deckTaylorShift hSt hT1 hU hK hjac h hδ₀ hi hd hδ₁ h0]
  refine ⟨fun c x x' hc hx hx' => ?_, ?_⟩
  · show Desingularization.NonarchimedeanAnalysis.Polydisc.comp (deckTaylorShift hSt hK hδ₀) (baseTaylor Y x) = baseTaylor Y x'
    rw [← taylorRingHom_apply hSt hK ⟨c, hc⟩ x hx,
      ← taylorRingHom_apply hSt hK (restrictSubfield h ⟨c, hc⟩) x' (by rw [coe_restrictSubfield, hx']), subst_deckTaylorShift_taylorRingHom hSt hU hK h hδ₀ hi hd]
  · rw [displacement_eq_displacementNorm hU hT hK h hδ₀ hi, displacementNorm, displacementNorm]
    congr 1; funext m
    show Desingularization.NonarchimedeanAnalysis.supNorm (X m + taylorRingHom hSt hK (deckDifference hK hδ₀ m) - X m) = _
    rw [add_sub_cancel_left, supNorm_taylorRingHom, norm_deckDifference]

end
end Desingularization.SemistableReduction.AnalyticFrames.AdmissibleAutomorphismAction

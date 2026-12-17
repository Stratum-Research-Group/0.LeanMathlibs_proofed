import Desingularization.LogResolution.AdditivePolynomials.TaylorEvaluation
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma evalTsum_zero (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → P) f = constantCoeff f := by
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
  {hj : j ≤ n} {Y : DescentLevel p η t j hj .top} {U : FramedSeriesSetting k p η j}

lemma map_castLE_mem_coeffField (m : Fin j) : η (t (Fin.castLE hj m)) ∈ Y.Kj := by
  set h₀ : Y.S₀.M := ⟨t (Fin.castLE hj m), Y.S₀.base_mem ⟨Fin.castLE hj m, m.2⟩⟩
  have honly : Desingularization.NonarchimedeanAnalysis.VarsSubset {m' : Fin n | (m' : ℕ) < j} (Y.S₀.Φ h₀) := Y.S₀.base ⟨Fin.castLE hj m, m.2⟩
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Y.S₀.Φ h₀) := ⟨_, fun I => Y.S₀.vc.contr h₀ I⟩
  set fF : Y.O := ⟨Y.S₀.Φ h₀, (Y.O_eq _).2 hb⟩
  have := boundedEval_mem_coeffField_of_eq_baseToAll Y (fiberCoeff hj (Y.S₀.Φ h₀) 0) fF (baseToAll_fiberCoeff_zero_of_varsSubset hj honly).symm
  rwa [Y.ξ_L h₀ fF rfl] at this

variable (hSt : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x))
  (hT1 : ∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h)

include hSt hT1 in
theorem eq_deckSubstitution (hU : FiberSystems.RingHomUniqueAndDisplaced.{u} p) (hK : Y.Kj = U.K')
    (hjac : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap Y.S hj)) ≠ 0) {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ)
    {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (hi : IsInducedByDeck Y U δ₀ δ) (hd : Desingularization.LogResolution.DeckTransformations.displacement δ₀ < 1)
    {δ₁ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ₁ : IsDeckTransformation Y.S hj δ₁) (h0 : ∀ m, constantCoeff (δ₁ m) = (deckShiftSubfield hK hδ₀ m : P)) :
    δ₁ = deckSubstitution hSt hK hδ₀ := by
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.T.big.sph
  have hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (deckSubstitution hSt hK hδ₀) (baseMap Y.S hj m) = baseMap Y.S hj m := by
    intro m
    have hmem : η (t (Fin.castLE hj m)) ∈ U.K' := by rw [← hK]; exact map_castLE_mem_coeffField m
    set xη : U.K' := ⟨_, hmem⟩
    have hTβ : taylorSubfieldHom hSt hK xη = baseMap Y.S hj m := by
      rw [taylorSubfieldHom_apply hSt hK xη ⟨_, Y.Kj_le (map_castLE_mem_coeffField m)⟩ rfl]
      unfold taylorBase baseMap
      rw [hT1 ⟨t (Fin.castLE hj m), Y.S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ _ rfl]
    have hres : restrictSubfield h xη = xη := Subtype.ext (by
      rw [coe_restrictSubfield]; exact congrArg Subtype.val (h.fixes_range (t (Fin.castLE hj m))))
    rw [← hTβ, comp_deckSubstitution_taylorSubfieldHom hSt hU hK h hδ₀ hi hd, hres]
  obtain ⟨σ, hσ, h1, h2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hδ₁.1
  obtain ⟨ρ2, h02, h12, a2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hσ
  obtain ⟨ρ3, h03, h13, a3⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hδ₁.1
  have a1 := isAdmissibleSubst_deckSubstitution hSt hK hδ₀ hd
  set ρ := max (max (Desingularization.LogResolution.DeckTransformations.displacement δ₀) 0) (max ρ2 ρ3)
  have hρ0 : 0 ≤ ρ := le_max_of_le_right (le_max_of_le_left h02)
  have hρ1 : ρ < 1 := max_lt (max_lt hd (by norm_num)) (max_lt h12 h13)
  have A1 : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (deckSubstitution hSt hK hδ₀) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le a1 (le_max_left _ _)
  have A2 : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ σ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le a2 (le_max_of_le_right (le_max_left _ _))
  have A3 : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ δ₁ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le a3 (le_max_of_le_right (le_max_right _ _))
  have hσd : IsDeckTransformation Y.S hj σ := isDeckTransformation_of_inverse Y.S hj hδ₁ hσ h1 h2
  have hbσ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (σ m) := fun m => (hσ.1 m).1.hasBoundedCoeffs
  have hb1 : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ₁ m) := fun m => (hδ₁.1.1 m).1.hasBoundedCoeffs
  have h00 : ∀ i, ‖(0 : Fin j → P) i‖ ≤ ρ := fun i => by simpa using hρ0
  have hc0 : ∀ m, constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (deckSubstitution hSt hK hδ₀) (σ m)) = 0 := by
    intro m
    rw [← evalTsum_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp A1 hρ0 hρ1 h00 (hbσ m)]
    have e : (fun i => Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → P) (deckSubstitution hSt hK hδ₀ i)) =
        fun i => Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → P) (δ₁ i) := by
      funext i
      rw [evalTsum_zero, evalTsum_zero, h0 i]
      show constantCoeff (X i + taylorSubfieldHom hSt hK (deckShiftSubfield hK hδ₀ i)) = _
      rw [map_add, constantCoeff_X, zero_add, constantCoeff_taylorSubfieldHom]
    rw [e, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp A3 hρ0 hρ1 h00 (hbσ m), h1 m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]; rfl
  have hfix : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun i => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (deckSubstitution hSt hK hδ₀) (σ i)) (baseMap Y.S hj m) = baseMap Y.S hj m := by
    intro m
    rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp A1 A2 hρ0 hρ1 (hasBoundedCoeffs_baseMap Y.S hj m), hσd.2.1 m, hβ m]
  have hX := eq_X_of_comp_fixes_of_det_ne_zero hc0 hfix (det_ne_zero_of_constantCoeff_jacobian_ne_zero hjac)
  funext m
  calc δ₁ m = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun i => X i) (δ₁ m) := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self _).symm
    _ = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun i => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (deckSubstitution hSt hK hδ₀) (σ i)) (δ₁ m) := by
        congr 1; funext i; exact (hX i).symm
    _ = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (deckSubstitution hSt hK hδ₀) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (δ₁ m)) := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp A1 A2 hρ0 hρ1 (hb1 m)).symm
    _ = deckSubstitution hSt hK hδ₀ m := by rw [h2 m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]

include hSt hT1 in
theorem isTaylorExpansionOfDeck_and_displacement_eq (hU : FiberSystems.RingHomUniqueAndDisplaced.{u} p) (hT : FiberSystems.ExistsUniqueTaylorMap.{u} p) (hK : Y.Kj = U.K')
    (hjac : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap Y.S hj)) ≠ 0) {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ)
    {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (hi : IsInducedByDeck Y U δ₀ δ) (hd : Desingularization.LogResolution.DeckTransformations.displacement δ₀ < 1)
    {δ₁ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ₁ : IsDeckTransformation Y.S hj δ₁) (h0 : ∀ m, constantCoeff (δ₁ m) = (deckShiftSubfield hK hδ₀ m : P)) :
    IsTaylorExpansionOfDeck Y U δ δ₁ ∧ Desingularization.LogResolution.DeckTransformations.displacement δ₁ = displacement U δ := by
  rw [eq_deckSubstitution hSt hT1 hU hK hjac h hδ₀ hi hd hδ₁ h0]
  refine ⟨fun c x x' hc hx hx' => ?_, ?_⟩
  · show Desingularization.NonarchimedeanAnalysis.Polydisc.comp (deckSubstitution hSt hK hδ₀) (taylorBase Y x) = taylorBase Y x'
    rw [← taylorSubfieldHom_apply hSt hK ⟨c, hc⟩ x hx,
      ← taylorSubfieldHom_apply hSt hK (restrictSubfield h ⟨c, hc⟩) x' (by rw [coe_restrictSubfield, hx']), comp_deckSubstitution_taylorSubfieldHom hSt hU hK h hδ₀ hi hd]
  · rw [displacement_eq_displacement_of_isInducedByDeck hU hT hK h hδ₀ hi, Desingularization.LogResolution.DeckTransformations.displacement, Desingularization.LogResolution.DeckTransformations.displacement]
    congr 1; funext m
    show Desingularization.NonarchimedeanAnalysis.supNorm (X m + taylorSubfieldHom hSt hK (deckShiftSubfield hK hδ₀ m) - X m) = _
    rw [add_sub_cancel_left, supNorm_taylorSubfieldHom, norm_deckShiftSubfield]

end
end Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap

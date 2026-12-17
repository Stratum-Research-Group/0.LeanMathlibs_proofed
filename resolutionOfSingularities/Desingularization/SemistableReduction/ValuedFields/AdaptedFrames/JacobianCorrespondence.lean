import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.CorrectionAutomorphism
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TorsorAction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma evalAt_zero (f : series j P) : evalAt (0 : Fin j → P) f = constantCoeff f := by
  classical
  rw [eval_eq_tsum, tsum_eq_single 0]
  · simp [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial]
  · intro I hI
    obtain ⟨m, hm⟩ : ∃ m, I m ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hI (Finsupp.ext hc)
    have hz : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial (0 : Fin j → P) I = 0 := by
      rw [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial, Finsupp.prod]
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hm) (by simp [hm])
    rw [hz, mul_zero]

lemma det_ne_zero_of_jacobian {β : Fin j → series j P} (h : constantCoeff (jacobian β) ≠ 0) :
    (Matrix.of fun a b => coeff (Finsupp.single b 1) (β a)).det ≠ 0 := by
  have e : constantCoeff (jacobian β) =
      (Matrix.of fun a b => coeff (Finsupp.single b 1) (β a)).det := by
    rw [jacobian, RingHom.map_det]
    congr 1
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.coeff_pderiv]
    simp
  rwa [← e]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  {hj : j ≤ n} {Y : ChartDatum p η t j hj .top} {U : UnitData k p η j}

lemma baseElement_mem (m : Fin j) : η (t (Fin.castLE hj m)) ∈ Y.Kj := by
  set h₀ : Y.S₀.M := ⟨t (Fin.castLE hj m), Y.S₀.base_mem ⟨Fin.castLE hj m, m.2⟩⟩
  have honly : SupportedIn {m' : Fin n | (m' : ℕ) < j} (Y.S₀.Φ h₀) :=
    Y.S₀.base ⟨Fin.castLE hj m, m.2⟩
  have hb : IsBounded (Y.S₀.Φ h₀) := ⟨_, fun I => Y.S₀.vc.contr h₀ I⟩
  set fF : Y.O := ⟨Y.S₀.Φ h₀, (Y.O_eq _).2 hb⟩
  have hx := generator_mem_invariants Y (coordinateValuation hj (Y.S₀.Φ h₀) 0) fF (lift_coeffValuation hj honly).symm
  rwa [Y.ξ_L h₀ fF rfl] at hx

variable (hSt : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → SupportedIn {m : Fin n | (m : ℕ) < j} (Y.tayj x))
  (hT1 : ∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h)

include hSt hT1 in
theorem map_eq (hU : HullDynamics.unitSubgroup.{u} p) (hK : Y.Kj = U.K')
    (hjac : constantCoeff (jacobian (beta Y.S hj)) ≠ 0) {δ : U.AA ≃+* U.AA} (h : AdmissibleAction Y U δ)
    {δ₀ : Fin j → series j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (hi : Induced Y U δ₀ δ) (hd : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ₀ < 1)
    {δ₁ : Fin j → series j P} (hδ₁ : IsDeckTransformation Y.S hj δ₁) (h0 : ∀ m, constantCoeff (δ₁ m) = (actionOnField hK hδ₀ m : P)) :
    δ₁ = translation hSt hK hδ₀ := by
  have : CompleteSpace P := completeSpace_of_sphericallyComplete Y.T.big.sph
  have hβ : ∀ m, comparison (translation hSt hK hδ₀) (beta Y.S hj m) = beta Y.S hj m := by
    intro m
    have hmem : η (t (Fin.castLE hj m)) ∈ U.K' := by rw [← hK]; exact baseElement_mem m
    set xη : U.K' := ⟨_, hmem⟩
    have hTβ : TorsorOverField hSt hK xη = beta Y.S hj m := by
      rw [fieldTranslate_apply hSt hK xη ⟨_, Y.Kj_le (baseElement_mem m)⟩ rfl]
      unfold TorsorAtIndex beta
      rw [hT1 ⟨t (Fin.castLE hj m), Y.S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ _ rfl]
    have hres : residueField h xη = xη := Subtype.ext (by
      rw [restrictInvariants_valuation]; exact congrArg Subtype.val (h.isInvariant (t (Fin.castLE hj m))))
    rw [← hTβ, correction_automorphism hSt hU hK h hδ₀ hi hd, hres]
  obtain ⟨σ, hσ, h1, h2⟩ := isAutomorphism_inv hδ₁.1
  obtain ⟨ρ2, h02, h12, a2⟩ := isAdmissible_of_isAutomorphism hσ
  obtain ⟨ρ3, h03, h13, a3⟩ := isAdmissible_of_isAutomorphism hδ₁.1
  have a1 := isAdmissible_automorphism hSt hK hδ₀ hd
  set ρ := max (max (Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ₀) 0) (max ρ2 ρ3)
  have hρ0 : 0 ≤ ρ := le_max_of_le_right (le_max_of_le_left h02)
  have hρ1 : ρ < 1 := max_lt (max_lt hd (by norm_num)) (max_lt h12 h13)
  have A1 : IsAdmissible ρ (translation hSt hK hδ₀) := isAdmissible_mono a1 (le_max_left _ _)
  have A2 : IsAdmissible ρ σ := isAdmissible_mono a2 (le_max_of_le_right (le_max_left _ _))
  have A3 : IsAdmissible ρ δ₁ := isAdmissible_mono a3 (le_max_of_le_right (le_max_right _ _))
  have hσd : IsDeckTransformation Y.S hj σ := isDeckTransformation_inv Y.S hj hδ₁ hσ h1 h2
  have hbσ : ∀ m, IsBounded (σ m) := fun m => (hσ.1 m).1.isBounded
  have hb1 : ∀ m, IsBounded (δ₁ m) := fun m => (hδ₁.1.1 m).1.isBounded
  have h00 : ∀ i, ‖(0 : Fin j → P) i‖ ≤ ρ := fun i => by simpa using hρ0
  have hc0 : ∀ m, constantCoeff (comparison (translation hSt hK hδ₀) (σ m)) = 0 := by
    intro m
    rw [← evalAt_zero, evalAt_comp A1 hρ0 hρ1 h00 (hbσ m)]
    have e : (fun i => evalAt (0 : Fin j → P) (translation hSt hK hδ₀ i)) =
        fun i => evalAt (0 : Fin j → P) (δ₁ i) := by
      funext i
      rw [evalAt_zero, evalAt_zero, h0 i]
      show constantCoeff (X i + TorsorOverField hSt hK (actionOnField hK hδ₀ i)) = _
      rw [map_add, constantCoeff_X, zero_add, fieldTranslate_const]
    rw [e, ← evalAt_comp A3 hρ0 hρ1 h00 (hbσ m), h1 m, eval_X]; rfl
  have hfix : ∀ m, comparison (fun i => comparison (translation hSt hK hδ₀) (σ i)) (beta Y.S hj m) = beta Y.S hj m := by
    intro m
    rw [← comp_comp A1 A2 hρ0 hρ1 (hasBoundedCoeffs_twist Y.S hj m), hσd.2.1 m, hβ m]
  have hX := eq_X_of_forall_apply_eq_self hc0 hfix (det_ne_zero_of_jacobian hjac)
  funext m
  calc δ₁ m = comparison (fun i => X i) (δ₁ m) := (comp_X_eq_self _).symm
    _ = comparison (fun i => comparison (translation hSt hK hδ₀) (σ i)) (δ₁ m) := by
        congr 1; funext i; exact (hX i).symm
    _ = comparison (translation hSt hK hδ₀) (comparison σ (δ₁ m)) := (comp_comp A1 A2 hρ0 hρ1 (hb1 m)).symm
    _ = translation hSt hK hδ₀ m := by rw [h2 m, comp_X]

include hSt hT1 in
theorem correspondence_and_supNorm_eq_derivation (hU : HullDynamics.unitSubgroup.{u} p) (hT : HullDynamics.taylorExpansion.{u} p) (hK : Y.Kj = U.K')
    (hjac : constantCoeff (jacobian (beta Y.S hj)) ≠ 0) {δ : U.AA ≃+* U.AA} (h : AdmissibleAction Y U δ)
    {δ₀ : Fin j → series j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (hi : Induced Y U δ₀ δ) (hd : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ₀ < 1)
    {δ₁ : Fin j → series j P} (hδ₁ : IsDeckTransformation Y.S hj δ₁) (h0 : ∀ m, constantCoeff (δ₁ m) = (actionOnField hK hδ₀ m : P)) :
    Correspondence Y U δ δ₁ ∧ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ₁ = derivation U δ := by
  rw [map_eq hSt hT1 hU hK hjac h hδ₀ hi hd hδ₁ h0]
  refine ⟨fun c x x' hc hx hx' => ?_, ?_⟩
  · show comparison (translation hSt hK hδ₀) (TorsorAtIndex Y x) = TorsorAtIndex Y x'
    rw [← fieldTranslate_apply hSt hK ⟨c, hc⟩ x hx,
      ← fieldTranslate_apply hSt hK (residueField h ⟨c, hc⟩) x' (by rw [restrictInvariants_valuation, hx']), correction_automorphism hSt hU hK h hδ₀ hi hd]
  · rw [displacement_eq_supNorm hU hT hK h hδ₀ hi, Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm, Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm]
    congr 1
    funext m
    show Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (X m + TorsorOverField hSt hK (actionOnField hK hδ₀ m) - X m) = _
    rw [add_sub_cancel_left, supNorm_fieldTranslate, norm_coeff_invariants]

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TorsorAction

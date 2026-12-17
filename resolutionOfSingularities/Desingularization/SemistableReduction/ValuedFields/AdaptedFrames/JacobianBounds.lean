import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.Stabilizer
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.CoefficientValuation
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.CompositionEvaluation
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.AutomorphismNormalization
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

lemma constantCoeff_jacobian {j : ℕ} {P : Type u} [NormedField P] (σ : Fin j → series j P) :
    constantCoeff (jacobian σ) = Matrix.det (Matrix.of fun a b => coeff (Finsupp.single b 1) (σ a)) := by
  rw [jacobian, RingHom.map_det]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [← coeff_zero_eq_constantCoeff_apply, SeriesComposition.coeff_pderiv]
  simp

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j n : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : ChartDatum p η t j hj .top) {U : UnitData k p η j} {F : OrthogonalFrame Y.T.toReductionSetting}
  (Fr : U.EquivData Y.T.toReductionSetting F)

lemma isBounded_subst_map {h : P ≃ₐ[k] P} (hh : ∀ x, ‖h x‖ = ‖x‖) {σ : Fin j → series j P} (hσ : IsAutomorphism σ)
    (hσ0 : ∀ i, constantCoeff (σ i) = 0) (f : U.O) :
    subst σ (map (h : P →+* P) (f : series j P)) ∈ U.O := by
  have := completeSpace U
  obtain ⟨ρ, h0, h1, ha⟩ := isAdmissible_of_isAutomorphism hσ
  rw [← comp_eq_subst hσ0]
  exact (U.O_eq _).2 (hasBoundedCoeffs_comp ha h0 h1.le (isBounded_map (h : P →+* P) hh (hasBoundedCoeffs_valuationRing U f)))

lemma sigma_apply_eq_self {h : P ≃ₐ[k] P} {H : U.OO ≃+* U.OO} {σ : Fin j → series j P} (hH : U.IsAction h H σ)
    (hh : ∀ x, ‖h x‖ = ‖x‖) (x : U.K') (g : K) (hx : (x : P) = η g) :
    comparison σ (map (h : P →+* P) ((U.taylorExpansion x : U.O) : series j P)) = ((U.taylorExpansion x : U.O) : series j P) := by
  rw [comp_eq_subst hH.2.2.2.1]
  set c' : U.O := ⟨_, isBounded_subst_map hh hH.2.2.1 hH.2.2.2.1 (U.taylorExpansion x)⟩
  have h1 : H (U.jO (U.taylorExpansion x)) = U.jO c' := hH.2.2.2.2 (U.taylorExpansion x) c' rfl
  have hk : residueFieldAlgebra U x = ⟨η g, U.hL g⟩ := Subtype.ext hx
  have h2 : H (U.jO (U.taylorExpansion x)) = U.jO (U.taylorExpansion x) := by
    rw [← U.compat x]; show H (U.jA (residueFieldAlgebra U x)) = U.jA (residueFieldAlgebra U x)
    rw [hk]; exact hH.2.1 g
  have := embedding_injective (h2.symm.trans h1)
  exact congrArg Subtype.val this.symm

variable (hKj : Y.Kj = Y.T.K') (hw : IsAutomorphism Y.w)
  (hOnly : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → SupportedIn {m : Fin n | (m : ℕ) < j} (Y.tayj x))
  (hΦ : ∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h)
  (hηK : ∀ h : Y.S.M, η h ∈ Y.KKj)

omit hKj hw hOnly hΦ hηK in
include Fr in
lemma eta_mem (m : Fin j) : η (t (Fin.castLE hj m)) ∈ U.K' := by
  rw [Fr.K']
  apply Y.T.B₀_le
  rw [Y.B₀_eq]
  exact IntermediateField.subset_adjoin _ _ ⟨Fin.castLE hj m, m.2, rfl⟩

include Fr hKj hw hOnly hΦ hηK in
lemma beta_eq (m : Fin j) : beta Y.S hj m =
    comparison Y.w ((U.taylorExpansion ⟨η (t (Fin.castLE hj m)), eta_mem Y Fr m⟩ : U.O) : series j P) := by
  set h : Y.S.M := ⟨t (Fin.castLE hj m), Y.S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩
  have e := hΦ h ⟨η h, hηK h⟩ rfl
  show coordinateValuation hj (Y.S.Φ h) 0 = _
  rw [← e]
  exact weight_eq_of_subst Y Fr hw hKj hOnly _ _ rfl

omit hKj hw hOnly hΦ hηK in
lemma isBounded_phi (h : Y.S.M) (hΦ : ∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h)
    (hηK : ∀ h : Y.S.M, η h ∈ Y.KKj) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (Y.S.Φ h) := by
  rw [← hΦ h ⟨η h, hηK h⟩ rfl]; exact ⟨_, Y.tayj_le _⟩

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.AutomorphismNormalization

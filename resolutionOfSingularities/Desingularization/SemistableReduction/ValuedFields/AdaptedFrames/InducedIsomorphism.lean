import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.JacobianBounds
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.AutomorphismNormalization
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

def mkAlgebra {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] (τ : Fin j → series j P)
    (hτ : IsAutomorphism τ) : Automorphisms j P := ⟨τ, hτ⟩

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [CompleteSpace P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j n : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : ChartDatum p η t j hj .top) {U : UnitData k p η j} {F : OrthogonalFrame Y.T.toReductionSetting}
  (Fr : U.EquivData Y.T.toReductionSetting F)
  (hKj : Y.Kj = Y.T.K') (hw : IsAutomorphism Y.w)
  (hOnly : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → SupportedIn {m : Fin n | (m : ℕ) < j} (Y.tayj x))
  (hΦ : ∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h)
  (hηK : ∀ h : Y.S.M, η h ∈ Y.KKj)
  {h : P ≃ₐ[k] P} (hh : IsIsoOver (η.fieldRange : Set P) h) {H : U.OO ≃+* U.OO}
  {σ : Fin j → series j P} (hH : U.IsAction h H σ)
  {τ : Fin j → series j P} (hτA : IsAutomorphism τ) (hτ0 : ∀ m, constantCoeff (τ m) = 0)
  (hτβ : ∀ m, comparison τ (beta Y.S hj m) = map (h : P →+* P) (beta Y.S hj m))
  (hjac : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian (beta Y.S hj)))

lemma isIso_inducedMap (hh : IsIsoOver (η.fieldRange : Set P) h) : ∀ x, ‖h.toRingEquiv x‖ = ‖x‖ := hh.1
lemma isIso_inducedMap_symm (hh : IsIsoOver (η.fieldRange : Set P) h) : ∀ x, ‖h.toRingEquiv.symm x‖ = ‖x‖ := fun x => by
  have := hh.1 (h.symm x); rw [AlgEquiv.apply_symm_apply] at this; exact this.symm

include Fr hKj hw hOnly hΦ hηK hh hH hτA hτ0 hτβ hjac in
theorem tau_apply_completion : mkAlgebra τ hτA * (inducedHom h.toRingEquiv (isIso_inducedMap hh) (mkAlgebra Y.w hw)⁻¹ *
    mkAlgebra σ hH.2.2.1 * mkAlgebra Y.w hw) = 1 := by
  set W : Automorphisms j P := mkAlgebra Y.w hw
  set Sg : Automorphisms j P := mkAlgebra σ hH.2.2.1
  set T : Automorphisms j P := mkAlgebra τ hτA
  set g := h.toRingEquiv
  have hg := isIso_inducedMap hh
  set sh := inducedHom g hg W⁻¹ * Sg * W
  have hZW : zeroLocus W := weight_const Y
  have hZ : zeroLocus (T * sh) :=
    stabilizer_mul hτ0 (stabilizer_mul (stabilizer_mul (stabilizer_inducedMap g hg (stabilizer_inv hZW)) hH.2.2.2.1) hZW)
  have hdet : (Matrix.of fun a b => coeff (Finsupp.single b 1) (beta Y.S hj a)).det ≠ 0 := by
    rw [← constantCoeff_jacobian]; exact hjac.1
  have hβb : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (beta Y.S hj m) := fun m => by
    rw [beta_eq Y Fr hKj hw hOnly hΦ hηK m]
    obtain ⟨ρ, h0, h1, ha⟩ := isAdmissible_of_isAutomorphism hw
    exact hasBoundedCoeffs_comp ha h0 h1.le (hasBoundedCoeffs_taylor U _)
  have hfix : ∀ l, subst (T * sh).1 (beta Y.S hj l) = beta Y.S hj l := by
    intro l
    rw [← comp_eq_subst hZ, comp_mul_automorphism T sh (hβb l)]
    show comparison sh.1 (comparison τ (beta Y.S hj l)) = _
    rw [hτβ l]
    conv_lhs => rw [beta_eq Y Fr hKj hw hOnly hΦ hηK l]
    conv_rhs => rw [beta_eq Y Fr hKj hw hOnly hΦ hηK l]
    set bu := ((U.taylorExpansion ⟨η (t (Fin.castLE hj l)), eta_mem Y Fr l⟩ : U.O) : series j P)
    have hbu : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded bu := hasBoundedCoeffs_taylor U _
    obtain ⟨ρ, h0, h1, ha⟩ := isAdmissible_of_isAutomorphism hw
    have e1 : map (h : P →+* P) (comparison Y.w bu) = comparison (inducedHom g hg W).1 (map (h : P →+* P) bu) :=
      map_comp (h : P →+* P) hh.1 ha h0 h1 hbu
    rw [e1, ← comp_mul_automorphism _ _ (isBounded_map _ hh.1 hbu)]
    have e2 : inducedHom g hg W * sh = Sg * W := by
      simp only [sh, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
    rw [e2, comp_mul_automorphism _ _ (isBounded_map _ hh.1 hbu)]
    congr 1
    exact sigma_apply_eq_self hH hh.1 _ _ rfl
  have hk := subst_eq_self_of_invariant hZ hdet hfix
  exact Subtype.ext (by rw [hk]; rfl)

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.AutomorphismNormalization

import Desingularization.LogResolution.AdditivePolynomials.BaseMapTaylor
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.BallSubgroup
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames Desingularization.PolydiscAutomorphisms Desingularization.LogResolution.DeckTransformations

def mkAut {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) : Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.UnitPolydiscAut j P := ⟨τ, hτ⟩

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [CompleteSpace P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j n : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : DescentLevel p η t j hj .top) {U : FramedSeriesSetting k p η j} {F : OrthonormalFlagFrame Y.T.toUltrametricSetting}
  (Fr : U.BuiltFrom Y.T.toUltrametricSetting F)
  (hKj : Y.Kj = Y.T.K') (hw : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism Y.w)
  (hOnly : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x))
  (hΦ : ∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h)
  (hηK : ∀ h : Y.S.M, η h ∈ Y.KKj)
  {h : P ≃ₐ[k] P} (hh : IsIsometryFixing (η.fieldRange : Set P) h) {H : U.OO ≃+* U.OO}
  {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hH : U.IsInducedAction h H σ)
  {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτA : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (hτ0 : ∀ m, constantCoeff (τ m) = 0)
  (hτβ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (baseMap Y.S hj m) = map (h : P →+* P) (baseMap Y.S hj m))
  (hjac : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap Y.S hj)))

lemma norm_apply_of_isIsometryFixing (hh : IsIsometryFixing (η.fieldRange : Set P) h) : ∀ x, ‖h.toRingEquiv x‖ = ‖x‖ := hh.1
lemma norm_symm_apply_of_isIsometryFixing (hh : IsIsometryFixing (η.fieldRange : Set P) h) : ∀ x, ‖h.toRingEquiv.symm x‖ = ‖x‖ := fun x => by
  have := hh.1 (h.symm x); rw [AlgEquiv.apply_symm_apply] at this; exact this.symm

include Fr hKj hw hOnly hΦ hηK hh hH hτA hτ0 hτβ hjac in
theorem mkAut_mul_conj_coordChange_eq_one : mkAut τ hτA * (Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.mapAutOfIsometry h.toRingEquiv (norm_apply_of_isIsometryFixing hh) (mkAut Y.w hw)⁻¹ *
    mkAut σ hH.2.2.1 * mkAut Y.w hw) = 1 := by
  set W : Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.UnitPolydiscAut j P := mkAut Y.w hw
  set Sg : Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.UnitPolydiscAut j P := mkAut σ hH.2.2.1
  set T : Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.UnitPolydiscAut j P := mkAut τ hτA
  set g := h.toRingEquiv
  have hg := norm_apply_of_isIsometryFixing hh
  set sh := Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.mapAutOfIsometry g hg W⁻¹ * Sg * W
  have hZW : ConstantCoeffsZero W := constantCoeff_coordChange Y
  have hZ : ConstantCoeffsZero (T * sh) :=
    constantCoeffsZero_mul hτ0 (constantCoeffsZero_mul (constantCoeffsZero_mul (constantCoeffsZero_mapAutOfIsometry g hg (constantCoeffsZero_inv hZW)) hH.2.2.2.1) hZW)
  have hdet : (Matrix.of fun a b => coeff (Finsupp.single b 1) (baseMap Y.S hj a)).det ≠ 0 := by
    rw [← constantCoeff_jacobian]; exact hjac.1
  have hβb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseMap Y.S hj m) := fun m => by
    rw [baseMap_eq_comp_coordChange_taylor Y Fr hKj hw hOnly hΦ hηK m]
    obtain ⟨ρ, h0, h1, ha⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hw
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp ha h0 h1.le (hasBoundedCoeffs_taylor U _)
  have hfix : ∀ l, subst (T * sh).1 (baseMap Y.S hj l) = baseMap Y.S hj l := by
    intro l
    rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hZ, Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.comp_unitPolydiscAut_mul T sh (hβb l)]
    show Desingularization.NonarchimedeanAnalysis.Polydisc.comp sh.1 (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (baseMap Y.S hj l)) = _
    rw [hτβ l]
    conv_lhs => rw [baseMap_eq_comp_coordChange_taylor Y Fr hKj hw hOnly hΦ hηK l]
    conv_rhs => rw [baseMap_eq_comp_coordChange_taylor Y Fr hKj hw hOnly hΦ hηK l]
    set bu := ((U.taylor ⟨η (t (Fin.castLE hj l)), map_coord_mem_coeffField Y Fr l⟩ : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    have hbu : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs bu := hasBoundedCoeffs_taylor U _
    obtain ⟨ρ, h0, h1, ha⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hw
    have e1 : map (h : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp Y.w bu) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.mapAutOfIsometry g hg W).1 (map (h : P →+* P) bu) :=
      Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.map_comp (h : P →+* P) hh.1 ha h0 h1 hbu
    rw [e1, ← Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.comp_unitPolydiscAut_mul _ _ (Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.hasBoundedCoeffs_map _ hh.1 hbu)]
    have e2 : Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.mapAutOfIsometry g hg W * sh = Sg * W := by
      simp only [sh, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
    rw [e2, Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.comp_unitPolydiscAut_mul _ _ (Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.hasBoundedCoeffs_map _ hh.1 hbu)]
    congr 1
    exact comp_map_taylor_eq_self hH hh.1 _ _ rfl
  have hk := Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.eq_X_of_subst_eq_self hZ hdet hfix
  exact Subtype.ext (by rw [hk]; rfl)

end
end Desingularization.LogResolution.AnalyticFrames.BallSubgroup

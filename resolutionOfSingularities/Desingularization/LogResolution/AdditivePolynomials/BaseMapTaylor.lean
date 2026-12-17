import Desingularization.LogResolution.AdditivePolynomials.VanishingConstantCoeffs
import Desingularization.LogResolution.AdditivePolynomials.FiberCoefficients
import Desingularization.LogResolution.AdditivePolynomials.TupleEvaluation
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.BallSubgroup
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames Desingularization.PolydiscAutomorphisms Desingularization.LogResolution.DeckTransformations

lemma constantCoeff_jacobian {j : ℕ} {P : Type u} [NormedField P] (σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian σ) = Matrix.det (Matrix.of fun a b => coeff (Finsupp.single b 1) (σ a)) := by
  rw [Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian, RingHom.map_det]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv]
  simp

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j n : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : DescentLevel p η t j hj .top) {U : FramedSeriesSetting k p η j} {F : OrthonormalFlagFrame Y.T.toUltrametricSetting}
  (Fr : U.BuiltFrom Y.T.toUltrametricSetting F)

lemma subst_map_mem_boundedSeries {h : P ≃ₐ[k] P} (hh : ∀ x, ‖h x‖ = ‖x‖) {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ)
    (hσ0 : ∀ i, constantCoeff (σ i) = 0) (f : U.O) :
    subst σ (map (h : P →+* P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ∈ U.O := by
  have := completeSpace_of_framedSeriesSetting U
  obtain ⟨ρ, h0, h1, ha⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hσ
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hσ0]
  exact (U.O_eq _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp ha h0 h1.le (Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.hasBoundedCoeffs_map (h : P →+* P) hh (hasBoundedCoeffs_boundedSeries U f)))

lemma comp_map_taylor_eq_self {h : P ≃ₐ[k] P} {H : U.OO ≃+* U.OO} {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hH : U.IsInducedAction h H σ)
    (hh : ∀ x, ‖h x‖ = ‖x‖) (x : U.K') (g : K) (hx : (x : P) = η g) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (map (h : P →+* P) ((U.taylor x : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = ((U.taylor x : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hH.2.2.2.1]
  set c' : U.O := ⟨_, subst_map_mem_boundedSeries hh hH.2.2.1 hH.2.2.2.1 (U.taylor x)⟩
  have h1 : H (U.jO (U.taylor x)) = U.jO c' := hH.2.2.2.2 (U.taylor x) c' rfl
  have hk : toAffinoid U x = ⟨η g, U.hL g⟩ := Subtype.ext hx
  have h2 : H (U.jO (U.taylor x)) = U.jO (U.taylor x) := by
    rw [← U.compat x]; show H (U.jA (toAffinoid U x)) = U.jA (toAffinoid U x)
    rw [hk]; exact hH.2.1 g
  have := eq_of_ofBoundedSeries_eq (h2.symm.trans h1)
  exact congrArg Subtype.val this.symm

variable (hKj : Y.Kj = Y.T.K') (hw : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism Y.w)
  (hOnly : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x))
  (hΦ : ∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h)
  (hηK : ∀ h : Y.S.M, η h ∈ Y.KKj)

omit hKj hw hOnly hΦ hηK in
include Fr in
lemma map_coord_mem_coeffField (m : Fin j) : η (t (Fin.castLE hj m)) ∈ U.K' := by
  rw [Fr.K']
  apply Y.T.B₀_le
  rw [Y.B₀_eq]
  exact IntermediateField.subset_adjoin _ _ ⟨Fin.castLE hj m, m.2, rfl⟩

include Fr hKj hw hOnly hΦ hηK in
lemma baseMap_eq_comp_coordChange_taylor (m : Fin j) : baseMap Y.S hj m =
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp Y.w ((U.taylor ⟨η (t (Fin.castLE hj m)), map_coord_mem_coeffField Y Fr m⟩ : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  set h : Y.S.M := ⟨t (Fin.castLE hj m), Y.S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩
  have e := hΦ h ⟨η h, hηK h⟩ rfl
  show fiberCoeff hj (Y.S.Φ h) 0 = _
  rw [← e]
  exact fiberCoeff_taylorCompleted_eq_comp_taylor Y Fr hw hKj hOnly _ _ rfl

omit hKj hw hOnly hΦ hηK in
lemma hasBoundedCoeffs_seriesMap (h : Y.S.M) (hΦ : ∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h)
    (hηK : ∀ h : Y.S.M, η h ∈ Y.KKj) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Y.S.Φ h) := by
  rw [← hΦ h ⟨η h, hηK h⟩ rfl]; exact ⟨_, Y.tayj_le _⟩

end
end Desingularization.LogResolution.AnalyticFrames.BallSubgroup

import Desingularization.LogResolution.PurelyInseparableApproximation.IsometryOfGenericIntegralPoint
open MvPowerSeries
open scoped Cardinal

universe u
namespace Desingularization.LogResolution.DeckTransformations.IntegralRestrictedSeries
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ} (T : SettingWithHull p η n n' j m) (E : BigIsometricExtension k P)

noncomputable def expansionMapQ : (⊤ : IntermediateField k K) →+* MvPowerSeries (Fin m) E.Q :=
  (MvPowerSeries.map (E.i : P →+* E.Q)).comp
    (T.H.ex : (⊤ : IntermediateField k K) →+* MvPowerSeries (Fin m) P)

lemma expansionMapQ_apply (h : (⊤ : IntermediateField k K)) : expansionMapQ T E h = map (E.i : P →+* E.Q) (T.H.ex h) := rfl

lemma isRestricted_expansionMapQ (h : (⊤ : IntermediateField k K)) : Desingularization.NonarchimedeanAnalysis.IsRestricted (expansionMapQ T E h) :=
  isRestricted_map (E.i : P →+* E.Q) E.iso (T.H.restr h)

variable {M : ℕ} (h : Fin M → K) (A : Matrix (Fin M) (Fin M) P)

lemma frameSeries_expansionMapQ_eq_map (a : Fin M) :
    frameSeries (ex := expansionMapQ T E) (fun a => (⟨h a, trivial⟩ : (⊤ : IntermediateField k K))) (A.map E.i) a =
      map (E.i : P →+* E.Q) (T.hullRestriction h A a) := by
  simp only [frameSeries, SettingWithHull.hullRestriction, map_sum, expansionMapQ_apply, Matrix.map_apply, smul_eq_C_mul, map_mul, map_C]
  rfl

variable {T E}

theorem exists_isometry_data_of_isGenericOver (hUE : FiberSystems.IsometryExtends.{u}) (hNu : FlagInvariantUnderIso.{u} k p) (hR : ResIsMultiplicativeIsometric T) (hO : T.toUltrametricSetting.OrthonormalOverUnitBall)
    (hOrthonormalFlag : IsOrthonormalFlagBasis T.toUltrametricSetting h A) [CompleteSpace E.Q] (hcard : #P < #(Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q))
    (hinf : Cardinal.aleph0 ≤ #P) (w : Fin m → Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q)
    (hw : IsGenericOver (residueFieldMap (E.i : P →+* E.Q) E.iso) w) :
    ∃ (g : E.Q ≃+* E.Q) (z : Fin m → E.Q), IsNormPreservingGradedTrivial (expansionMapQ T E) g ∧ (∀ l, ‖z l‖ ≤ 1) ∧ (∀ l, residueOrZero (z l) = w l) ∧
      (∀ h', g (constantCoeff (expansionMapQ T E h')) = Desingularization.NonarchimedeanAnalysis.evalTsum z (expansionMapQ T E h')) ∧
      (∃ U : Matrix (Fin M) (Fin M) E.Q, (∀ a b, ‖U a b‖ ≤ 1) ∧
        ∀ a l, g ((A.map E.i) a l) = ∑ b, U a b * (A.map E.i) b l) ∧
      (∃ U : Matrix (Fin M) (Fin M) E.Q, (∀ a b, ‖U a b‖ ≤ 1) ∧
        ∀ a l, g.symm ((A.map E.i) a l) = ∑ b, U a b * (A.map E.i) b l) := by
  have hz : ∀ l, ∃ x : E.Q, ‖x‖ ≤ 1 ∧ residueOrZero x = w l := fun l => exists_residueOrZero_eq (w l)
  choose z hz1 hzw using hz
  have hzG : IsGenericIntegralPoint (E.i : P →+* E.Q) E.iso z := ⟨hz1, fun G hG => by
    rw [show (fun l => residueOrZero (z l)) = w from funext hzw]; exact hw G hG⟩
  obtain ⟨g, hgG, hgη, hgN⟩ := T.H.trans E z hz1
  have hGd : IsNormPreservingGradedTrivial (expansionMapQ T E) g.toRingEquiv := ⟨hgG, fun r c h' => hgN r c h'⟩
  obtain ⟨σ, hσiso, hσK, hση⟩ := exists_isometry_of_isGenericIntegralPoint hUE hR E hcard hinf hzG
  have hcomm : ∀ c : k, σ (algebraMap k E.Q c) = algebraMap k E.Q c := by
    intro c
    rw [← E.i.commutes c]
    exact hσK _ (T.le₁ (T.P₀_k c))
  let σ' : E.Q ≃ₐ[k] E.Q := AlgEquiv.ofRingEquiv (f := σ) hcomm
  let τ : E.Q ≃ₐ[k] E.Q := σ'.trans g.symm
  have hgs : ∀ y, ‖g.symm y‖ = ‖y‖ := fun y => norm_apply_eq_norm hGd.symm y
  have hτ : IsIsometryFixing (Set.range fun h' => E.i (η h')) τ := by
    refine ⟨fun x => ?_, ?_⟩
    · show ‖g.symm (σ x)‖ = ‖x‖
      rw [hgs, hσiso]
    · rintro _ ⟨h', rfl⟩
      show g.symm (σ (E.i (η h'))) = _
      rw [hση h', ← hgη ⟨h', trivial⟩]
      exact g.symm_apply_apply _
  have hW := hNu K P η n n' j T.toUltrametricSetting T.big hO M h A hOrthonormalFlag E τ hτ
  have hmap : (A.map fun x => τ (E.i x)) = (A.map E.i).map g.symm := by
    ext a l
    show g.symm (σ (E.i (A a l))) = g.symm (E.i (A a l))
    rw [hσK _ (hOrthonormalFlag.mem a l)]
  rw [hmap] at hW
  have hdetA : A.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular A (fun a l hal => hOrthonormalFlag.tri a l hal)]
    exact Finset.prod_ne_zero_iff.2 fun a _ => (hOrthonormalFlag.diag a).2
  have hB : (A.map E.i).det ≠ 0 := by
    rw [show A.map E.i = (E.i : P →+* E.Q).mapMatrix A from rfl, ← RingHom.map_det]
    exact (map_ne_zero _).2 hdetA
  obtain ⟨hU, hU'⟩ := exists_unitBall_matrix_of_isFrameDistLE g.toRingEquiv (norm_apply_eq_norm hGd) (A.map E.i) hB hW
  refine ⟨g.toRingEquiv, z, hGd, hz1, hzw, fun h' => ?_, hU, hU'⟩
  rw [expansionMapQ_apply, MvPowerSeries.constantCoeff_map, T.H.const h']
  exact hgη h'

end

end Desingularization.LogResolution.DeckTransformations.IntegralRestrictedSeries

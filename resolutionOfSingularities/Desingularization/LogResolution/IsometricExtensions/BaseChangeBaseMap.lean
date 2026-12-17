import Desingularization.LogResolution.IsometricExtensions.HomogeneousPolydiscTangent
import Desingularization.LogResolution.IsometricExtensions.SeriesComposition
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems.ConstantDisplacement

universe u
namespace Desingularization.LogResolution.FiberSystems.BaseChangeMap

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}

lemma hasBoundedCoeffs_baseMap (S : TangentModelData p ι t j) (hj : j ≤ n) (m : Fin j) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (DeckTransformations.baseMap S hj m) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_of_norm_coeff_le (fun _ => S.vc.contr _ _)

lemma baseMap_eq_map_of_isBaseChange (S : TangentModelData p ι t j) (hj : j ≤ n) (E : DeckTransformations.BigIsometricExtension k P) (S' : TangentModelData p (E.i.comp ι) t j)
    (h : DeckTransformations.IsBaseChange S E S') (m : Fin j) :
    DeckTransformations.baseMap S' hj m = map (E.i : P →+* E.Q) (DeckTransformations.baseMap S hj m) := by
  unfold DeckTransformations.baseMap
  rw [h.2 ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩
    ⟨t (Fin.castLE hj m), S'.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ rfl]
  ext J
  rw [MvPowerSeries.coeff_map]
  rfl

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma isPolydiscAutomorphism_X : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :=
  ⟨fun m => ⟨hasIntegralCoeffs_X m, by simp⟩, by rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_X]; simp⟩

variable [CompleteSpace P]

lemma isIntegralConstantCoeffLtOne_of_constantCoeff_eq_zero {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0) : IsIntegralConstantCoeffLtOne w :=
  fun m => ⟨(hw m).1, by rw [(hw m).2, norm_zero]; exact one_pos⟩

lemma evalTsum_subst {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0)
    {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.evalTsum a (subst w f) = Desingularization.NonarchimedeanAnalysis.evalTsum (mapPoint w a) f := by
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun m => (hw m).2)]
  exact Desingularization.LogResolution.FiberSystems.ConstantDisplacement.evalTsum_comp (isIntegralConstantCoeffLtOne_of_constantCoeff_eq_zero hw) ha hf

end

section
variable {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]

lemma forall_evalTsum_eq_iff_forall_evalTsum_subst_eq (w β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0)
    (hb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m))
    (hinj : ∀ a a' : Fin j → Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' → (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (β m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (β m)) → a = a')
    {a a' : Fin j → Q} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (ha' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a') :
    (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (w m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (w m)) ↔
      ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (subst w (β m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (subst w (β m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) := by
  simp only [evalTsum_subst hw ha (hb _), evalTsum_subst hw ha' (hb _)]
  constructor
  · intro h m
    have hpt : mapPoint w a = mapPoint w a' := funext h
    rw [hpt]
  · intro h m
    exact congrFun (hinj _ _ (inOpenUnitPolydisc_mapPoint (isIntegralConstantCoeffLtOne_of_constantCoeff_eq_zero hw) ha) (inOpenUnitPolydisc_mapPoint (isIntegralConstantCoeffLtOne_of_constantCoeff_eq_zero hw) ha') h) m

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}

lemma isDeckTransformation_X (S : TangentModelData p ι t j) (hj : j ≤ n) : DeckTransformations.IsDeckTransformation S hj (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :=
  ⟨isPolydiscAutomorphism_X, fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self _, fun r c h _ => by simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]⟩

end

end Desingularization.LogResolution.FiberSystems.BaseChangeMap

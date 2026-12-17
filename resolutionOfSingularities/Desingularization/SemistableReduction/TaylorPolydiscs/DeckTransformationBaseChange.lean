import Desingularization.SemistableReduction.TaylorPolydiscs.HomogeneousPolydiscDefs
import Desingularization.SemistableReduction.TaylorPolydiscs.IntegralMapToOpenPolydisc
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs.InvariantDisplacement

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.BaseChangeMaps

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}

lemma isBdd_baseMap (S : PowerSeriesModel p ι t j) (hj : j ≤ n) (m : Fin j) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (AffinoidFrames.baseMap S hj m) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_of_norm_coeff_le (fun _ => S.vc.contr _ _)

lemma baseMap_eq_map_of_isBaseChange (S : PowerSeriesModel p ι t j) (hj : j ≤ n) (E : AffinoidFrames.BigIsometricExtension k P) (S' : PowerSeriesModel p (E.i.comp ι) t j)
    (h : AffinoidFrames.IsBaseChange S E S') (m : Fin j) :
    AffinoidFrames.baseMap S' hj m = map (E.i : P →+* E.Q) (AffinoidFrames.baseMap S hj m) := by
  unfold AffinoidFrames.baseMap
  rw [h.2 ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩
    ⟨t (Fin.castLE hj m), S'.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ rfl]
  ext J
  rw [MvPowerSeries.coeff_map]
  rfl

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma isAut_X : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :=
  ⟨fun m => ⟨isIntegral_X m, by simp⟩, by rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_X]; simp⟩

variable [CompleteSpace P]

lemma isIntegralMapToOpenPolydisc_of_constantCoeff_eq_zero {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0) : IsIntegralMapToOpenPolydisc w :=
  fun m => ⟨(hw m).1, by rw [(hw m).2, norm_zero]; exact one_pos⟩

lemma evalAt_subst {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0)
    {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.evalTsum a (subst w f) = Desingularization.NonarchimedeanAnalysis.evalTsum (mapPoint w a) f := by
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun m => (hw m).2)]
  exact eval_subst (isIntegralMapToOpenPolydisc_of_constantCoeff_eq_zero hw) ha hf

end

section
variable {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]

lemma evalAt_eq_iff_evalAt_subst_eq (w β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0)
    (hb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m))
    (hinj : ∀ a a' : Fin j → Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' → (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (β m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (β m)) → a = a')
    {a a' : Fin j → Q} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (ha' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a') :
    (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (w m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (w m)) ↔
      ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (subst w (β m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (subst w (β m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) := by
  simp only [evalAt_subst hw ha (hb _), evalAt_subst hw ha' (hb _)]
  constructor
  · intro h m
    have hpt : mapPoint w a = mapPoint w a' := funext h
    rw [hpt]
  · intro h m
    exact congrFun (hinj _ _ (memOpenPolydisc_mapPoint (isIntegralMapToOpenPolydisc_of_constantCoeff_eq_zero hw) ha) (memOpenPolydisc_mapPoint (isIntegralMapToOpenPolydisc_of_constantCoeff_eq_zero hw) ha') h) m

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}

lemma isDeckTransformation_X (S : PowerSeriesModel p ι t j) (hj : j ≤ n) : AffinoidFrames.IsDeckTransformation S hj (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :=
  ⟨isAut_X, fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self _, fun r c h _ => by simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]⟩

end

end Desingularization.SemistableReduction.UniversalPolydiscs.BaseChangeMaps

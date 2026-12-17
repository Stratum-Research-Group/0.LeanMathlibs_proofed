import Desingularization.LogResolution.AdditivePolynomials.GaussPoint
import Desingularization.LogResolution.AdditivePolynomials.UltrametricSetting
open MvPowerSeries Topology
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.AnalyticFrames.BoundedSeriesSubring

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n n' j : ℕ}
  (T : Desingularization.LogResolution.DeckTransformations.UltrametricSetting p η n n' j)

lemma norm_baseCoords_le_one (i : Fin j) : ‖((T.u i : T.K') : P)‖ ≤ 1 :=
  (T.opb.2 0 (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)).2 i

lemma norm_coeff_baseSeries_le_one (i : Fin j) (I : Fin n ⊕ Fin n' →₀ ℕ) : ‖coeff I (T.st i)‖ ≤ 1 := by
  classical
  rw [T.st_eq, map_sub, coeff_C]
  split_ifs with hI
  · subst hI
    rw [coeff_zero_eq_constantCoeff_apply, T.constantCoeff_taylor, sub_self, norm_zero]
    exact zero_le_one
  · rw [sub_zero]
    exact (T.norm_coeff_taylor_le _ I).trans (norm_baseCoords_le_one T i)

lemma constantCoeff_baseSeries (i : Fin j) : constantCoeff (T.st i) = 0 := by
  rw [T.st_eq, map_sub, T.constantCoeff_taylor, constantCoeff_C, sub_self]

lemma hasSubst_baseSeries : HasSubst T.st := hasSubst_of_constantCoeff_zero (constantCoeff_baseSeries T)

noncomputable def substBaseSeries : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P :=
  RingHom.codRestrict (((MvPowerSeries.substAlgHom (hasSubst_baseSeries T)).comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).val).toRingHom)
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P) fun f => by
      show Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (MvPowerSeries.substAlgHom (hasSubst_baseSeries T) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
      rw [MvPowerSeries.substAlgHom_apply]; exact Desingularization.PolydiscAutomorphisms.SubstitutionInverse.hasBoundedCoeffs_subst_of_norm_coeff_le_one (norm_coeff_baseSeries_le_one T) (constantCoeff_baseSeries T) f.2

lemma coe_substBaseSeries (f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) : (substBaseSeries T f : MvPowerSeries (Fin n ⊕ Fin n') P) = subst T.st (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  show MvPowerSeries.substAlgHom (hasSubst_baseSeries T) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = _
  rw [MvPowerSeries.substAlgHom_apply]

noncomputable def taylorBdd : T.KK →+* Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P :=
  RingHom.codRestrict T.taylor (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P) fun x => ⟨‖(x : P)‖, T.norm_coeff_taylor_le x⟩

lemma coe_taylorBdd (x : T.KK) : (taylorBdd T x : MvPowerSeries (Fin n ⊕ Fin n') P) = T.taylor x := rfl

lemma norm_taylorBdd_le (x : T.KK) : ‖taylorBdd T x‖ ≤ ‖(x : P)‖ :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (T.norm_coeff_taylor_le x)

noncomputable def taylorBddOfEmbedding : K →+* Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P :=
  (taylorBdd T).comp (RingHom.codRestrict (η : K →+* P) T.KK T.L_le)

lemma taylorBddOfEmbedding_apply (g : K) : taylorBddOfEmbedding T g = taylorBdd T ⟨η g, T.L_le g⟩ := rfl

section
variable (hTay : Desingularization.LogResolution.FiberSystems.ExistsUniqueTaylorMap.{u} p)

instance instCharPK' : CharP T.K' p where
  cast_eq_zero_iff x := by
    rw [← CharP.cast_eq_zero_iff P p x, ← map_natCast T.K'.subtype x,
      map_eq_zero_iff _ Subtype.val_injective]

noncomputable def coeffFieldTaylor : T.K' →+* MvPowerSeries (Fin j) T.K' :=
  (hTay T.K' (Fin j) T.u T.opb).exists.choose

lemma isTaylorMap_coeffFieldTaylor : Desingularization.LogResolution.FiberSystems.IsTaylorMap T.u (coeffFieldTaylor T hTay) := (hTay T.K' (Fin j) T.u T.opb).exists.choose_spec

noncomputable def coeffFieldTaylorAmbient : T.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := (MvPowerSeries.map T.K'.subtype).comp (coeffFieldTaylor T hTay)

lemma coeff_coeffFieldTaylorAmbient (x : T.K') (I : Fin j →₀ ℕ) : coeff I (coeffFieldTaylorAmbient T hTay x) = ((coeff I (coeffFieldTaylor T hTay x) : T.K') : P) := by
  rw [coeffFieldTaylorAmbient, RingHom.comp_apply, coeff_map]; rfl

lemma norm_coeff_coeffFieldTaylorAmbient_le (x : T.K') (I : Fin j →₀ ℕ) : ‖coeff I (coeffFieldTaylorAmbient T hTay x)‖ ≤ ‖(x : P)‖ := by
  rw [coeff_coeffFieldTaylorAmbient]; exact (isTaylorMap_coeffFieldTaylor T hTay).le x I

lemma constantCoeff_coeffFieldTaylorAmbient (x : T.K') : constantCoeff (coeffFieldTaylorAmbient T hTay x) = x := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_coeffFieldTaylorAmbient, coeff_zero_eq_constantCoeff_apply,
    (isTaylorMap_coeffFieldTaylor T hTay).const]

lemma coeffFieldTaylorAmbient_baseCoords (i : Fin j) : coeffFieldTaylorAmbient T hTay (T.u i) = C ((T.u i : T.K') : P) + X i := by
  rw [coeffFieldTaylorAmbient, RingHom.comp_apply, (isTaylorMap_coeffFieldTaylor T hTay).gen, map_add, map_C, map_X]; rfl

noncomputable def coeffFieldTaylorBdd : T.K' →+* Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P :=
  RingHom.codRestrict (coeffFieldTaylorAmbient T hTay) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) fun x => ⟨‖(x : P)‖, norm_coeff_coeffFieldTaylorAmbient_le T hTay x⟩

lemma coe_coeffFieldTaylorBdd (x : T.K') : (coeffFieldTaylorBdd T hTay x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = coeffFieldTaylorAmbient T hTay x := rfl

lemma constantCoeff_subst_baseSeries (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : constantCoeff (subst T.st f) = constantCoeff f := by
  have h : f = C (constantCoeff f) + (f - C (constantCoeff f)) := by ring
  have hs := hasSubst_baseSeries T
  conv_lhs => rw [h]
  rw [← MvPowerSeries.substAlgHom_apply hs, map_add, MvPowerSeries.substAlgHom_apply, MvPowerSeries.substAlgHom_apply, subst_C, map_add,
    constantCoeff_C, constantCoeff_subst_eq_zero hs (constantCoeff_baseSeries T) (by rw [map_sub, constantCoeff_C, sub_self]),
    add_zero]

theorem taylor_eq_subst_coeffFieldTaylorAmbient (x : T.K') : T.taylor ⟨x, T.le₂ x.2⟩ = subst T.st (coeffFieldTaylorAmbient T hTay x) := by
  have hs := hasSubst_baseSeries T
  let φ₁ : T.K' →+* MvPowerSeries (Fin n ⊕ Fin n') P := T.taylor.comp (Subfield.inclusion T.le₂)
  let φ₂ : T.K' →+* MvPowerSeries (Fin n ⊕ Fin n') P := (MvPowerSeries.substAlgHom hs).toRingHom.comp (coeffFieldTaylorAmbient T hTay)
  have h := Desingularization.PolydiscAutomorphisms.SubstitutionInverse.ringHom_ext_of_isOrthonormalPBasis (Q := P) T.u T.opb φ₁ φ₂ (fun y => by
      show constantCoeff (T.taylor _) = constantCoeff (MvPowerSeries.substAlgHom hs (coeffFieldTaylorAmbient T hTay y))
      rw [T.constantCoeff_taylor, MvPowerSeries.substAlgHom_apply, constantCoeff_subst_baseSeries, constantCoeff_coeffFieldTaylorAmbient]; rfl) (fun i => by
      show T.taylor _ = MvPowerSeries.substAlgHom hs (coeffFieldTaylorAmbient T hTay (T.u i))
      rw [MvPowerSeries.substAlgHom_apply, coeffFieldTaylorAmbient_baseCoords, ← MvPowerSeries.substAlgHom_apply hs, map_add, MvPowerSeries.substAlgHom_apply,
        MvPowerSeries.substAlgHom_apply, subst_C, subst_X hs]
      have := T.st_eq i
      rw [this]; ring_nf; rfl)
  have := congrArg (fun φ => φ x) h
  simp only [φ₁, φ₂, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPowerSeries.substAlgHom_apply] at this
  exact this

end
end
end Desingularization.LogResolution.AnalyticFrames.BoundedSeriesSubring

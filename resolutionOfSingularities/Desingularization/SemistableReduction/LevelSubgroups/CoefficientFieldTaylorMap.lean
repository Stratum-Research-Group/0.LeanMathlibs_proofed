import Desingularization.SemistableReduction.LevelSubgroups.GaussPointsOfCardinality
import Desingularization.SemistableReduction.LevelSubgroups.AnalyticFrames
open MvPowerSeries Topology
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.SubstTaylorSubring

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n n' j : ℕ}
  (T : Desingularization.SemistableReduction.AffinoidFrames.TangentSetting p η n n' j)

lemma norm_baseCoords_le_one (i : Fin j) : ‖((T.u i : T.K') : P)‖ ≤ 1 :=
  (T.opb.2 0 (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)).2 i

lemma norm_coeff_toDisc_le_one (i : Fin j) (I : Fin n ⊕ Fin n' →₀ ℕ) : ‖coeff I (T.st i)‖ ≤ 1 := by
  classical
  rw [T.st_eq, map_sub, coeff_C]
  split_ifs with hI
  · subst hI
    rw [coeff_zero_eq_constantCoeff_apply, T.constantCoeff_taylor, sub_self, norm_zero]
    exact zero_le_one
  · rw [sub_zero]
    exact (T.norm_coeff_taylor_le _ I).trans (norm_baseCoords_le_one T i)

lemma constantCoeff_toDisc (i : Fin j) : constantCoeff (T.st i) = 0 := by
  rw [T.st_eq, map_sub, T.constantCoeff_taylor, constantCoeff_C, sub_self]

lemma hasSubst_toDisc : HasSubst T.st := hasSubst_of_constantCoeff_zero (constantCoeff_toDisc T)

noncomputable def substBounded : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P :=
  RingHom.codRestrict (((MvPowerSeries.substAlgHom (hasSubst_toDisc T)).comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).val).toRingHom)
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P) fun f => by
      show Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (MvPowerSeries.substAlgHom (hasSubst_toDisc T) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
      rw [MvPowerSeries.substAlgHom_apply]; exact Desingularization.PolydiscAutomorphisms.SubstitutionInverse.hasBoundedCoeffs_subst_of_norm_coeff_le_one (norm_coeff_toDisc_le_one T) (constantCoeff_toDisc T) f.2

lemma coe_substBounded (f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) : (substBounded T f : MvPowerSeries (Fin n ⊕ Fin n') P) = subst T.st (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  show MvPowerSeries.substAlgHom (hasSubst_toDisc T) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = _
  rw [MvPowerSeries.substAlgHom_apply]

noncomputable def ambientTaylorBounded : T.KK →+* Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P :=
  RingHom.codRestrict T.taylor (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P) fun x => ⟨‖(x : P)‖, T.norm_coeff_taylor_le x⟩

lemma coe_ambientTaylorBounded (x : T.KK) : (ambientTaylorBounded T x : MvPowerSeries (Fin n ⊕ Fin n') P) = T.taylor x := rfl

lemma norm_ambientTaylorBounded_le (x : T.KK) : ‖ambientTaylorBounded T x‖ ≤ ‖(x : P)‖ :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (T.norm_coeff_taylor_le x)

noncomputable def baseFieldTaylorBounded : K →+* Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P :=
  (ambientTaylorBounded T).comp (RingHom.codRestrict (η : K →+* P) T.KK T.L_le)

lemma baseFieldTaylorBounded_apply (g : K) : baseFieldTaylorBounded T g = ambientTaylorBounded T ⟨η g, T.L_le g⟩ := rfl

section
variable (hTay : Desingularization.SemistableReduction.UniversalPolydiscs.ExistsUniqueTaylorMap.{u} p)

instance instCharPK' : CharP T.K' p where
  cast_eq_zero_iff x := by
    rw [← CharP.cast_eq_zero_iff P p x, ← map_natCast T.K'.subtype x,
      map_eq_zero_iff _ Subtype.val_injective]

noncomputable def coeffFieldTaylor : T.K' →+* MvPowerSeries (Fin j) T.K' :=
  (hTay T.K' (Fin j) T.u T.opb).exists.choose

lemma isTaylorMap_coeffFieldTaylor : Desingularization.SemistableReduction.UniversalPolydiscs.IsTaylorMap T.u (coeffFieldTaylor T hTay) := (hTay T.K' (Fin j) T.u T.opb).exists.choose_spec

noncomputable def coeffFieldTaylorInAmbient : T.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := (MvPowerSeries.map T.K'.subtype).comp (coeffFieldTaylor T hTay)

lemma coeff_coeffFieldTaylorInAmbient (x : T.K') (I : Fin j →₀ ℕ) : coeff I (coeffFieldTaylorInAmbient T hTay x) = ((coeff I (coeffFieldTaylor T hTay x) : T.K') : P) := by
  rw [coeffFieldTaylorInAmbient, RingHom.comp_apply, coeff_map]; rfl

lemma norm_coeff_coeffFieldTaylorInAmbient_le (x : T.K') (I : Fin j →₀ ℕ) : ‖coeff I (coeffFieldTaylorInAmbient T hTay x)‖ ≤ ‖(x : P)‖ := by
  rw [coeff_coeffFieldTaylorInAmbient]; exact (isTaylorMap_coeffFieldTaylor T hTay).le x I

lemma constantCoeff_coeffFieldTaylorInAmbient (x : T.K') : constantCoeff (coeffFieldTaylorInAmbient T hTay x) = x := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_coeffFieldTaylorInAmbient, coeff_zero_eq_constantCoeff_apply,
    (isTaylorMap_coeffFieldTaylor T hTay).const]

lemma coeffFieldTaylorInAmbient_baseCoords (i : Fin j) : coeffFieldTaylorInAmbient T hTay (T.u i) = C ((T.u i : T.K') : P) + X i := by
  rw [coeffFieldTaylorInAmbient, RingHom.comp_apply, (isTaylorMap_coeffFieldTaylor T hTay).gen, map_add, map_C, map_X]; rfl

noncomputable def coeffFieldTaylorBounded : T.K' →+* Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P :=
  RingHom.codRestrict (coeffFieldTaylorInAmbient T hTay) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) fun x => ⟨‖(x : P)‖, norm_coeff_coeffFieldTaylorInAmbient_le T hTay x⟩

lemma coe_coeffFieldTaylorBounded (x : T.K') : (coeffFieldTaylorBounded T hTay x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = coeffFieldTaylorInAmbient T hTay x := rfl

lemma constantCoeff_subst_toDisc (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : constantCoeff (subst T.st f) = constantCoeff f := by
  have h : f = C (constantCoeff f) + (f - C (constantCoeff f)) := by ring
  have hs := hasSubst_toDisc T
  conv_lhs => rw [h]
  rw [← MvPowerSeries.substAlgHom_apply hs, map_add, MvPowerSeries.substAlgHom_apply, MvPowerSeries.substAlgHom_apply, subst_C, map_add,
    constantCoeff_C, constantCoeff_subst_eq_zero hs (constantCoeff_toDisc T) (by rw [map_sub, constantCoeff_C, sub_self]),
    add_zero]

theorem taylor_coeffField_eq_subst_toDisc (x : T.K') : T.taylor ⟨x, T.le₂ x.2⟩ = subst T.st (coeffFieldTaylorInAmbient T hTay x) := by
  have hs := hasSubst_toDisc T
  let φ₁ : T.K' →+* MvPowerSeries (Fin n ⊕ Fin n') P := T.taylor.comp (Subfield.inclusion T.le₂)
  let φ₂ : T.K' →+* MvPowerSeries (Fin n ⊕ Fin n') P := (MvPowerSeries.substAlgHom hs).toRingHom.comp (coeffFieldTaylorInAmbient T hTay)
  have h := Desingularization.PolydiscAutomorphisms.SubstitutionInverse.ringHom_ext_of_isOrthonormalPBasis (Q := P) T.u T.opb φ₁ φ₂ (fun y => by
      show constantCoeff (T.taylor _) = constantCoeff (MvPowerSeries.substAlgHom hs (coeffFieldTaylorInAmbient T hTay y))
      rw [T.constantCoeff_taylor, MvPowerSeries.substAlgHom_apply, constantCoeff_subst_toDisc, constantCoeff_coeffFieldTaylorInAmbient]; rfl) (fun i => by
      show T.taylor _ = MvPowerSeries.substAlgHom hs (coeffFieldTaylorInAmbient T hTay (T.u i))
      rw [MvPowerSeries.substAlgHom_apply, coeffFieldTaylorInAmbient_baseCoords, ← MvPowerSeries.substAlgHom_apply hs, map_add, MvPowerSeries.substAlgHom_apply,
        MvPowerSeries.substAlgHom_apply, subst_C, subst_X hs]
      have := T.st_eq i
      rw [this]; ring_nf; rfl)
  have := congrArg (fun φ => φ x) h
  simp only [φ₁, φ₂, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPowerSeries.substAlgHom_apply] at this
  exact this

end
end
end Desingularization.SemistableReduction.AnalyticFrames.SubstTaylorSubring

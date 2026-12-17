import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.PolynomialToMvPolynomial
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.AnalyticFrame
open MvPowerSeries Topology
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedSeriesAlgebra

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n n' j : ℕ}
  (T : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReductionSetting p η n n' j)

lemma norm_unit_le (i : Fin j) : ‖((T.u i : T.K') : P)‖ ≤ 1 :=
  (T.opb.2 0 (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)).2 i

lemma substSeries_intCast (i : Fin j) (I : Fin n ⊕ Fin n' →₀ ℕ) : ‖coeff I (T.st i)‖ ≤ 1 := by
  classical
  rw [T.st_eq, map_sub, coeff_C]
  split_ifs with hI
  · subst hI
    rw [coeff_zero_eq_constantCoeff_apply, T.taylorExpansion_coeff, sub_self, norm_zero]; exact zero_le_one
  · rw [sub_zero]
    exact (T.taylorExpansion_le _ I).trans (norm_unit_le T i)

lemma substSeries_C (i : Fin j) : constantCoeff (T.st i) = 0 := by
  rw [T.st_eq, map_sub, T.taylorExpansion_coeff, constantCoeff_C, sub_self]

lemma hasSubst_substSeries : HasSubst T.st := hasSubst_of_constantCoeff_zero (substSeries_C T)

noncomputable def structureMapRing : bounded (Fin j) P →+* bounded (Fin n ⊕ Fin n') P :=
  RingHom.codRestrict (((substAlgHom (hasSubst_substSeries T)).comp (bounded (Fin j) P).val).toRingHom)
    (bounded (Fin n ⊕ Fin n') P) fun f => by
      show IsBounded (substAlgHom (hasSubst_substSeries T) (f : series j P))
      rw [substAlgHom_apply]; exact hasBoundedCoeffs_subst_of_integral (substSeries_intCast T) (substSeries_C T) f.2

lemma coe_sectionHom (f : bounded (Fin j) P) : (structureMapRing T f : MvPowerSeries (Fin n ⊕ Fin n') P) = subst T.st (f : series j P) := by
  show substAlgHom (hasSubst_substSeries T) (f : series j P) = _
  rw [substAlgHom_apply]

noncomputable def comparisonMapRing : T.KK →+* bounded (Fin n ⊕ Fin n') P :=
  RingHom.codRestrict T.taylorExpansion (bounded (Fin n ⊕ Fin n') P) fun x => ⟨‖(x : P)‖, T.taylorExpansion_le x⟩

lemma coe_ringHom (x : T.KK) : (comparisonMapRing T x : MvPowerSeries (Fin n ⊕ Fin n') P) = T.taylorExpansion x := rfl

lemma norm_ringHom_le (x : T.KK) : ‖comparisonMapRing T x‖ ≤ ‖(x : P)‖ :=
  supNorm_le (norm_nonneg _) (T.taylorExpansion_le x)

noncomputable def comparisonMapField : K →+* bounded (Fin n ⊕ Fin n') P :=
  (comparisonMapRing T).comp (RingHom.codRestrict (η : K →+* P) T.KK T.L_le)

lemma fieldHom_apply (g : K) : comparisonMapField T g = comparisonMapRing T ⟨η g, T.L_le g⟩ := rfl

section
variable (hTay : Desingularization.SemistableReduction.RegularModels.HullDynamics.taylorExpansion.{u} p)

instance instCharPExtensionField : CharP T.K' p where
  cast_eq_zero_iff x := by
    rw [← CharP.cast_eq_zero_iff P p x, ← map_natCast T.K'.subtype x,
      map_eq_zero_iff _ Subtype.val_injective]

noncomputable def truncationField : T.K' →+* MvPowerSeries (Fin j) T.K' :=
  (hTay T.K' (Fin j) T.u T.opb).exists.choose

lemma tateAlgebra_spec : Desingularization.SemistableReduction.RegularModels.HullDynamics.IsTaylorSeries T.u (truncationField T hTay) := (hTay T.K' (Fin j) T.u T.opb).exists.choose_spec

noncomputable def taylorExpansionPolynomial : T.K' →+* series j P := (MvPowerSeries.map T.K'.subtype).comp (truncationField T hTay)

lemma coeff_taylor (x : T.K') (I : Fin j →₀ ℕ) : coeff I (taylorExpansionPolynomial T hTay x) = ((coeff I (truncationField T hTay x) : T.K') : P) := by
  rw [taylorExpansionPolynomial, RingHom.comp_apply, coeff_map]; rfl

lemma degree_taylorPolynomial_le (x : T.K') (I : Fin j →₀ ℕ) : ‖coeff I (taylorExpansionPolynomial T hTay x)‖ ≤ ‖(x : P)‖ := by
  rw [coeff_taylor]; exact (tateAlgebra_spec T hTay).le x I

lemma coeff_taylorPolynomial (x : T.K') : constantCoeff (taylorExpansionPolynomial T hTay x) = x := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_taylor, coeff_zero_eq_constantCoeff_apply,
    (tateAlgebra_spec T hTay).const]

lemma isUnit_taylorPolynomial (i : Fin j) : taylorExpansionPolynomial T hTay (T.u i) = C ((T.u i : T.K') : P) + X i := by
  rw [taylorExpansionPolynomial, RingHom.comp_apply, (tateAlgebra_spec T hTay).gen, map_add, map_C, map_X]; rfl

noncomputable def taylorExpansionValuationRing : T.K' →+* bounded (Fin j) P :=
  RingHom.codRestrict (taylorExpansionPolynomial T hTay) (bounded (Fin j) P) fun x => ⟨‖(x : P)‖, degree_taylorPolynomial_le T hTay x⟩

lemma coe_taylorExpansion (x : T.K') : (taylorExpansionValuationRing T hTay x : series j P) = taylorExpansionPolynomial T hTay x := rfl

lemma constantCoeff_subst_substSeries (f : series j P) : constantCoeff (subst T.st f) = constantCoeff f := by
  have h : f = C (constantCoeff f) + (f - C (constantCoeff f)) := by ring
  have hs := hasSubst_substSeries T
  conv_lhs => rw [h]
  rw [← substAlgHom_apply hs, map_add, substAlgHom_apply, substAlgHom_apply, subst_C, map_add,
    constantCoeff_C, constantCoeff_subst_eq_zero hs (substSeries_C T) (by rw [map_sub, constantCoeff_C, sub_self]),
    add_zero]

theorem maps_compatible (x : T.K') : T.taylorExpansion ⟨x, T.le₂ x.2⟩ = subst T.st (taylorExpansionPolynomial T hTay x) := by
  have hs := hasSubst_substSeries T
  let φ₁ : T.K' →+* MvPowerSeries (Fin n ⊕ Fin n') P := T.taylorExpansion.comp (Subfield.inclusion T.le₂)
  let φ₂ : T.K' →+* MvPowerSeries (Fin n ⊕ Fin n') P := (substAlgHom hs).toRingHom.comp (taylorExpansionPolynomial T hTay)
  have h := ringHom_eq_of_pullback (Q := P) T.u T.opb φ₁ φ₂ (fun y => by
      show constantCoeff (T.taylorExpansion _) = constantCoeff (substAlgHom hs (taylorExpansionPolynomial T hTay y))
      rw [T.taylorExpansion_coeff, substAlgHom_apply, constantCoeff_subst_substSeries, coeff_taylorPolynomial]; rfl) (fun i => by
      show T.taylorExpansion _ = substAlgHom hs (taylorExpansionPolynomial T hTay (T.u i))
      rw [substAlgHom_apply, isUnit_taylorPolynomial, ← substAlgHom_apply hs, map_add, substAlgHom_apply,
        substAlgHom_apply, subst_C, subst_X hs]
      have := T.st_eq i
      rw [this]; ring_nf; rfl)
  have := congrArg (fun φ => φ x) h
  simp only [φ₁, φ₂, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    substAlgHom_apply] at this
  exact this

end
end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedSeriesAlgebra

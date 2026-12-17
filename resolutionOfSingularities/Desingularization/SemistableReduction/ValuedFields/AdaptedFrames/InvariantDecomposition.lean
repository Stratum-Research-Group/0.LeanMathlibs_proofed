import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.LocalRestriction
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TorsorAction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  {hj : j ≤ n} (Y : ChartDatum p η t j hj .top) (U : UnitData k p η j)

lemma generator_mem_invariants (g : series j Y.P₀) (f : Y.O) (hf : (f : series n Y.P₀) = chartLift hj g) : Y.ξ f ∈ Y.Kj := by
  rw [Y.Kj_eq]
  exact (le_sup_right : _ ≤ Y.T.K' ⊔ _) (Subfield.subset_closure ⟨f, g, hf, rfl⟩)

lemma invariants_le {x : P} (hx : x ∈ U.K') : x ∈ U.AA := U.aff.2.2.1 hx

lemma hasBoundedCoeffs_of_lift {g : series j Y.P₀} {f : Y.O} (hf : (f : series n Y.P₀) = chartLift hj g) : IsBounded g := by
  obtain ⟨C, hC⟩ := (Y.O_eq f).1 f.2
  exact ⟨C, fun d => by rw [← coeff_liftVars_map hj g d, ← hf]; exact hC _⟩

noncomputable def invariantOrbit {g : series j Y.P₀} (hg : IsBounded g) : Y.O := ⟨chartLift hj g, (Y.O_eq _).2 (hasBoundedCoeffs_lift hj hg)⟩

lemma coe_toIntegers {g : series j Y.P₀} (hg : IsBounded g) : (invariantOrbit Y hg : series n Y.P₀) = chartLift hj g := rfl

lemma generator_injective {f f' : Y.O} (h : Y.ξ f = Y.ξ f') : f = f' := by
  have h1 := Y.ξ_iso (f - f')
  rw [RingHom.map_sub, h, sub_self, norm_zero] at h1
  have hb : IsBounded ((f - f' : Y.O) : series n Y.P₀) := (Y.O_eq _).1 (f - f').2
  exact sub_eq_zero.1 (Subtype.ext (eq_zero_of_supNorm_eq_zero hb h1.symm))

lemma algebraicClosure_eq (F : OrthogonalFrame Y.T.toReductionSetting) (hUF : U.EquivData Y.T.toReductionSetting F) : actionClosure U.K' (localRestriction η) = U.AA := by
  apply SetLike.coe_injective
  rw [hUF.AA]
  show closure (Combination U.K' (localRestriction η) : Set P) = _
  rw [linearCombinations_eq_closure, hUF.K']
  unfold ReductionSetting.ambientAlgebra
  congr 3

lemma invariants_eq (F : OrthogonalFrame Y.T.toReductionSetting) (hUF : U.EquivData Y.T.toReductionSetting F) (hTop : Y.Kj = Y.T.K') :
    Y.Kj = U.K' := by rw [hTop, hUF.K']

variable {Y U}

def degreeOverField (hK : Y.Kj = U.K') (d : Y.Kj ≃+* Y.Kj) : U.K' ≃+* U.K' :=
  ((RingEquiv.subfieldCongr hK).symm.trans d).trans (RingEquiv.subfieldCongr hK)

lemma decomposition_apply (hK : Y.Kj = U.K') (d : Y.Kj ≃+* Y.Kj) (x : U.K') (x' : Y.Kj) (hx : (x' : P) = x) :
    (degreeOverField hK d x : P) = d x' := by
  have : (RingEquiv.subfieldCongr hK).symm x = x' := Subtype.ext hx.symm
  simp only [degreeOverField, RingEquiv.trans_apply, this]; rfl

lemma decomposition_symm_apply (hK : Y.Kj = U.K') (d : Y.Kj ≃+* Y.Kj) (x : U.K') (x' : Y.Kj)
    (hx : (x' : P) = x) : ((degreeOverField hK d).symm x : P) = d.symm x' := by
  have : (RingEquiv.subfieldCongr hK).symm x = x' := Subtype.ext hx.symm
  simp only [degreeOverField, RingEquiv.symm_trans_apply, RingEquiv.symm_symm, this]; rfl

lemma isometry_decomposition (hK : Y.Kj = U.K') (d : Y.Kj ≃+* Y.Kj)
    (h3 : ∀ (r : ℕ) (c : Fin r → Y.Kj) (h : Fin r → Y.S.M),
      ‖∑ s, (d (c s) : P) * η (h s)‖ = ‖∑ s, (c s : P) * η (h s)‖) :
    IsIsomorphic (L := localRestriction η) (degreeOverField hK d : U.K' →+* U.K') ∧ IsIsomorphic (L := localRestriction η) ((degreeOverField hK d).symm : U.K' →+* U.K') := by
  constructor
  · refine isometry_of_mem (S := Y.S) _ fun r c h => ?_
    have := h3 r (fun s => (RingEquiv.subfieldCongr hK).symm (c s)) h
    have e1 : ∀ s, (degreeOverField hK d (c s) : P) = d ((RingEquiv.subfieldCongr hK).symm (c s)) :=
      fun s => decomposition_apply hK d (c s) _ rfl
    simp only [RingEquiv.coe_toRingHom, e1]; exact this
  · refine isometry_of_mem (S := Y.S) _ fun r c h => ?_
    have := h3 r (fun s => d.symm ((RingEquiv.subfieldCongr hK).symm (c s))) h
    simp only [RingEquiv.apply_symm_apply] at this
    have e1 : ∀ s, ((degreeOverField hK d).symm (c s) : P) = d.symm ((RingEquiv.subfieldCongr hK).symm (c s)) :=
      fun s => decomposition_symm_apply hK d (c s) _ rfl
    simp only [RingEquiv.coe_toRingHom, e1]; exact this.symm

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TorsorAction

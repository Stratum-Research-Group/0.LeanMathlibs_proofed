import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.IntegralEmbedding
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ValuedDerivation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : UnitData k p η j)

noncomputable def mapHom (h : P →+* P) (hh : ∀ x, ‖h x‖ = ‖x‖) : U.O →+* U.O :=
  RingHom.codRestrict ((MvPowerSeries.map h).comp U.O.toSubring.subtype) U.O fun f => by
    refine (U.O_eq _).2 ?_
    obtain ⟨C₀, hC⟩ := (U.O_eq _).1 f.2
    exact ⟨C₀, fun I => by simp only [RingHom.coe_comp, Function.comp_apply, coeff_map, hh]; exact hC I⟩

lemma homMap_coe (h : P →+* P) (hh : ∀ x, ‖h x‖ = ‖x‖) (f : U.O) :
    (mapHom U h hh f : series j P) = map h (f : series j P) := rfl

noncomputable def substitution (σ : Fin j → series j P) (hσ : IsAutomorphism σ) (h0 : ∀ i, constantCoeff (σ i) = 0) :
    U.O →+* U.O :=
  RingHom.codRestrict ((substAlgHom (R := P) (hasSubst_of_constantCoeff_zero h0)).toRingHom.comp
    U.O.toSubring.subtype) U.O fun f => by
    refine (U.O_eq _).2 ?_
    have hA : IsAdmissible 1 σ := fun m => ⟨(hσ.1 m).1, (hσ.1 m).2.le⟩
    have := hasBoundedCoeffs_comp hA zero_le_one le_rfl ((U.O_eq _).1 f.2)
    rw [comp_eq_subst h0] at this
    convert this using 1
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      coe_substAlgHom]
    rfl

lemma subst_coe (σ : Fin j → series j P) (hσ : IsAutomorphism σ) (h0 : ∀ i, constantCoeff (σ i) = 0) (f : U.O) :
    (substitution U σ hσ h0 f : series j P) = subst σ (f : series j P) := by
  simp [substitution]

noncomputable def translationSquared (h : P →+* P) (hh : ∀ x, ‖h x‖ = ‖x‖) (σ : Fin j → series j P) (hσ : IsAutomorphism σ)
    (h0 : ∀ i, constantCoeff (σ i) = 0) : U.K' →+* U.O :=
  (substitution U σ hσ h0).comp ((mapHom U h hh).comp U.taylorExpansion)

variable {U}

lemma taylorTwo_coe {h : P →+* P} {hh : ∀ x, ‖h x‖ = ‖x‖} {σ : Fin j → series j P} {hσ : IsAutomorphism σ}
    {h0 : ∀ i, constantCoeff (σ i) = 0} (a : U.K') :
    (translationSquared U h hh σ hσ h0 a : series j P) = subst σ (map h (U.taylorExpansion a : series j P)) := by
  simp [translationSquared, subst_coe, homMap_coe]

lemma taylorTwo_unit {h : P →+* P} {hh : ∀ x, ‖h x‖ = ‖x‖} {σ : Fin j → series j P} {hσ : IsAutomorphism σ}
    {h0 : ∀ i, constantCoeff (σ i) = 0} (i : Fin j) :
    (translationSquared U h hh σ hσ h0 (U.u i) : series j P) = C (h (U.u i)) + σ i := by
  rw [taylorTwo_coe, U.taylorExpansion_unit, map_add, map_C, map_X, subst_add (hasSubst_of_constantCoeff_zero h0), subst_C,
    subst_X (hasSubst_of_constantCoeff_zero h0)]

lemma taylorTwo_constCoeff {h : P →+* P} {hh : ∀ x, ‖h x‖ = ‖x‖} {σ : Fin j → series j P} {hσ : IsAutomorphism σ}
    {h0 : ∀ i, constantCoeff (σ i) = 0} (c : P) (hc : c ∈ U.P₀) :
    (translationSquared U h hh σ hσ h0 ⟨c, U.le₁ hc⟩ : series j P) = C (h c) := by
  rw [taylorTwo_coe, taylor_constCoeff U c hc, map_C, subst_C]

lemma smul_taylor {h : P ≃ₐ[k] P} {H : U.OO ≃+* U.OO} {σ : Fin j → series j P} (hact : U.IsAction h H σ)
    (hh : ∀ x, ‖(h : P →+* P) x‖ = ‖x‖) (a : U.K') :
    H (U.jO (U.taylorExpansion a)) = U.jO (translationSquared U (h : P →+* P) hh σ hact.2.2.1 hact.2.2.2.1 a) :=
  hact.2.2.2.2 _ _ (taylorTwo_coe a)

lemma supNorm_taylorTwo {h : P ≃ₐ[k] P} {H : U.OO ≃+* U.OO} {σ : Fin j → series j P} (hact : U.IsAction h H σ)
    (hh : ∀ x, ‖(h : P →+* P) x‖ = ‖x‖) (a : U.K') :
    supNorm (translationSquared U (h : P →+* P) hh σ hact.2.2.1 hact.2.2.2.1 a : series j P) = ‖(a : P)‖ := by
  rw [← norm_integralEmbedding, ← smul_taylor hact hh, hact.1, norm_integralEmbedding, supNorm_taylor]

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ValuedDerivation

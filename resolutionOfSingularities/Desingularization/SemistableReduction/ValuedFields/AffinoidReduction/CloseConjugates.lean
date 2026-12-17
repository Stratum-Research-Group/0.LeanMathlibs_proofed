import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.PerfectDecomposition
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
import Desingularization.SemistableReduction.ValuedFields.HahnSeriesFields.GradedPieceRoots
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.PartialDerivatives
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

variable {p : ℕ} [hp : Fact p.Prime]

lemma isIso_of_close {Q : Type u} [NormedField Q] [IsUltrametricDist Q] (g : Q → Q)
    (hg : ∀ x : Q, x ≠ 0 → ‖g x - x‖ < ‖x‖) (h0 : g 0 = 0) (x : Q) : ‖g x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · rw [hx, h0]
  have h := hg x hx
  apply le_antisymm
  · have := IsUltrametricDist.norm_add_le_max x (g x - x)
    rw [add_sub_cancel] at this
    exact this.trans (max_le le_rfl h.le)
  · by_contra hlt
    push Not at hlt
    have := IsUltrametricDist.norm_add_le_max (g x) (x - g x)
    rw [add_sub_cancel, norm_sub_rev] at this
    rcases le_max_iff.1 this with h' | h'
    · exact absurd hlt (not_lt.2 h')
    · exact absurd h (not_lt.2 h')

lemma const_comp {j : ℕ} {Q : Type u} [NormedField Q] (τ : Fin j → series j Q) (f : series j Q) :
    constantCoeff (comparison τ f) = evalAt (fun m => constantCoeff (τ m)) f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_comp, evalAt]
  congr 1; funext I
  congr 1
  rw [monomialSet, coeff_zero_eq_constantCoeff_apply, Finsupp.prod, map_prod, Finsupp.prod]
  simp only [map_pow]

lemma const_comp_restrict {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] (a : Fin j → Q)
    (f : series j Q) : constantCoeff (comparison (recenter a) f) = evalAt a f := by
  rw [const_comp]; congr 1; funext m
  simp [recenter]

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]
  {j : ℕ} (K' : Subfield P) (u : Fin j → K') (tay' : K' →+* series j P)

theorem all_conjugates [CharP Q p] [IsAlgClosed Q] (hQs : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete Q) (hu : decomposition p u)
    (hc : ∀ x, constantCoeff (tay' x) = x) (hu' : ∀ m, tay' (u m) = C (u m : P) + X m)
    (hle : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖(x : P)‖) (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖)
    (a : Fin j → Q) (ha : IsInDomain a) :
    ∃ g : Q ≃+* Q, (∀ x, ‖g x‖ = ‖x‖) ∧
      ∀ x : K', comparison (recenter a) (map i (tay' x)) = map (g : Q →+* Q) (map i (tay' x)) := by
  have := completeSpace_of_sphericallyComplete hQs
  obtain ⟨ρ, h0, h1, hra⟩ := exists_radius ha
  have hB : ∀ x, IsBounded (map i (tay' x)) := fun x =>
    ⟨‖(x : P)‖, fun I => by rw [coeff_map, hi]; exact hle x I⟩
  let T : K' →+* bounded (Fin j) Q := ((map i).comp tay').codRestrict (bounded (Fin j) Q) hB
  let φ : K' →+* Q := (evalHom a ha).toRingHom.comp T
  have hφ : ∀ x, φ x = evalAt a (map i (tay' x)) := fun x => rfl
  have hclose : ∀ x : K', x ≠ 0 → ‖φ x - i x‖ < ‖(x : P)‖ := by
    intro x hx
    have hx' : (x : P) ≠ 0 := by simpa using hx
    rw [hφ, ← eval_C a (i x), ← eval_sub ha (hB x) (hasBoundedCoeffs_C _)]
    have hF : filtration ρ ‖(x : P)‖ 1 (map i (tay' x) - C (i x)) := by
      intro J
      by_cases hJ : J = 0
      · subst hJ
        rw [map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
          constantCoeff_C, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
          coeff_zero_eq_constantCoeff_apply, hc, sub_self, norm_zero]
        exact mul_nonneg (norm_nonneg _) (pow_nonneg h0 _)
      · have hd : 1 - J.degree = 0 := by
          have : J.degree ≠ 0 := fun h => hJ ((Finsupp.degree_eq_zero_iff J).1 h)
          omega
        rw [hd, pow_zero, mul_one, map_sub, coeff_map, coeff_C, if_neg hJ, sub_zero, hi]
        exact hle x J
    refine (norm_evalAt_of_mem_filtration h0 h1.le hra (norm_nonneg _) hF).trans_lt ?_
    rw [pow_one]
    exact mul_lt_of_lt_one_right (norm_pos_iff.2 hx') h1
  let f := i.comp K'.subtype
  let e := f.rangeRestrictFieldEquiv
  let σ : f.fieldRange →+* Q := φ.comp e.symm.toRingHom
  have he : ∀ x : K', ((e x : f.fieldRange) : Q) = i x := fun x => rfl
  have hσ : ∀ x : K', σ (e x) = φ x := fun x => by
    show φ (e.symm (e x)) = φ x
    rw [RingEquiv.symm_apply_apply]
  obtain ⟨g, hg, hgL⟩ := Desingularization.SemistableReduction.RegularModels.GeometricFields.exists_root_of_nested Q hQs f.fieldRange σ (by
    intro y hy
    obtain ⟨x, rfl⟩ := e.surjective y
    have hx : x ≠ 0 := fun h => hy (by rw [h, map_zero])
    rw [hσ, he, hi]
    exact hclose x hx)
  have hgi : ∀ x : K', g (i x) = φ x := fun x => by
    have := hgL (e x); rw [he, hσ] at this; exact this
  refine ⟨g, isIso_of_close g hg (map_zero g), fun x => ?_⟩
  let F₁ : K' →+* series j Q := (comparisonHom (isAdmissible_recenter h1.le hra) h0 h1).toRingHom.comp T
  let F₂ : K' →+* series j Q := ((map (g : Q →+* Q)).comp (map i)).comp tay'
  have hF : F₁ = F₂ := by
    refine hom_ext_of_decomposition (p := p) hu F₁ F₂ (fun y => ?_) (fun m => ?_)
    · show constantCoeff (comparison (recenter a) (map i (tay' y))) = constantCoeff (map (g : Q →+* Q) (map i (tay' y)))
      rw [const_comp_restrict, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_map,
        coeff_zero_eq_constantCoeff_apply, hc]
      exact (hgi y).symm
    · show comparison (recenter a) (map i (tay' (u m))) = map (g : Q →+* Q) (map i (tay' (u m)))
      rw [hu', map_add, map_add, map_C, map_C, map_X, map_X,
        comp_add (isAdmissible_recenter h1.le hra) h0 h1 (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X m), comp_C, comp_X]
      have hgu : g (i (u m)) = i (u m) + a m := by
        rw [hgi, hφ, hu', map_add, map_C, map_X, eval_add ha (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X m), eval_C,
          eval_X]
      rw [RingHom.coe_coe, hgu, recenter, map_add]
      abel
  exact congrArg (fun F : K' →+* series j Q => F x) hF
end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.PartialDerivatives

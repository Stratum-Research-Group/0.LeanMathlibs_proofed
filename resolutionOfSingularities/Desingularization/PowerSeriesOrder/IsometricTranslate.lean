import Desingularization.PowerSeriesOrder.SpansOverPthPowers
import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.HahnEmbedding.LeadingTermGraph
open MvPowerSeries

universe u
namespace Desingularization.FiniteGeneration.FormalPartialDerivatives
open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {p : ℕ} [hp : Fact p.Prime]

lemma norm_eq_of_norm_sub_lt {Q : Type u} [NormedField Q] [IsUltrametricDist Q] (g : Q → Q)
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

lemma constantCoeff_comp {j : ℕ} {Q : Type u} [NormedField Q] (τ : Fin j → PolydiscSeries j Q) (f : PolydiscSeries j Q) :
    constantCoeff (comp τ f) = evalTsum (fun m => constantCoeff (τ m)) f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_comp, evalTsum]
  congr 1
  funext I
  congr 1
  rw [monomialSubst, coeff_zero_eq_constantCoeff_apply, Finsupp.prod, map_prod, Finsupp.prod]
  simp only [map_pow]

lemma constantCoeff_comp_translateSubst {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] (a : Fin j → Q)
    (f : PolydiscSeries j Q) : constantCoeff (comp (translateSubst a) f) = evalTsum a f := by
  rw [constantCoeff_comp]
  congr 1
  funext m
  simp [translateSubst]

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]
  {j : ℕ} (K' : Subfield P) (u : Fin j → K') (tay' : K' →+* PolydiscSeries j P)

theorem exists_isometry_comp_translateSubst_eq_map [CharP Q p] [IsAlgClosed Q] (hQs : Desingularization.AbsorbingWords.SphericallyComplete Q) (hu : SpansOverPthPowers p u)
    (hc : ∀ x, constantCoeff (tay' x) = x) (hu' : ∀ m, tay' (u m) = C (u m : P) + X m)
    (hle : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖(x : P)‖) (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖)
    (a : Fin j → Q) (ha : InOpenUnitPolydisc a) :
    ∃ g : Q ≃+* Q, (∀ x, ‖g x‖ = ‖x‖) ∧
      ∀ x : K', comp (translateSubst a) (map i (tay' x)) = map (g : Q →+* Q) (map i (tay' x)) := by
  have := completeSpace_of_sphericallyComplete hQs
  obtain ⟨ρ, h0, h1, hra⟩ := exists_lt_one_forall_norm_le ha
  have hB : ∀ x, HasBoundedCoeffs (map i (tay' x)) := fun x =>
    ⟨‖(x : P)‖, fun I => by rw [coeff_map, hi]; exact hle x I⟩
  let T : K' →+* boundedSeries (Fin j) Q := ((map i).comp tay').codRestrict (boundedSeries (Fin j) Q) hB
  let φ : K' →+* Q := (evalAlgHom a ha).toRingHom.comp T
  have hφ : ∀ x, φ x = evalTsum a (map i (tay' x)) := fun x => rfl
  have hclose : ∀ x : K', x ≠ 0 → ‖φ x - i x‖ < ‖(x : P)‖ := by
    intro x hx
    have hx' : (x : P) ≠ 0 := by simpa using hx
    rw [hφ, ← evalTsum_C a (i x), ← evalTsum_sub ha (hB x) (hasBoundedCoeffs_C _)]
    have hF : IsCoeffBoundedPow ρ ‖(x : P)‖ 1 (map i (tay' x) - C (i x)) := by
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
    refine (norm_evalTsum_le_of_isCoeffBoundedPow h0 h1.le hra (norm_nonneg _) hF).trans_lt ?_
    rw [pow_one]
    exact mul_lt_of_lt_one_right (norm_pos_iff.2 hx') h1
  let f := i.comp K'.subtype
  let e := f.rangeRestrictFieldEquiv
  let σ : f.fieldRange →+* Q := φ.comp e.symm.toRingHom
  have he : ∀ x : K', ((e x : f.fieldRange) : Q) = i x := fun x => rfl
  have hσ : ∀ x : K', σ (e x) = φ x := fun x => by
    show φ (e.symm (e x)) = φ x
    rw [RingEquiv.symm_apply_apply]
  obtain ⟨g, hg, hgL⟩ := Desingularization.AbsorbingWords.smallEmbeddingExtendsToRingEquiv Q hQs f.fieldRange σ (by
    intro y hy
    obtain ⟨x, rfl⟩ := e.surjective y
    have hx : x ≠ 0 := fun h => hy (by rw [h, map_zero])
    rw [hσ, he, hi]
    exact hclose x hx)
  have hgi : ∀ x : K', g (i x) = φ x := fun x => by
    have := hgL (e x)
    rw [he, hσ] at this
    exact this
  refine ⟨g, norm_eq_of_norm_sub_lt g hg (map_zero g), fun x => ?_⟩
  let F₁ : K' →+* PolydiscSeries j Q := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.substAlgHom (isAdmissibleSubst_translateSubst h1.le hra) h0 h1).toRingHom.comp T
  let F₂ : K' →+* PolydiscSeries j Q := ((map (g : Q →+* Q)).comp (map i)).comp tay'
  have hF : F₁ = F₂ := by
    refine ringHom_ext_of_spansOverPthPowers (p := p) hu F₁ F₂ (fun y => ?_) (fun m => ?_)
    · show constantCoeff (comp (translateSubst a) (map i (tay' y))) =
        constantCoeff (map (g : Q →+* Q) (map i (tay' y)))
      rw [constantCoeff_comp_translateSubst, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_map,
        coeff_zero_eq_constantCoeff_apply, hc]
      exact (hgi y).symm
    · show comp (translateSubst a) (map i (tay' (u m))) = map (g : Q →+* Q) (map i (tay' (u m)))
      rw [hu', map_add, map_add, map_C, map_C, map_X, map_X,
        comp_add (isAdmissibleSubst_translateSubst h1.le hra) h0 h1 (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X m), comp_C, comp_X]
      have hgu : g (i (u m)) = i (u m) + a m := by
        rw [hgi, hφ, hu', map_add, map_C, map_X, evalTsum_add ha (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X m), evalTsum_C,
          evalTsum_X]
      rw [RingHom.coe_coe, hgu, translateSubst, map_add]
      abel
  exact congrArg (fun F : K' →+* PolydiscSeries j Q => F x) hF
end

end Desingularization.FiniteGeneration.FormalPartialDerivatives

import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.WeightedGaussCompletion.IsometricClosureExtension
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AffinoidFrames MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Cardinal

universe u

namespace Desingularization.SemistableReduction.AdditivePolynomials.GaussPointIsometry

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n j m : ℕ}

lemma norm_apply_eq {g : P ≃ₐ[k] P} (hg : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g) (x : P) : ‖g x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have h := hg x hx
  have e : g x = x + (g x - x) := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt h), max_eq_left h.le]

lemma exists_algEquiv_map_eq_evalAt_expansion (T : HullSetting p η n 0 j m) {z : Fin m → P} (hz : ∀ l, ‖z l‖ ≤ 1) :
    ∃ g : P ≃ₐ[k] P, Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g ∧ ∀ h : K, g (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum z (T.H.ex ⟨h, trivial⟩) := by
  obtain ⟨g, hg1, hg2, -⟩ := T.H.trans (refl T.big) z hz
  refine ⟨g, hg1, fun h => ?_⟩
  have h' : g (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum z (MvPowerSeries.map ((AlgHom.id k P : P →ₐ[k] P) : P →+* P)
      (T.H.ex ⟨h, trivial⟩)) := hg2 ⟨h, trivial⟩
  have e : MvPowerSeries.map ((AlgHom.id k P : P →ₐ[k] P) : P →+* P) (T.H.ex ⟨h, trivial⟩) =
      T.H.ex ⟨h, trivial⟩ := by ext I; simp
  rwa [e] at h'

lemma card_coeffSubfield_lt_card_residueField (T : HullSetting p η n 0 j m) (f : MvPowerSeries (Fin m) P) (S : Finset P) :
    #(Subfield.closure (Set.range (fun q : T.KK × (Fin m →₀ ℕ) => coeff q.2 (T.restriction q.1)) ∪
      Set.range (fun I => coeff I f) ∪ (S : Set P))) < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) := by
  have hω := T.small.2
  have hKK : #T.KK < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) := T.small.1
  have hω' : ℵ₀ ≤ #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) := hω.le
  have h1 : #(Set.range (fun q : T.KK × (Fin m →₀ ℕ) => coeff q.2 (T.restriction q.1))) < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) := by
    have e : Set.range (fun q : T.KK × (Fin m →₀ ℕ) => coeff q.2 (T.restriction q.1)) =
        ⋃ x : T.KK, Set.range (fun I : Fin m →₀ ℕ => coeff I (T.restriction x)) := by
      ext y; simp
    rw [e]
    refine (Cardinal.mk_iUnion_le _).trans_lt (Cardinal.mul_lt_of_lt hω' hKK ?_)
    exact lt_of_le_of_lt (ciSup_le' fun x => (Set.countable_range _).le_aleph0) hω
  have h2 : #(Set.range (fun I => coeff I f)) < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) :=
    (Set.countable_range _).le_aleph0.trans_lt hω
  have h3 : #(S : Set P) < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) := (S.finite_toSet.countable.le_aleph0).trans_lt hω
  refine (Subfield.cardinalMk_closure_le_max _).trans_lt (max_lt ?_ hω)
  refine (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hω' ?_ h3)
  exact (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hω' h1 h2)

end
end Desingularization.SemistableReduction.AdditivePolynomials.GaussPointIsometry

namespace Desingularization.SemistableReduction.AdditivePolynomials
open Desingularization.SemistableReduction.AdditivePolynomials.GaussPointIsometry

theorem genericPointsReachable_of_isometryExtends {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hU : Desingularization.SemistableReduction.UniversalPolydiscs.IsometryExtends.{u}) (hBA : Desingularization.SemistableReduction.AlgClosedValuedFields.ExistsBestApproximation.{u}) (hT : ExistsTaylorMap.{u} p)
    (hR : Desingularization.SemistableReduction.AffinoidFrames.RestrictionIsometric.{u} k p) : GenericPointsReachable k p := by
  intro K P _ _ _ _ _ v η hValuedFunctionField _ _ n j m T hO f hfR hfI hfI1 S
  have : CharP P p := charP_of_charP_scalars (k := k) p
  have : CompleteSpace P := Desingularization.SemistableReduction.AnalyticFrames.GaussPointCardinality.completeSpace_of_sphericallyComplete T.big.sph
  set N : Subfield P := Subfield.closure (Set.range (fun q : T.KK × (Fin m →₀ ℕ) => coeff q.2 (T.restriction q.1)) ∪
      Set.range (fun I => coeff I f) ∪ (S : Set P)) with hN_def
  have hNres : ∀ (x : T.KK) I, coeff I (T.restriction x) ∈ N := fun x I =>
    Subfield.subset_closure (Or.inl (Or.inl ⟨(x, I), rfl⟩))
  have hNf : ∀ I, coeff I f ∈ N := fun I => Subfield.subset_closure (Or.inl (Or.inr ⟨I, rfl⟩))
  have hNS : ∀ x ∈ S, x ∈ N := fun x hx => Subfield.subset_closure (Or.inr hx)
  obtain ⟨z, hz, hG⟩ := exists_gaussPoint_of_card_lt N (card_coeffSubfield_lt_card_residueField T f S) T.small.2 m
  obtain ⟨g₀, hg₀iso, hg₀K, hg₀η⟩ := exists_algEquiv_isometry_eq_evalAt_expansion hU hR T hValuedFunctionField.1 N hNres hz hG
  obtain ⟨g, hgG, hgη⟩ := exists_algEquiv_map_eq_evalAt_expansion T hz
  have hg' : IsIsometryFixing (Set.range η) (g₀.symm * g) := by
    refine ⟨fun x => ?_, ?_⟩
    · rw [AlgEquiv.mul_apply, (isIsometryFixing_symm (M := (T.K' : Set P)) ⟨hg₀iso, hg₀K⟩).1, norm_apply_eq hgG]
    · rintro _ ⟨h, rfl⟩
      rw [AlgEquiv.mul_apply, hgη, ← hg₀η, AlgEquiv.symm_apply_apply]
  have hW := preservesSupNorm_mul (preservesSupNorm_of_fixes_coeffField hT hBA T.toTangentSetting hO T.big hg₀iso hg₀K)
    (preservesSupNorm_of_isIsometryFixing T.toTangentSetting T.big hg')
  have hgg : g₀ * (g₀.symm * g) = g := by
    ext x; simp [AlgEquiv.mul_apply]
  rw [hgg] at hW
  refine ⟨z, g, hz, hgG, hW, hgη, fun x hx => ?_⟩
  obtain ⟨I, hI0, hI1⟩ := hfI1
  have hr : Desingularization.NonarchimedeanAnalysis.IsRestricted (f - C x) := Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation.isRestricted_sub hfR (Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation.isRestricted_C x)
  have hcN : ∀ J, coeff J (f - C x) ∈ N := by
    intro J
    rw [map_sub, coeff_C]
    split_ifs
    · exact sub_mem (hNf J) (hNS x hx)
    · rw [sub_zero]; exact hNf J
  have key := norm_coeff_le_norm_evalAt N hz hG hr hcN I
  rw [map_sub, coeff_C, if_neg hI0, sub_zero, hI1,
    Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation.evalAt_sub_of_isRestricted hz hfR (Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation.isRestricted_C x), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C] at key
  exact key

end Desingularization.SemistableReduction.AdditivePolynomials

import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.AlgHomExtension
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AffineSemistableModels MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Cardinal

universe u

namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.TranscendentalGenerator

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n j m : ℕ}

lemma mem_of_isoOver {g : P ≃ₐ[k] P} (hg : MemValueGroup g) (x : P) : ‖g x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have h := hg x hx
  have : g x = x + (g x - x) := by ring
  rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt h), max_eq_left h.le]

lemma trans_refl (T : LiftedReductionData p η n 0 j m) {z : Fin m → P} (hz : ∀ l, ‖z l‖ ≤ 1) :
    ∃ g : P ≃ₐ[k] P, MemValueGroup g ∧ ∀ h : K, g (η h) = evalAt z (T.H.ex ⟨h, trivial⟩) := by
  obtain ⟨g, hg1, hg2, -⟩ := T.H.trans (extendedIdeal T.big) z hz
  refine ⟨g, hg1, fun h => ?_⟩
  have h' : g (η h) = evalAt z (MvPowerSeries.map ((AlgHom.id k P : P →ₐ[k] P) : P →+* P)
      (T.H.ex ⟨h, trivial⟩)) := hg2 ⟨h, trivial⟩
  have e : MvPowerSeries.map ((AlgHom.id k P : P →ₐ[k] P) : P →+* P) (T.H.ex ⟨h, trivial⟩) =
      T.H.ex ⟨h, trivial⟩ := by ext I; simp
  rw [e] at h'; exact h'

lemma exists_small_norm (T : LiftedReductionData p η n 0 j m) (f : MvPowerSeries (Fin m) P) (S : Finset P) :
    #(Subfield.closure (Set.range (fun q : T.KK × (Fin m →₀ ℕ) => coeff q.2 (T.restriction q.1)) ∪
      Set.range (fun I => coeff I f) ∪ (S : Set P))) < #(residue P) := by
  have hω := T.small.2
  have hKK : #T.KK < #(residue P) := T.small.1
  have hω' : ℵ₀ ≤ #(residue P) := hω.le
  have h1 : #(Set.range (fun q : T.KK × (Fin m →₀ ℕ) => coeff q.2 (T.restriction q.1))) < #(residue P) := by
    have e : Set.range (fun q : T.KK × (Fin m →₀ ℕ) => coeff q.2 (T.restriction q.1)) =
        ⋃ x : T.KK, Set.range (fun I : Fin m →₀ ℕ => coeff I (T.restriction x)) := by
      ext y; simp
    rw [e]
    refine (Cardinal.mk_iUnion_le _).trans_lt (Cardinal.mul_lt_of_lt hω' hKK ?_)
    refine lt_of_le_of_lt (ciSup_le' fun x => (Set.countable_range _).le_aleph0) hω
  have h2 : #(Set.range (fun I => coeff I f)) < #(residue P) :=
    (Set.countable_range _).le_aleph0.trans_lt hω
  have h3 : #(S : Set P) < #(residue P) := (S.finite_toSet.countable.le_aleph0).trans_lt hω
  refine (Subfield.cardinalMk_closure_le_max _).trans_lt (max_lt ?_ hω)
  refine (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hω' ?_ h3)
  exact (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hω' h1 h2)

end
end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.TranscendentalGenerator

namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm
open Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.TranscendentalGenerator

theorem exists_algebraicIndependent_of_restricted {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hU : Desingularization.SemistableReduction.RegularModels.HullDynamics.universalExtension.{u}) (hBA : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.BestApproximation.{u}) (hT : taylorPullback.{u} p)
    (hR : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ResidueFieldProperties.{u} k p) : genericTrace k p := by
  intro K P _ _ _ _ _ v η hValuedFunctionField _ _ n j m T hO f hfR hfI hfI1 S
  have : CharP P p := charP_of_residueField (k := k) p
  have : CompleteSpace P := Desingularization.SemistableReduction.RegularModels.AnalyticFrame.GaussNormEstimates.completeSpace_of_sphericallyComplete T.big.sph
  set N : Subfield P := Subfield.closure (Set.range (fun q : T.KK × (Fin m →₀ ℕ) => coeff q.2 (T.restriction q.1)) ∪
      Set.range (fun I => coeff I f) ∪ (S : Set P)) with hN_def
  have hNres : ∀ (x : T.KK) I, coeff I (T.restriction x) ∈ N := fun x I =>
    Subfield.subset_closure (Or.inl (Or.inl ⟨(x, I), rfl⟩))
  have hNf : ∀ I, coeff I f ∈ N := fun I => Subfield.subset_closure (Or.inl (Or.inr ⟨I, rfl⟩))
  have hNS : ∀ x ∈ S, x ∈ N := fun x hx => Subfield.subset_closure (Or.inr hx)
  obtain ⟨z, hz, hG⟩ := exists_gaussNorm_eq N (exists_small_norm T f S) T.small.2 m
  obtain ⟨g₀, hg₀iso, hg₀K, hg₀η⟩ := exists_base_generator hU hR T hValuedFunctionField.1 N hNres hz hG
  obtain ⟨g, hgG, hgη⟩ := trans_refl T hz
  have hg' : IsIsoOver (Set.range η) (g₀.symm * g) := by
    refine ⟨fun x => ?_, ?_⟩
    · rw [AlgEquiv.mul_apply, (isoOver_symm (M := (T.K' : Set P)) ⟨hg₀iso, hg₀K⟩).1, mem_of_isoOver hgG]
    · rintro _ ⟨h, rfl⟩
      rw [AlgEquiv.mul_apply, hgη, ← hg₀η, AlgEquiv.symm_apply_apply]
  have hW := weierstrassDegree_comp (map_valuation_eq_of_fixes_base hT hBA T.toReductionSetting hO T.big hg₀iso hg₀K)
    (weierstrassDegree_of_isoOver T.toReductionSetting T.big hg')
  have hgg : g₀ * (g₀.symm * g) = g := by
    ext x; simp [AlgEquiv.mul_apply]
  rw [hgg] at hW
  refine ⟨z, g, hz, hgG, hW, hgη, fun x hx => ?_⟩
  obtain ⟨I, hI0, hI1⟩ := hfI1
  have hr : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (f - C x) := Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.isRestricted_sub hfR (Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.isRestricted_C x)
  have hcN : ∀ J, coeff J (f - C x) ∈ N := by
    intro J
    rw [map_sub, coeff_C]
    split_ifs
    · exact sub_mem (hNf J) (hNS x hx)
    · rw [sub_zero]; exact hNf J
  have := norm_coeff_le_eval N hz hG hr hcN I
  rw [map_sub, coeff_C, if_neg hI0, sub_zero, hI1,
    Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.eval_sub hz hfR (Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.isRestricted_C x), eval_C] at this
  exact this

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm

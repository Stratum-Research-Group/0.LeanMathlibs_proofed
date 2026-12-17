import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.DomainChain
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.HullDynamics

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.FiniteTower

section
variable {k : Type u} [Field k] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {p : ℕ} [Fact p.Prime]
open Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction

lemma bddAbove_image {W : Fin j → series j P} (hQ : IsQuotient p W) {β : Fin j → series j P} {g : P ≃+* P}
    {τ : Fin j → series j P} (h : GoodTowerData β g τ) {y : series j P} (hy : y ∈ image g τ W) : IsBounded y := by
  obtain ⟨f, hf, rfl⟩ := (mem_image (isAdmissibleMap_of_isAutomorphism h.aut) (adjoin_subfield hQ)).1 hy
  exact isBounded_coeffFunctional h.iso (isAdmissibleMap_of_isAutomorphism h.aut) (Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction.hasBoundedCoeffs_comp (adjoin_subfield hQ) hf)

lemma bddAbove_image_zero (T : Twist j P) {f : series j P} (hf : IsBounded f) : f ∈ seriesImage (T.invariantDomain p 0) := by
  have hv := T.aut 0
  obtain ⟨u, hu, h1, -⟩ := TowerData.automorphism_inv hv
  have hW0 : T.invariantDomain p 0 = T.v 0 := rfl
  rw [hW0, mem_imageOfIntegers (isAdmissibleMap_of_isAutomorphism hv.1)]
  refine ⟨comparison u f, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.hasBoundedCoeffs_comp hu le_rfl zero_le_one hf, ?_⟩
  rw [← TowerData.compose_comp (TowerData.isAdmissible_automorphism hv) hu hf,
    show (fun m => comparison (T.v 0) (u m)) = fun m => X m from funext h1, comp_X_eq_self]

theorem top_le_image (hCF : HasConstantFibers k p) (hP : LargeAction k P) (T : Twist j P)
    (hQ : ∀ l ≤ T.r, IsQuotient p (T.invariantDomain p l))
    (hI : ∀ l ≤ T.r, ∀ f : series j P, IsBounded f → supNorm (subst (T.invariantDomain p l) f) = supNorm f)
    {β β' : Fin j → series j P} (hβ : ∀ m, IsBounded (β' m) ∧ β m = subst (T.invariantDomain p T.r) (β' m))
    (hinj : ∀ a a' : Fin j → P, IsInDomain a → IsInDomain a' → (∀ m, evalAt a (β' m) = evalAt a' (β' m)) → a = a')
    {g : P ≃+* P} {τ : Fin j → series j P} (h : GoodTowerData β g τ) {l : ℕ} (hl : l ≤ T.r) :
    seriesImage (T.invariantDomain p T.r) ≤ image g τ (T.invariantDomain p l) := by
  have hQr := hQ T.r le_rfl
  have hAWr := adjoin_subfield hQr
  have hβb : ∀ m, IsBounded (β m) := fun m => by
    rw [(hβ m).2, subst_eq hQr]; exact Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction.hasBoundedCoeffs_comp hAWr (hβ m).1
  intro y hy
  obtain ⟨f, hf, rfl⟩ := (mem_imageOfIntegers hAWr).1 hy
  obtain ⟨σ', -, -, -, hg', -, hinv2⟩ := h.inv hβb
  obtain ⟨t, htb, ht⟩ := top_descent hCF hP hQr hβ hinj hg'
  have hls := coeffFunctional_sub hQr (hI T.r le_rfl) hg'.iso hg'.aut htb ht hf
  have hAt := adjoin_parameter hQr (hI T.r le_rfl) hg'.iso hg'.aut htb ht
  have hb2 : IsBounded (comparison t (map ((g.symm).symm : P →+* P) f)) :=
    Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction.hasBoundedCoeffs_comp hAt (QuotientAdmissibility.isBounded_map _ (iso_symm hg'.iso) hf)
  obtain ⟨h3, hb3, he3⟩ := chain_of_le T hQ T.r l (by omega) hl _ hb2
  rw [← subst_eq hQr]
  rw [← hinv2 (subst (T.invariantDomain p T.r) f) (by rw [subst_eq hQr]; exact Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction.hasBoundedCoeffs_comp hAWr hf), hls,
    subst_eq hQr, he3]
  exact (mem_image (isAdmissibleMap_of_isAutomorphism h.aut) (adjoin_subfield (hQ l hl))).2 ⟨h3, hb3, rfl⟩

theorem image_le (hCF : HasConstantFibers k p) (hP : LargeAction k P) (T : Twist j P)
    (hQ : ∀ l ≤ T.r, IsQuotient p (T.invariantDomain p l))
    (hI : ∀ l ≤ T.r, ∀ f : series j P, IsBounded f → supNorm (subst (T.invariantDomain p l) f) = supNorm f)
    {β β' : Fin j → series j P} (hβ : ∀ m, IsBounded (β' m) ∧ β m = subst (T.invariantDomain p T.r) (β' m))
    (hinj : ∀ a a' : Fin j → P, IsInDomain a → IsInDomain a' → (∀ m, evalAt a (β' m) = evalAt a' (β' m)) → a = a')
    {g g' : P ≃+* P} {τ τ' : Fin j → series j P} (h : GoodTowerData β g τ) (h' : GoodTowerData β g' τ') {l : ℕ}
    (hl : l ≤ T.r)
    (hM : IntermediateField.adjoin (Subfield.closure (algebraMap (series j P) (FractionRing (series j P)) ''
        (seriesImage (T.invariantDomain p T.r) : Set (series j P))))
        (algebraMap (series j P) (FractionRing (series j P)) '' (image g τ (T.invariantDomain p l) : Set (series j P))) =
      IntermediateField.adjoin (Subfield.closure (algebraMap (series j P) (FractionRing (series j P)) ''
        (seriesImage (T.invariantDomain p T.r) : Set (series j P))))
        (algebraMap (series j P) (FractionRing (series j P)) '' (image g' τ' (T.invariantDomain p l) : Set (series j P)))) :
    image g τ (T.invariantDomain p l) ≤ image g' τ' (T.invariantDomain p l) := by
  have hQr := hQ T.r le_rfl
  have hβb : ∀ m, IsBounded (β m) := fun m => by
    rw [(hβ m).2, subst_eq hQr]; exact Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction.hasBoundedCoeffs_comp (adjoin_subfield hQr) (hβ m).1
  intro s hs
  have hsb := bddAbove_image (hQ l hl) h hs
  refine image_closure (IsFractionRing.injective (series j P) (FractionRing (series j P))) (hQ l hl) hβb h'
    hsb ?_
  have h1 : algebraMap (series j P) (FractionRing (series j P)) s ∈ IntermediateField.adjoin
      (Subfield.closure (algebraMap (series j P) (FractionRing (series j P)) ''
        (seriesImage (T.invariantDomain p T.r) : Set (series j P))))
        (algebraMap (series j P) (FractionRing (series j P)) '' (image g τ (T.invariantDomain p l) : Set (series j P))) :=
    IntermediateField.subset_adjoin _ _ ⟨s, hs, rfl⟩
  rw [hM] at h1
  refine (show (IntermediateField.adjoin _ _).toSubfield ≤ _ from ?_) h1
  rw [IntermediateField.adjoin_toSubfield]
  refine Subfield.closure_le.2 (Set.union_subset ?_ Subfield.subset_closure)
  rintro y ⟨b, rfl⟩
  exact Subfield.closure_mono (Set.image_mono (top_le_image hCF hP T hQ hI hβ hinj h' hl)) b.2

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.FiniteTower

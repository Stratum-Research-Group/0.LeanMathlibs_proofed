import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.CoefficientFunctional
import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.ExtensionChain
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.HullDynamics

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.FiniteTower

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
open Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction

noncomputable def lambdaHom (g : P ≃+* P) {τ : Fin j → series j P} (hτ : Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction.IsAdmissible τ) :
    bounded (Fin j) P →+* series j P :=
  (map (g.symm : P →+* P)).comp
    (comparisonHom (adjoin_restriction hτ).choose_spec.2.2 (adjoin_restriction hτ).choose_spec.1 (adjoin_restriction hτ).choose_spec.2.1).toRingHom

lemma coeffFunctionalHom_apply (g : P ≃+* P) {τ : Fin j → series j P} (hτ : Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction.IsAdmissible τ) (f : bounded (Fin j) P) :
    lambdaHom g hτ f = lambda g τ f := rfl

noncomputable def subHom {W : Fin j → series j P} (hW : Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction.IsAdmissible W) : bounded (Fin j) P →+* series j P :=
  (comparisonHom (adjoin_restriction hW).choose_spec.2.2 (adjoin_restriction hW).choose_spec.1 (adjoin_restriction hW).choose_spec.2.1).toRingHom

lemma substHom_apply {W : Fin j → series j P} (hW : Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction.IsAdmissible W) (f : bounded (Fin j) P) :
    subHom hW f = comparison W f := rfl

open Classical in
noncomputable def seriesImage (W : Fin j → series j P) : Subring (series j P) :=
  if hW : Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction.IsAdmissible W then (subHom hW).range else ⊥

open Classical in
noncomputable def image (g : P ≃+* P) (τ W : Fin j → series j P) : Subring (series j P) :=
  if h : Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction.IsAdmissible τ ∧ Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction.IsAdmissible W then
    ((seriesImage W).comap ((bounded (Fin j) P).val : bounded (Fin j) P →+* series j P)).map (lambdaHom g h.1)
  else ⊥

lemma mem_imageOfIntegers {W : Fin j → series j P} (hW : Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction.IsAdmissible W) {y : series j P} :
    y ∈ seriesImage W ↔ ∃ h, IsBounded h ∧ y = comparison W h := by
  rw [seriesImage, dif_pos hW, RingHom.mem_range]
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨x, x.2, rfl⟩
  · rintro ⟨h, hh, rfl⟩; exact ⟨⟨h, hh⟩, rfl⟩

lemma mem_image {g : P ≃+* P} {τ W : Fin j → series j P} (hτ : Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction.IsAdmissible τ) (hW : Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction.IsAdmissible W) {y : series j P} :
    y ∈ image g τ W ↔ ∃ h, IsBounded h ∧ y = lambda g τ (comparison W h) := by
  rw [image, dif_pos ⟨hτ, hW⟩, Subring.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Subring.mem_comap, mem_imageOfIntegers hW] at hx
    obtain ⟨h, hh, he⟩ := hx
    exact ⟨h, hh, by rw [coeffFunctionalHom_apply]; exact congrArg (lambda g τ) he⟩
  · rintro ⟨h, hh, rfl⟩
    refine ⟨⟨comparison W h, Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction.hasBoundedCoeffs_comp hW hh⟩, ?_, rfl⟩
    rw [Subring.mem_comap, mem_imageOfIntegers hW]; exact ⟨h, hh, rfl⟩

lemma coeffFunctional_sum_mul (g : P ≃+* P) {τ : Fin j → series j P} (hτ : Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction.IsAdmissible τ) {d : ℕ} (a b : Fin d → series j P)
    (ha : ∀ i, IsBounded (a i)) (hb : ∀ i, IsBounded (b i)) :
    lambda g τ (∑ i, a i * b i) = ∑ i, lambda g τ (a i) * lambda g τ (b i) := by
  have e : (∑ i, a i * b i) =
      ((∑ i, (⟨a i, ha i⟩ : bounded (Fin j) P) * ⟨b i, hb i⟩ : bounded (Fin j) P) : series j P) := by simp
  rw [e, ← coeffFunctionalHom_apply g hτ, map_sum]
  simp only [map_mul, coeffFunctionalHom_apply]

lemma coeffFunctional_zero (g : P ≃+* P) (τ : Fin j → series j P) : lambda g τ 0 = 0 := by
  simp [lambda, comp_zero]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
open Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction

theorem image_closure {K : Type*} [Field K] [Algebra (series j P) K]
    (hinj : Function.Injective (algebraMap (series j P) K))
    {W : Fin j → series j P} (hQ : IsQuotient p W) {β : Fin j → series j P} (hβ : ∀ m, IsBounded (β m))
    {g : P ≃+* P} {τ : Fin j → series j P} (h : GoodTowerData β g τ) {s : series j P} (hs : IsBounded s)
    (hcl : algebraMap (series j P) K s ∈ Subfield.closure (algebraMap (series j P) K '' (image g τ W))) :
    s ∈ image g τ W := by
  obtain ⟨σ', -, -, -, hg', hinv1, hinv2⟩ := h.inv hβ
  have hA := isAdmissibleMap_of_isAutomorphism h.aut
  have hAW := adjoin_subfield hQ
  have hA' := isAdmissibleMap_of_isAutomorphism hg'.aut
  obtain ⟨d, bas, hbI, hspanQ, hindQ⟩ := hQ.2.2.1
  have hsb : ∀ f : series j P, IsBounded f → IsBounded (subst W f) := fun f hf => by
    rw [subst_eq hQ]; exact Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction.hasBoundedCoeffs_comp hAW hf
  refine mem_of_mem_closure (algebraMap (series j P) K) hinj (O := (bounded (Fin j) P).toSubring)
    (fun i => lambda g τ (bas i)) (fun i => isBounded_coeffFunctional h.iso hA (hasBoundedCoeffs_of_hasIntegralCoeffs (hbI i))) ?_ ?_ hs hcl
  · intro s' hs'
    have hb' : IsBounded (lambda g.symm (fun m => map (g.symm : P →+* P) (σ' m)) s') :=
      isBounded_coeffFunctional hg'.iso hA' hs'
    obtain ⟨c, hcb, hc⟩ := hspanQ _ hb'
    refine ⟨fun i => lambda g τ (subst W (c i)),
      fun i => (mem_image hA hAW).2 ⟨c i, hcb i, by simp only [subst_eq hQ]⟩, ?_⟩
    rw [← hinv2 s' hs', hc, coeffFunctional_sum_mul g hA _ _ (fun i => hsb _ (hcb i))
      (fun i => hasBoundedCoeffs_of_hasIntegralCoeffs (hbI i))]
  · intro c hc hsum
    choose hh hhb hhe using fun i => (mem_image hA hAW).1 (hc i)
    have hXb : IsBounded (∑ i, subst W (hh i) * bas i) :=
      hasBoundedCoeffs_sum _ _ fun i _ => hasBoundedCoeffs_mul (hsb _ (hhb i)) (hasBoundedCoeffs_of_hasIntegralCoeffs (hbI i))
    have hX : ∑ i, subst W (hh i) * bas i = 0 := by
      have e : lambda g τ (∑ i, subst W (hh i) * bas i) = 0 := by
        rw [coeffFunctional_sum_mul g hA _ _ (fun i => hsb _ (hhb i)) (fun i => hasBoundedCoeffs_of_hasIntegralCoeffs (hbI i)), ← hsum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hhe i, subst_eq hQ]
      rw [← hinv1 _ hXb, e, coeffFunctional_zero]
    intro i
    have h0 : hh i = 0 := by
      have := hindQ hh hhb i
      rw [hX, supNorm_zero] at this
      exact eq_zero_of_supNorm_eq_zero (hhb i) (le_antisymm this (supNorm_nonneg _))
    rw [hhe i, h0, comp_zero, coeffFunctional_zero]

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.FiniteTower

import Desingularization.LogResolution.PolydiscSubstitutions.QuotientPolydiscSubstitution
import Desingularization.SeparableResidueExtensions.SeparableRootTower
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.AdmissiblePullback

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
open Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup

noncomputable def pullbackHom (g : P ≃+* P) {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsAdmissible τ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  (map (g.symm : P →+* P)).comp
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.substAlgHom (exists_isAdmissibleSubst_of_isAdmissible hτ).choose_spec.2.2 (exists_isAdmissibleSubst_of_isAdmissible hτ).choose_spec.1 (exists_isAdmissibleSubst_of_isAdmissible hτ).choose_spec.2.1).toRingHom

lemma pullbackHom_apply (g : P ≃+* P) {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsAdmissible τ) (f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) :
    pullbackHom g hτ f = pullback g τ f := rfl

noncomputable def substHom {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hW : IsAdmissible W) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.substAlgHom (exists_isAdmissibleSubst_of_isAdmissible hW).choose_spec.2.2 (exists_isAdmissibleSubst_of_isAdmissible hW).choose_spec.1 (exists_isAdmissibleSubst_of_isAdmissible hW).choose_spec.2.1).toRingHom

lemma substHom_apply {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hW : IsAdmissible W) (f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) :
    substHom hW f = Desingularization.NonarchimedeanAnalysis.Polydisc.comp W f := rfl

open Classical in
noncomputable def substImage (W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Subring (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
  if hW : IsAdmissible W then (substHom hW).range else ⊥

open Classical in
noncomputable def pullbackImage (g : P ≃+* P) (τ W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Subring (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
  if h : IsAdmissible τ ∧ IsAdmissible W then
    ((substImage W).comap ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).val : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).map (pullbackHom g h.1)
  else ⊥

lemma mem_substImage {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hW : IsAdmissible W) {y : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} :
    y ∈ substImage W ↔ ∃ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h ∧ y = Desingularization.NonarchimedeanAnalysis.Polydisc.comp W h := by
  rw [substImage, dif_pos hW, RingHom.mem_range]
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨x, x.2, rfl⟩
  · rintro ⟨h, hh, rfl⟩; exact ⟨⟨h, hh⟩, rfl⟩

lemma mem_pullbackImage {g : P ≃+* P} {τ W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsAdmissible τ) (hW : IsAdmissible W) {y : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} :
    y ∈ pullbackImage g τ W ↔ ∃ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h ∧ y = pullback g τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp W h) := by
  rw [pullbackImage, dif_pos ⟨hτ, hW⟩, Subring.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Subring.mem_comap, mem_substImage hW] at hx
    obtain ⟨h, hh, he⟩ := hx
    exact ⟨h, hh, by rw [pullbackHom_apply]; exact congrArg (pullback g τ) he⟩
  · rintro ⟨h, hh, rfl⟩
    refine ⟨⟨Desingularization.NonarchimedeanAnalysis.Polydisc.comp W h, Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.hasBoundedCoeffs_comp hW hh⟩, ?_, rfl⟩
    rw [Subring.mem_comap, mem_substImage hW]; exact ⟨h, hh, rfl⟩

lemma pullback_sum_mul (g : P ≃+* P) {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsAdmissible τ) {d : ℕ} (a b : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (ha : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a i)) (hb : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (b i)) :
    pullback g τ (∑ i, a i * b i) = ∑ i, pullback g τ (a i) * pullback g τ (b i) := by
  have e : (∑ i, a i * b i) =
      ((∑ i, (⟨a i, ha i⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) * ⟨b i, hb i⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by simp
  rw [e, ← pullbackHom_apply g hτ, map_sum]
  simp only [map_mul, pullbackHom_apply]

lemma pullback_zero (g : P ≃+* P) (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : pullback g τ 0 = 0 := by
  simp [pullback, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
open Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup

theorem mem_pullbackImage_of_mem_closure {K : Type*} [Field K] [Algebra (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) K]
    (hinj : Function.Injective (algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) K))
    {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hQ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p W) {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m))
    {g : P ≃+* P} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : FixesByConjugation β g τ) {s : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hs : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs s)
    (hcl : algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) K s ∈ Subfield.closure (algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) K '' (pullbackImage g τ W))) :
    s ∈ pullbackImage g τ W := by
  obtain ⟨σ', -, -, -, hg', hinv1, hinv2⟩ := h.exists_symm hβ
  have hA := isAdmissible_of_isPolydiscAutomorphism h.aut
  have hAW := isAdmissible_of_isQuotientPolydisc hQ
  have hA' := isAdmissible_of_isPolydiscAutomorphism hg'.aut
  obtain ⟨d, bas, hbI, hspanQ, hindQ⟩ := hQ.2.2.1
  have hsb : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst W f) := fun f hf => by
    rw [subst_eq_comp_of_isQuotientPolydisc hQ]; exact Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.hasBoundedCoeffs_comp hAW hf
  refine Desingularization.NilpotentDerivations.SeparableTowers.mem_of_mem_subfieldClosure_of_finite_free_basis (algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) K) hinj (O := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).toSubring)
    (fun i => pullback g τ (bas i)) (fun i => hasBoundedCoeffs_pullback h.iso hA (hasBoundedCoeffs_of_hasIntegralCoeffs (hbI i))) ?_ ?_ hs hcl
  · intro s' hs'
    have hb' : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (pullback g.symm (fun m => map (g.symm : P →+* P) (σ' m)) s') :=
      hasBoundedCoeffs_pullback hg'.iso hA' hs'
    obtain ⟨c, hcb, hc⟩ := hspanQ _ hb'
    refine ⟨fun i => pullback g τ (subst W (c i)),
      fun i => (mem_pullbackImage hA hAW).2 ⟨c i, hcb i, by simp only [subst_eq_comp_of_isQuotientPolydisc hQ]⟩, ?_⟩
    rw [← hinv2 s' hs', hc, pullback_sum_mul g hA _ _ (fun i => hsb _ (hcb i))
      (fun i => hasBoundedCoeffs_of_hasIntegralCoeffs (hbI i))]
  · intro c hc hsum
    choose hh hhb hhe using fun i => (mem_pullbackImage hA hAW).1 (hc i)
    have hXb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ i, subst W (hh i) * bas i) :=
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun i _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hsb _ (hhb i)) (hasBoundedCoeffs_of_hasIntegralCoeffs (hbI i))
    have hX : ∑ i, subst W (hh i) * bas i = 0 := by
      have e : pullback g τ (∑ i, subst W (hh i) * bas i) = 0 := by
        rw [pullback_sum_mul g hA _ _ (fun i => hsb _ (hhb i)) (fun i => hasBoundedCoeffs_of_hasIntegralCoeffs (hbI i)), ← hsum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hhe i, subst_eq_comp_of_isQuotientPolydisc hQ]
      rw [← hinv1 _ hXb, e, pullback_zero]
    intro i
    have h0 : hh i = 0 := by
      have := hindQ hh hhb i
      rw [hX, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero] at this
      exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (hhb i) (le_antisymm this (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _))
    rw [hhe i, h0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero, pullback_zero]

end

end Desingularization.LogResolution.ArtinSchreierFlows.AdmissiblePullback

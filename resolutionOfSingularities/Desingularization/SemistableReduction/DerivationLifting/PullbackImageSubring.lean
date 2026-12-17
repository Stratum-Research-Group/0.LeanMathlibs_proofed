import Desingularization.SemistableReduction.DerivationLifting.SubstitutionOfQuotient
import Desingularization.SeparableResidueExtensions.SeparableRootTower
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.UniversalPolydiscs

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.PullbackSeries

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
open Desingularization.SemistableReduction.UniversalPolydiscs.SubstitutionGroup

noncomputable def pullbackHom (g : P ≃+* P) {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsIntegralOpenDiscTuple τ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  (map (g.symm : P →+* P)).comp
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.substAlgHom (exists_lt_one_adm_of_isIntegralOpenDiscTuple hτ).choose_spec.2.2 (exists_lt_one_adm_of_isIntegralOpenDiscTuple hτ).choose_spec.1 (exists_lt_one_adm_of_isIntegralOpenDiscTuple hτ).choose_spec.2.1).toRingHom

lemma pullbackHom_apply (g : P ≃+* P) {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsIntegralOpenDiscTuple τ) (f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) :
    pullbackHom g hτ f = pullbackSeries g τ f := rfl

noncomputable def compHom {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hW : IsIntegralOpenDiscTuple W) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.substAlgHom (exists_lt_one_adm_of_isIntegralOpenDiscTuple hW).choose_spec.2.2 (exists_lt_one_adm_of_isIntegralOpenDiscTuple hW).choose_spec.1 (exists_lt_one_adm_of_isIntegralOpenDiscTuple hW).choose_spec.2.1).toRingHom

lemma compHom_apply {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hW : IsIntegralOpenDiscTuple W) (f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) :
    compHom hW f = Desingularization.NonarchimedeanAnalysis.Polydisc.comp W f := rfl

open Classical in
noncomputable def compImageSubring (W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Subring (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
  if hW : IsIntegralOpenDiscTuple W then (compHom hW).range else ⊥

open Classical in
noncomputable def pullbackImageSubring (g : P ≃+* P) (τ W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Subring (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
  if h : IsIntegralOpenDiscTuple τ ∧ IsIntegralOpenDiscTuple W then
    ((compImageSubring W).comap ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).val : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).map (pullbackHom g h.1)
  else ⊥

lemma mem_compImageSubring {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hW : IsIntegralOpenDiscTuple W) {y : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} :
    y ∈ compImageSubring W ↔ ∃ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h ∧ y = Desingularization.NonarchimedeanAnalysis.Polydisc.comp W h := by
  rw [compImageSubring, dif_pos hW, RingHom.mem_range]
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨x, x.2, rfl⟩
  · rintro ⟨h, hh, rfl⟩; exact ⟨⟨h, hh⟩, rfl⟩

lemma mem_pullbackImageSubring {g : P ≃+* P} {τ W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsIntegralOpenDiscTuple τ) (hW : IsIntegralOpenDiscTuple W) {y : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} :
    y ∈ pullbackImageSubring g τ W ↔ ∃ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h ∧ y = pullbackSeries g τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp W h) := by
  rw [pullbackImageSubring, dif_pos ⟨hτ, hW⟩, Subring.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Subring.mem_comap, mem_compImageSubring hW] at hx
    obtain ⟨h, hh, he⟩ := hx
    exact ⟨h, hh, by rw [pullbackHom_apply]; exact congrArg (pullbackSeries g τ) he⟩
  · rintro ⟨h, hh, rfl⟩
    refine ⟨⟨Desingularization.NonarchimedeanAnalysis.Polydisc.comp W h, isBounded_comp hW hh⟩, ?_, rfl⟩
    rw [Subring.mem_comap, mem_compImageSubring hW]; exact ⟨h, hh, rfl⟩

lemma pullbackSeries_sum_mul (g : P ≃+* P) {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsIntegralOpenDiscTuple τ) {d : ℕ} (a b : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (ha : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a i)) (hb : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (b i)) :
    pullbackSeries g τ (∑ i, a i * b i) = ∑ i, pullbackSeries g τ (a i) * pullbackSeries g τ (b i) := by
  have e : (∑ i, a i * b i) =
      ((∑ i, (⟨a i, ha i⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) * ⟨b i, hb i⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by simp
  rw [e, ← pullbackHom_apply g hτ, map_sum]
  simp only [map_mul, pullbackHom_apply]

lemma pullbackSeries_zero (g : P ≃+* P) (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : pullbackSeries g τ 0 = 0 := by
  simp [pullbackSeries, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
open Desingularization.SemistableReduction.UniversalPolydiscs.SubstitutionGroup

theorem mem_pullbackImageSubring_of_mem_closure {K : Type*} [Field K] [Algebra (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) K]
    (hinj : Function.Injective (algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) K))
    {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hQ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p W) {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m))
    {g : P ≃+* P} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : ConjugatesToSelf β g τ) {s : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hs : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs s)
    (hcl : algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) K s ∈ Subfield.closure (algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) K '' (pullbackImageSubring g τ W))) :
    s ∈ pullbackImageSubring g τ W := by
  obtain ⟨σ', -, -, -, hg', hinv1, hinv2⟩ := h.exists_inverse_symm hβ
  have hA := isIntegralOpenDiscTuple_of_isAut h.aut
  have hAW := isIntegralOpenDiscTuple_of_isQuot hQ
  have hA' := isIntegralOpenDiscTuple_of_isAut hg'.aut
  obtain ⟨d, bas, hbI, hspanQ, hindQ⟩ := hQ.2.2.1
  have hsb : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst W f) := fun f hf => by
    rw [subst_eq_comp_of_isQuot hQ]; exact isBounded_comp hAW hf
  refine Desingularization.NilpotentDerivations.SeparableTowers.mem_of_mem_subfieldClosure_of_finite_free_basis (algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) K) hinj (O := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).toSubring)
    (fun i => pullbackSeries g τ (bas i)) (fun i => isBdd_pullbackSeries h.iso hA (isBounded_of_isIntegral (hbI i))) ?_ ?_ hs hcl
  · intro s' hs'
    have hb' : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (pullbackSeries g.symm (fun m => map (g.symm : P →+* P) (σ' m)) s') :=
      isBdd_pullbackSeries hg'.iso hA' hs'
    obtain ⟨c, hcb, hc⟩ := hspanQ _ hb'
    refine ⟨fun i => pullbackSeries g τ (subst W (c i)),
      fun i => (mem_pullbackImageSubring hA hAW).2 ⟨c i, hcb i, by simp only [subst_eq_comp_of_isQuot hQ]⟩, ?_⟩
    rw [← hinv2 s' hs', hc, pullbackSeries_sum_mul g hA _ _ (fun i => hsb _ (hcb i))
      (fun i => isBounded_of_isIntegral (hbI i))]
  · intro c hc hsum
    choose hh hhb hhe using fun i => (mem_pullbackImageSubring hA hAW).1 (hc i)
    have hXb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ i, subst W (hh i) * bas i) :=
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun i _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hsb _ (hhb i)) (isBounded_of_isIntegral (hbI i))
    have hX : ∑ i, subst W (hh i) * bas i = 0 := by
      have e : pullbackSeries g τ (∑ i, subst W (hh i) * bas i) = 0 := by
        rw [pullbackSeries_sum_mul g hA _ _ (fun i => hsb _ (hhb i)) (fun i => isBounded_of_isIntegral (hbI i)), ← hsum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hhe i, subst_eq_comp_of_isQuot hQ]
      rw [← hinv1 _ hXb, e, pullbackSeries_zero]
    intro i
    have h0 : hh i = 0 := by
      have := hindQ hh hhb i
      rw [hX, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero] at this
      exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (hhb i) (le_antisymm this (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _))
    rw [hhe i, h0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero, pullbackSeries_zero]

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.PullbackSeries

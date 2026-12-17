import Desingularization.SemistableReduction.InitialFrames.ExtendVarsLinearPart
open MvPowerSeries

universe u

namespace Desingularization.SemistableReduction.AffinoidFrames.FiberConjugation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs

section
variable {σ τ : Type} {R : Type u} [CommRing R] (e : σ ↪ τ)

open Classical in
noncomputable def substKillingOutsideRange (t : τ) : MvPowerSeries σ R :=
  if h : ∃ s, e s = t then X (Classical.choose h) else 0

lemma substKillingOutsideRange_apply (s : σ) : substKillingOutsideRange (R := R) e (e s) = X s := by
  have h : ∃ s', e s' = e s := ⟨s, rfl⟩
  rw [substKillingOutsideRange, dif_pos h]
  congr 1
  exact e.injective (Classical.choose_spec h)

lemma substKillingOutsideRange_of_not_mem_range (t : τ) (h : t ∉ Set.range e) : substKillingOutsideRange (R := R) e t = 0 := by
  rw [substKillingOutsideRange, dif_neg]
  rintro ⟨s, rfl⟩
  exact h ⟨s, rfl⟩

lemma constantCoeff_substKillingOutsideRange (t : τ) : constantCoeff (substKillingOutsideRange (R := R) e t) = 0 := by
  by_cases h : t ∈ Set.range e
  · obtain ⟨s, rfl⟩ := h
    rw [substKillingOutsideRange_apply, constantCoeff_X]
  · rw [substKillingOutsideRange_of_not_mem_range e t h, map_zero]

lemma prod_substKillingOutsideRange_embDomain (x : σ →₀ ℕ) :
    ((Finsupp.embDomain e x).prod fun s k => substKillingOutsideRange (R := R) e s ^ k) = monomial x 1 := by
  rw [Finsupp.prod_embDomain, MvPowerSeries.monomial_one_eq]
  simp only [substKillingOutsideRange_apply]

lemma prod_substKillingOutsideRange_of_not_mem_range (d : τ →₀ ℕ) (hd : d ∉ Set.range (Finsupp.embDomain e)) :
    (d.prod fun s k => substKillingOutsideRange (R := R) e s ^ k) = 0 := by
  classical
  have : ¬ (↑d.support ⊆ Set.range e) := by
    intro hs
    exact hd ⟨_, Finsupp.embDomain_comapDomain hs⟩
  rw [Set.not_subset] at this
  obtain ⟨t, ht, htr⟩ := this
  rw [Finsupp.prod]
  refine Finset.prod_eq_zero ht ?_
  rw [substKillingOutsideRange_of_not_mem_range e t htr, zero_pow (Finsupp.mem_support_iff.1 ht)]

theorem killOutsideRange_eq_subst [Finite τ] (f : MvPowerSeries τ R) :
    killCompl e f = subst (substKillingOutsideRange e) f := by
  classical
  have hs : HasSubst (substKillingOutsideRange (R := R) e) := hasSubst_of_constantCoeff_zero (constantCoeff_substKillingOutsideRange e)
  ext x
  rw [coeff_killCompl, coeff_subst hs, finsum_eq_single _ (Finsupp.embDomain e x)]
  · rw [prod_substKillingOutsideRange_embDomain, coeff_monomial_same, smul_eq_mul, mul_one]
  · intro d hd
    by_cases hr : d ∈ Set.range (Finsupp.embDomain e)
    · obtain ⟨d', rfl⟩ := hr
      rw [prod_substKillingOutsideRange_embDomain, coeff_monomial, if_neg, smul_zero]
      rintro rfl
      exact hd rfl
    · rw [prod_substKillingOutsideRange_of_not_mem_range e d hr, map_zero, smul_zero]

theorem killOutsideRange_subst [Finite τ] {ι : Type} [Finite ι] (A : ι → MvPowerSeries τ R)
    (hA : ∀ m, constantCoeff (A m) = 0) (f : MvPowerSeries ι R) :
    killCompl e (subst A f) = subst (fun m => killCompl e (A m)) f := by
  rw [killOutsideRange_eq_subst, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hA)
    (hasSubst_of_constantCoeff_zero (constantCoeff_substKillingOutsideRange e))]
  congr 1
  funext m
  rw [killOutsideRange_eq_subst]

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {n j : ℕ}

def verticalEmbedding (n j : ℕ) : Desingularization.NonarchimedeanAnalysis.FrameIndex n j ↪ Fin n := Function.Embedding.subtype _

lemma restrictFiber_eq_killOutsideRange (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) : restrictToFrameVariables (j := j) f = killCompl (verticalEmbedding n j) f := by
  ext I
  rw [coeff_killCompl, Finsupp.embDomain_eq_mapDomain]
  rfl

lemma restrictFiber_extendVars (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) : restrictToFrameVariables (j := j) (AffinoidFrames.extendVars hj f) = C (constantCoeff f) := by
  ext I
  rw [restrictFiber_eq_killOutsideRange, coeff_killCompl, coeff_C]
  split_ifs with hI
  · subst hI
    rw [Finsupp.embDomain_zero, coeff_zero_eq_constantCoeff_apply, FiberConjugation.constantCoeff_extendVars]
  · rw [ArtinSchreierDiscs.BaseChangeJacobian.extendVars_eq_rename, coeff_rename_eq_zero]
    rintro ⟨I', hI'⟩
    obtain ⟨l, hl⟩ : ∃ l, I l ≠ 0 := by
      by_contra h
      push Not at h
      exact hI (Finsupp.ext h)
    have h1 : (Finsupp.embDomain (verticalEmbedding n j) I) l.1 ≠ 0 := by
      rw [show l.1 = verticalEmbedding n j l from rfl, Finsupp.embDomain_apply_self]
      exact hl
    rw [← hI', Finsupp.mapDomain_of_notMem_range] at h1
    · exact h1 rfl
    · rintro ⟨y, hy⟩
      have := l.2
      rw [← hy] at this
      exact absurd y.2 (not_lt.2 this)

lemma restrictFiber_map (g : Q →+* Q) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) : restrictToFrameVariables (j := j) (map g f) = map g (restrictToFrameVariables (j := j) f) := by
  ext I
  rfl

theorem restrictFiber_subst (hj : j ≤ n) (τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (hτ : ∀ m, constantCoeff (τ m) = 0)
    (σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (hσ : ∀ m, constantCoeff (σ m) = 0)
    (hτσ : ∀ m, τ (Fin.castLE hj m) = AffinoidFrames.extendVars hj (σ m)) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) :
    restrictToFrameVariables (j := j) (subst τ f) = subst (fun l : Desingularization.NonarchimedeanAnalysis.FrameIndex n j => restrictToFrameVariables (j := j) (τ l.1)) (restrictToFrameVariables (j := j) f) := by
  have hρ : ∀ l : Desingularization.NonarchimedeanAnalysis.FrameIndex n j, constantCoeff (restrictToFrameVariables (j := j) (τ l.1)) = 0 := fun l => by
    rw [restrictFiber_eq_killOutsideRange, ← coeff_zero_eq_constantCoeff_apply, coeff_killCompl, Finsupp.embDomain_zero,
      coeff_zero_eq_constantCoeff_apply, hτ]
  rw [restrictFiber_eq_killOutsideRange, killOutsideRange_subst _ τ hτ, restrictFiber_eq_killOutsideRange, killOutsideRange_eq_subst,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (constantCoeff_substKillingOutsideRange _))
      (hasSubst_of_constantCoeff_zero hρ)]
  congr 1
  funext m
  by_cases hm : j ≤ (m : ℕ)
  · have : m = verticalEmbedding n j ⟨m, hm⟩ := rfl
    rw [this, substKillingOutsideRange_apply, subst_X (hasSubst_of_constantCoeff_zero hρ), ← restrictFiber_eq_killOutsideRange]
    rfl
  · have hm' : m = Fin.castLE hj ⟨m, not_le.1 hm⟩ := rfl
    have hnr : m ∉ Set.range (verticalEmbedding n j) := by
      rintro ⟨y, hy⟩
      rw [← hy] at hm
      exact hm y.2
    rw [substKillingOutsideRange_of_not_mem_range _ _ hnr, ← coe_substAlgHom (hasSubst_of_constantCoeff_zero hρ), map_zero, hm', hτσ,
      ← restrictFiber_eq_killOutsideRange, restrictFiber_extendVars, hσ, map_zero]

end
end Desingularization.SemistableReduction.AffinoidFrames.FiberConjugation

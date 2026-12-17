import Desingularization.LogResolution.OrthonormalFrames.BaseEmbeddingConjugation
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.DeckTransformations.NormDetectingFibers
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems

section
variable {σ τ : Type} {R : Type u} [CommRing R] (e : σ ↪ τ)

open Classical in
noncomputable def substOfEmbedding (t : τ) : MvPowerSeries σ R :=
  if h : ∃ s, e s = t then X (Classical.choose h) else 0

lemma substOfEmbedding_apply (s : σ) : substOfEmbedding (R := R) e (e s) = X s := by
  have h : ∃ s', e s' = e s := ⟨s, rfl⟩
  rw [substOfEmbedding, dif_pos h]
  congr 1
  exact e.injective (Classical.choose_spec h)

lemma substOfEmbedding_of_not_mem_range (t : τ) (h : t ∉ Set.range e) : substOfEmbedding (R := R) e t = 0 := by
  rw [substOfEmbedding, dif_neg]
  rintro ⟨s, rfl⟩
  exact h ⟨s, rfl⟩

lemma constantCoeff_substOfEmbedding (t : τ) : constantCoeff (substOfEmbedding (R := R) e t) = 0 := by
  by_cases h : t ∈ Set.range e
  · obtain ⟨s, rfl⟩ := h
    rw [substOfEmbedding_apply, constantCoeff_X]
  · rw [substOfEmbedding_of_not_mem_range e t h, map_zero]

lemma prod_substOfEmbedding_embDomain (x : σ →₀ ℕ) :
    ((Finsupp.embDomain e x).prod fun s k => substOfEmbedding (R := R) e s ^ k) = monomial x 1 := by
  rw [Finsupp.prod_embDomain, MvPowerSeries.monomial_one_eq]
  simp only [substOfEmbedding_apply]

lemma prod_substOfEmbedding_of_not_mem_range (d : τ →₀ ℕ) (hd : d ∉ Set.range (Finsupp.embDomain e)) :
    (d.prod fun s k => substOfEmbedding (R := R) e s ^ k) = 0 := by
  classical
  have : ¬ (↑d.support ⊆ Set.range e) := by
    intro hs
    exact hd ⟨_, Finsupp.embDomain_comapDomain hs⟩
  rw [Set.not_subset] at this
  obtain ⟨t, ht, htr⟩ := this
  rw [Finsupp.prod]
  refine Finset.prod_eq_zero ht ?_
  rw [substOfEmbedding_of_not_mem_range e t htr, zero_pow (Finsupp.mem_support_iff.1 ht)]

theorem killCompl_eq_subst_substOfEmbedding [Finite τ] (f : MvPowerSeries τ R) :
    killCompl e f = subst (substOfEmbedding e) f := by
  classical
  have hs : HasSubst (substOfEmbedding (R := R) e) := hasSubst_of_constantCoeff_zero (constantCoeff_substOfEmbedding e)
  ext x
  rw [coeff_killCompl, coeff_subst hs, finsum_eq_single _ (Finsupp.embDomain e x)]
  · rw [prod_substOfEmbedding_embDomain, coeff_monomial_same, smul_eq_mul, mul_one]
  · intro d hd
    by_cases hr : d ∈ Set.range (Finsupp.embDomain e)
    · obtain ⟨d', rfl⟩ := hr
      rw [prod_substOfEmbedding_embDomain, coeff_monomial, if_neg, smul_zero]
      rintro rfl
      exact hd rfl
    · rw [prod_substOfEmbedding_of_not_mem_range e d hr, map_zero, smul_zero]

theorem killCompl_subst [Finite τ] {ι : Type} [Finite ι] (A : ι → MvPowerSeries τ R)
    (hA : ∀ m, constantCoeff (A m) = 0) (f : MvPowerSeries ι R) :
    killCompl e (subst A f) = subst (fun m => killCompl e (A m)) f := by
  rw [killCompl_eq_subst_substOfEmbedding, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hA)
    (hasSubst_of_constantCoeff_zero (constantCoeff_substOfEmbedding e))]
  congr 1
  funext m
  rw [killCompl_eq_subst_substOfEmbedding]

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {n j : ℕ}

def verticalEmbedding (n j : ℕ) : Desingularization.NonarchimedeanAnalysis.FrameIndex n j ↪ Fin n := Function.Embedding.subtype _

lemma restrictToFiber_eq_killCompl (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) : restrictToFiber (j := j) f = killCompl (verticalEmbedding n j) f := by
  ext I
  rw [coeff_killCompl, Finsupp.embDomain_eq_mapDomain]
  rfl

lemma restrictToFiber_baseToAll (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) : restrictToFiber (j := j) (DeckTransformations.baseToAll hj f) = C (constantCoeff f) := by
  ext I
  rw [restrictToFiber_eq_killCompl, coeff_killCompl, coeff_C]
  split_ifs with hI
  · subst hI
    rw [Finsupp.embDomain_zero, coeff_zero_eq_constantCoeff_apply, NormDetectingFibers.constantCoeff_baseToAll]
  · rw [ArtinSchreierFlows.BaseChangeConjugation.baseToAll_eq_rename, coeff_rename_eq_zero]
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

lemma restrictToFiber_map (g : Q →+* Q) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) : restrictToFiber (j := j) (map g f) = map g (restrictToFiber (j := j) f) := by
  ext I
  rfl

theorem restrictToFiber_subst (hj : j ≤ n) (τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (hτ : ∀ m, constantCoeff (τ m) = 0)
    (σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (hσ : ∀ m, constantCoeff (σ m) = 0)
    (hτσ : ∀ m, τ (Fin.castLE hj m) = DeckTransformations.baseToAll hj (σ m)) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) :
    restrictToFiber (j := j) (subst τ f) = subst (fun l : Desingularization.NonarchimedeanAnalysis.FrameIndex n j => restrictToFiber (j := j) (τ l.1)) (restrictToFiber (j := j) f) := by
  have hρ : ∀ l : Desingularization.NonarchimedeanAnalysis.FrameIndex n j, constantCoeff (restrictToFiber (j := j) (τ l.1)) = 0 := fun l => by
    rw [restrictToFiber_eq_killCompl, ← coeff_zero_eq_constantCoeff_apply, coeff_killCompl, Finsupp.embDomain_zero,
      coeff_zero_eq_constantCoeff_apply, hτ]
  rw [restrictToFiber_eq_killCompl, killCompl_subst _ τ hτ, restrictToFiber_eq_killCompl, killCompl_eq_subst_substOfEmbedding,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (constantCoeff_substOfEmbedding _))
      (hasSubst_of_constantCoeff_zero hρ)]
  congr 1
  funext m
  by_cases hm : j ≤ (m : ℕ)
  · have : m = verticalEmbedding n j ⟨m, hm⟩ := rfl
    rw [this, substOfEmbedding_apply, subst_X (hasSubst_of_constantCoeff_zero hρ), ← restrictToFiber_eq_killCompl]
    rfl
  · have hm' : m = Fin.castLE hj ⟨m, not_le.1 hm⟩ := rfl
    have hnr : m ∉ Set.range (verticalEmbedding n j) := by
      rintro ⟨y, hy⟩
      rw [← hy] at hm
      exact hm y.2
    rw [substOfEmbedding_of_not_mem_range _ _ hnr, ← coe_substAlgHom (hasSubst_of_constantCoeff_zero hρ), map_zero, hm', hτσ,
      ← restrictToFiber_eq_killCompl, restrictToFiber_baseToAll, hσ, map_zero]

end
end Desingularization.LogResolution.DeckTransformations.NormDetectingFibers

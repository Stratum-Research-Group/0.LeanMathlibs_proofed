import Desingularization.LogResolution.IsometricExtensions.BaseVerticalExponents
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.FiberSystems.GenericTaylorMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {n j : ℕ} (hj : j ≤ n) {P : Type u} [NormedField P]

def IsBaseExponent (K : Fin n →₀ ℕ) : Prop := ∀ x : Fin n, j ≤ (x : ℕ) → K x = 0

lemma embDomain_baseExponent {K : Fin n →₀ ℕ} (hK : IsBaseExponent (j := j) K) :
    Finsupp.embDomain (baseEmbedding hj) (baseExponent hj K) = K := by
  ext x
  by_cases h : (x : ℕ) < j
  · have : x = baseEmbedding hj ⟨x, h⟩ := rfl
    rw [this, Finsupp.embDomain_eq_mapDomain, Finsupp.mapDomain_apply_of_injective (baseEmbedding hj).injective, baseExponent_apply]
    rfl
  · rw [Finsupp.embDomain_of_notMem_range, hK x (not_lt.1 h)]
    rintro ⟨m, hm⟩
    apply h
    rw [← hm]
    exact m.2

lemma isBaseExponent_embDomain (L : Fin j →₀ ℕ) : IsBaseExponent (j := j) (Finsupp.embDomain (baseEmbedding hj) L) := by
  intro x hx
  rw [Finsupp.embDomain_of_notMem_range]
  rintro ⟨m, hm⟩
  have : (x : ℕ) < j := by
    rw [← hm]
    exact m.2
  omega

lemma mem_range_mapDomain_iff_isBaseExponent (K : Fin n →₀ ℕ) :
    K ∈ Set.range (Finsupp.mapDomain (baseEmbedding hj)) ↔ IsBaseExponent (j := j) K := by
  constructor
  · rintro ⟨L, rfl⟩
    rw [← Finsupp.embDomain_eq_mapDomain]
    exact isBaseExponent_embDomain hj L
  · intro h
    refine ⟨baseExponent hj K, ?_⟩
    rw [← Finsupp.embDomain_eq_mapDomain]
    exact embDomain_baseExponent hj h

lemma coeff_rename_of_not_isBaseExponent (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) {K : Fin n →₀ ℕ} (hK : ¬ IsBaseExponent (j := j) K) :
    coeff K (rename (baseEmbedding hj) f) = 0 :=
  coeff_rename_eq_zero _ _ (fun h => hK ((mem_range_mapDomain_iff_isBaseExponent hj K).1 h))

lemma coeff_rename_of_isBaseExponent (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) {K : Fin n →₀ ℕ} (hK : IsBaseExponent (j := j) K) :
    coeff K (rename (baseEmbedding hj) f) = coeff (baseExponent hj K) f := by
  conv_lhs => rw [← embDomain_baseExponent hj hK]
  exact coeff_embDomain_rename _ _ _

lemma eq_rename_killCompl_of_varsSubset {f : MvPowerSeries (Fin n) P}
    (hf : Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} f) : f = rename (baseEmbedding hj) (killCompl (baseEmbedding hj) f) := by
  ext K
  by_cases hK : IsBaseExponent (j := j) K
  · rw [coeff_rename_of_isBaseExponent hj _ hK, coeff_killCompl, embDomain_baseExponent hj hK]
  · rw [coeff_rename_of_not_isBaseExponent hj _ hK]
    by_contra h
    apply hK
    intro x hx
    by_contra h2
    have := hf K h x (Finsupp.mem_support_iff.2 h2)
    simp only [Set.mem_setOf_eq] at this
    omega

lemma killCompl_rename (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : killCompl (baseEmbedding hj) (rename (baseEmbedding hj) f) = f :=
  killCompl_rename_app f

lemma killCompl_comp_rename (τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    killCompl (baseEmbedding hj) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (rename (baseEmbedding hj) f)) =
      Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => killCompl (baseEmbedding hj) (τ (baseEmbedding hj m))) f := by
  ext J
  rw [coeff_killCompl, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp]
  rw [← (Finsupp.embDomain_injective (baseEmbedding hj)).tsum_eq
    (f := fun I => coeff I (rename (baseEmbedding hj) f) * coeff (Finsupp.embDomain (baseEmbedding hj) J) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ I))]
  · refine tsum_congr fun I => ?_
    rw [coeff_embDomain_rename, ← coeff_killCompl]
    congr 2
    simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst]
    rw [Finsupp.prod_embDomain]
    simp only [Finsupp.prod, map_prod, map_pow]
  · intro I hI
    by_contra h
    apply hI
    simp only
    rw [coeff_rename_of_not_isBaseExponent hj, zero_mul]
    intro hB
    exact h ⟨baseExponent hj I, embDomain_baseExponent hj hB⟩

lemma evalTsum_rename (a : Fin n → P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    Desingularization.NonarchimedeanAnalysis.evalTsum a (rename (baseEmbedding hj) f) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => a (baseEmbedding hj m)) f := by
  unfold Desingularization.NonarchimedeanAnalysis.evalTsum
  rw [← (Finsupp.embDomain_injective (baseEmbedding hj)).tsum_eq
    (f := fun I => coeff I (rename (baseEmbedding hj) f) * I.prod fun m e => a m ^ e)]
  · refine tsum_congr fun I => ?_
    rw [coeff_embDomain_rename, Finsupp.prod_embDomain]
  · intro I hI
    by_contra h
    apply hI
    simp only
    rw [coeff_rename_of_not_isBaseExponent hj, zero_mul]
    intro hB
    exact h ⟨baseExponent hj I, embDomain_baseExponent hj hB⟩

lemma coeff_formalPartialDeriv {σ : Type} (m : σ) (f : MvPowerSeries σ P) (I : σ →₀ ℕ) :
    coeff I (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m f) = ((I m + 1 : ℕ) : P) * coeff (I + Finsupp.single m 1) f := rfl

lemma isBaseExponent_add_single_iff (K : Fin n →₀ ℕ) (l : Fin j) :
    IsBaseExponent (j := j) (K + Finsupp.single (baseEmbedding hj l) 1) ↔ IsBaseExponent (j := j) K := by
  have hl : ((baseEmbedding hj l : Fin n) : ℕ) < j := l.2
  constructor
  · intro h x hx
    have := h x hx
    rw [Finsupp.add_apply] at this
    omega
  · intro h x hx
    rw [Finsupp.add_apply, h x hx, Finsupp.single_apply, if_neg (by rintro rfl; omega)]
    rfl

lemma baseExponent_single (l : Fin j) (c : ℕ) : baseExponent hj (Finsupp.single (baseEmbedding hj l) c) = Finsupp.single l c := by
  ext m
  rw [baseExponent_apply, Finsupp.single_apply, Finsupp.single_apply]
  exact if_congr ⟨fun h => (baseEmbedding hj).injective h, fun h => by rw [h]; rfl⟩ rfl rfl

lemma formalPartialDeriv_rename_baseEmbedding (l : Fin j) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    Desingularization.NonarchimedeanAnalysis.formalPartialDeriv (baseEmbedding hj l) (rename (baseEmbedding hj) f) = rename (baseEmbedding hj) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l f) := by
  ext K
  rw [coeff_formalPartialDeriv]
  by_cases hK : IsBaseExponent (j := j) K
  · have h2 := (isBaseExponent_add_single_iff hj K l).2 hK
    rw [coeff_rename_of_isBaseExponent hj _ h2, coeff_rename_of_isBaseExponent hj _ hK, coeff_formalPartialDeriv, baseExponent_add, baseExponent_single]
    rfl
  · have h2 : ¬ IsBaseExponent (j := j) (K + Finsupp.single (baseEmbedding hj l) 1) := fun h =>
      hK ((isBaseExponent_add_single_iff hj K l).1 h)
    rw [coeff_rename_of_not_isBaseExponent hj _ h2, coeff_rename_of_not_isBaseExponent hj _ hK, mul_zero]

lemma formalPartialDeriv_rename_of_le {l : Fin n} (hl : j ≤ (l : ℕ)) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l (rename (baseEmbedding hj) f) = 0 := by
  ext K
  rw [coeff_formalPartialDeriv, map_zero, coeff_rename_of_not_isBaseExponent hj, mul_zero]
  intro h
  have := h l hl
  rw [Finsupp.add_apply, Finsupp.single_apply, if_pos rfl] at this
  omega

end
end Desingularization.LogResolution.FiberSystems.GenericTaylorMap

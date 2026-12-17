import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.BlockDecomposition
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FirstOrderDerivations
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

section
variable {n j : ℕ} (hj : j ≤ n) {P : Type u} [NormedField P]

def IsInBall (K : Fin n →₀ ℕ) : Prop := ∀ x : Fin n, j ≤ (x : ℕ) → K x = 0

lemma embDomain_fstBlock {K : Fin n →₀ ℕ} (hK : IsInBall (j := j) K) :
    Finsupp.embDomain (embedding hj) (unitPart hj K) = K := by
  ext x
  by_cases h : (x : ℕ) < j
  · have : x = embedding hj ⟨x, h⟩ := rfl
    rw [this, Finsupp.embDomain_eq_mapDomain, Finsupp.mapDomain_apply_of_injective (embedding hj).injective, fstBlock_apply]; rfl
  · rw [Finsupp.embDomain_of_notMem_range, hK x (not_lt.1 h)]
    rintro ⟨m, hm⟩
    apply h; rw [← hm]; exact m.2

lemma mem_range_embDomain (L : Fin j →₀ ℕ) : IsInBall (j := j) (Finsupp.embDomain (embedding hj) L) := by
  intro x hx
  rw [Finsupp.embDomain_of_notMem_range]
  rintro ⟨m, hm⟩
  have : (x : ℕ) < j := by rw [← hm]; exact m.2
  omega

lemma mem_range_iff (K : Fin n →₀ ℕ) :
    K ∈ Set.range (Finsupp.mapDomain (embedding hj)) ↔ IsInBall (j := j) K := by
  constructor
  · rintro ⟨L, rfl⟩
    rw [← Finsupp.embDomain_eq_mapDomain]; exact mem_range_embDomain hj L
  · intro h
    exact ⟨unitPart hj K, by rw [← Finsupp.embDomain_eq_mapDomain]; exact embDomain_fstBlock hj h⟩

lemma coeff_rename_of_not_mem_range (f : GlobalFrames.series j P) {K : Fin n →₀ ℕ} (hK : ¬ IsInBall (j := j) K) :
    coeff K (rename (embedding hj) f) = 0 :=
  coeff_rename_eq_zero _ _ (fun h => hK ((mem_range_iff hj K).1 h))

lemma coeff_rename_of_mem_range (f : GlobalFrames.series j P) {K : Fin n →₀ ℕ} (hK : IsInBall (j := j) K) :
    coeff K (rename (embedding hj) f) = coeff (unitPart hj K) f := by
  conv_lhs => rw [← embDomain_fstBlock hj hK]
  exact coeff_embDomain_rename _ _ _

lemma eq_rename_of_vars_subset {f : MvPowerSeries (Fin n) P}
    (hf : SupportedIn {m : Fin n | (m : ℕ) < j} f) : f = rename (embedding hj) (killCompl (embedding hj) f) := by
  ext K
  by_cases hK : IsInBall (j := j) K
  · rw [coeff_rename_of_mem_range hj _ hK, coeff_killCompl, embDomain_fstBlock hj hK]
  · rw [coeff_rename_of_not_mem_range hj _ hK]
    by_contra h
    apply hK
    intro x hx
    by_contra h2
    have := hf K h x (Finsupp.mem_support_iff.2 h2)
    simp only [Set.mem_setOf_eq] at this
    omega

lemma evalSndZero_rename (f : GlobalFrames.series j P) : killCompl (embedding hj) (rename (embedding hj) f) = f :=
  killCompl_rename_app f

lemma evalSndZero_comp_rename (τ : Fin n → GlobalFrames.series n P) (f : GlobalFrames.series j P) :
    killCompl (embedding hj) (GlobalFrames.comparison τ (rename (embedding hj) f)) =
      GlobalFrames.comparison (fun m => killCompl (embedding hj) (τ (embedding hj m))) f := by
  ext J
  rw [coeff_killCompl, SeriesComposition.coeff_comp, SeriesComposition.coeff_comp]
  rw [← (Finsupp.embDomain_injective (embedding hj)).tsum_eq
    (f := fun I => coeff I (rename (embedding hj) f) * coeff (Finsupp.embDomain (embedding hj) J) (SeriesComposition.monomialSet τ I))]
  · refine tsum_congr fun I => ?_
    rw [coeff_embDomain_rename, ← coeff_killCompl]
    congr 2
    simp only [SeriesComposition.monomialSet]
    rw [Finsupp.prod_embDomain]
    simp only [Finsupp.prod, map_prod, map_pow]
  · intro I hI
    by_contra h
    apply hI
    simp only
    rw [coeff_rename_of_not_mem_range hj, zero_mul]
    intro hB
    exact h ⟨unitPart hj I, embDomain_fstBlock hj hB⟩

lemma eval_rename (a : Fin n → P) (f : GlobalFrames.series j P) :
    evalAt a (rename (embedding hj) f) = evalAt (fun m => a (embedding hj m)) f := by
  unfold evalAt
  rw [← (Finsupp.embDomain_injective (embedding hj)).tsum_eq
    (f := fun I => coeff I (rename (embedding hj) f) * I.prod fun m e => a m ^ e)]
  · refine tsum_congr fun I => ?_
    rw [coeff_embDomain_rename, Finsupp.prod_embDomain]
  · intro I hI
    by_contra h
    apply hI
    simp only
    rw [coeff_rename_of_not_mem_range hj, zero_mul]
    intro hB
    exact h ⟨unitPart hj I, embDomain_fstBlock hj hB⟩

lemma coeff_pderiv {σ : Type} (m : σ) (f : MvPowerSeries σ P) (I : σ →₀ ℕ) :
    coeff I (pairing m f) = ((I m + 1 : ℕ) : P) * coeff (I + Finsupp.single m 1) f := rfl

lemma mem_range_add_single_iff (K : Fin n →₀ ℕ) (l : Fin j) :
    IsInBall (j := j) (K + Finsupp.single (embedding hj l) 1) ↔ IsInBall (j := j) K := by
  have hl : ((embedding hj l : Fin n) : ℕ) < j := l.2
  constructor
  · intro h x hx
    have := h x hx
    rw [Finsupp.add_apply] at this; omega
  · intro h x hx
    rw [Finsupp.add_apply, h x hx, Finsupp.single_apply, if_neg (by rintro rfl; omega)]
    rfl

lemma fstBlock_single (l : Fin j) (c : ℕ) : unitPart hj (Finsupp.single (embedding hj l) c) = Finsupp.single l c := by
  ext m
  rw [fstBlock_apply, Finsupp.single_apply, Finsupp.single_apply]
  exact if_congr ⟨fun h => (embedding hj).injective h, fun h => by rw [h]; rfl⟩ rfl rfl

lemma pderiv_rename_fst (l : Fin j) (f : GlobalFrames.series j P) :
    pairing (embedding hj l) (rename (embedding hj) f) = rename (embedding hj) (pairing l f) := by
  ext K
  rw [coeff_pderiv]
  by_cases hK : IsInBall (j := j) K
  · have h2 := (mem_range_add_single_iff hj K l).2 hK
    rw [coeff_rename_of_mem_range hj _ h2, coeff_rename_of_mem_range hj _ hK, coeff_pderiv, fstBlock_add, fstBlock_single]
    rfl
  · have h2 : ¬ IsInBall (j := j) (K + Finsupp.single (embedding hj l) 1) := fun h =>
      hK ((mem_range_add_single_iff hj K l).1 h)
    rw [coeff_rename_of_not_mem_range hj _ h2, coeff_rename_of_not_mem_range hj _ hK, mul_zero]

lemma pderiv_rename_of_not_mem {l : Fin n} (hl : j ≤ (l : ℕ)) (f : GlobalFrames.series j P) :
    pairing l (rename (embedding hj) f) = 0 := by
  ext K
  rw [coeff_pderiv, map_zero, coeff_rename_of_not_mem_range hj, mul_zero]
  intro h
  have := h l hl
  rw [Finsupp.add_apply, Finsupp.single_apply, if_pos rfl] at this
  omega

end
end Desingularization.SemistableReduction.RegularModels.HullDynamics.FirstOrderDerivations

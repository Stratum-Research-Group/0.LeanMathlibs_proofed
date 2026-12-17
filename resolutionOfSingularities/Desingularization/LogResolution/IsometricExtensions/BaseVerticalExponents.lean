import Desingularization.LogResolution.IsometricExtensions.HomogeneousPolydiscTangent
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.FiberSystems.GenericTaylorMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {n j : ℕ} (hj : j ≤ n)

abbrev baseEmbedding : Fin j ↪ Fin n := Fin.castLEEmb hj

noncomputable def combineExponents (J : Fin j →₀ ℕ) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.mapDomain (Fin.castLE hj) J + Finsupp.mapDomain Subtype.val I

noncomputable def baseExponent (K : Fin n →₀ ℕ) : Fin j →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun m => K (Fin.castLE hj m)

noncomputable def verticalExponent (j : ℕ) (K : Fin n →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun m => K m.1

lemma baseExponent_apply (K : Fin n →₀ ℕ) (m : Fin j) : baseExponent hj K m = K (Fin.castLE hj m) := rfl

lemma verticalExponent_apply (K : Fin n →₀ ℕ) (m : Desingularization.NonarchimedeanAnalysis.FrameIndex n j) : verticalExponent j K m = K m.1 := rfl

lemma combineExponents_apply_castLE (J : Fin j →₀ ℕ) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) (m : Fin j) :
    combineExponents hj J I (Fin.castLE hj m) = J m := by
  unfold combineExponents
  rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective (Fin.castLE_injective hj),
    Finsupp.mapDomain_of_notMem_range, add_zero]
  rintro ⟨l, hl⟩
  have h1 : ((Fin.castLE hj m : Fin n) : ℕ) = m := rfl
  have h2 := l.2
  rw [hl, h1] at h2
  exact absurd m.2 (not_lt.2 h2)

lemma combineExponents_apply_frameIndex (J : Fin j →₀ ℕ) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) (l : Desingularization.NonarchimedeanAnalysis.FrameIndex n j) :
    combineExponents hj J I l.1 = I l := by
  unfold combineExponents
  rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Subtype.val_injective,
    Finsupp.mapDomain_of_notMem_range, zero_add]
  rintro ⟨m, hm⟩
  have h1 : ((Fin.castLE hj m : Fin n) : ℕ) = m := rfl
  have h2 := l.2
  rw [← hm, h1] at h2
  exact absurd m.2 (not_lt.2 h2)

lemma baseExponent_combineExponents (J : Fin j →₀ ℕ) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : baseExponent hj (combineExponents hj J I) = J := by
  ext m
  rw [baseExponent_apply, combineExponents_apply_castLE]

lemma verticalExponent_combineExponents (J : Fin j →₀ ℕ) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : verticalExponent j (combineExponents hj J I) = I := by
  ext m
  rw [verticalExponent_apply, combineExponents_apply_frameIndex]

lemma combineExponents_baseExponent_verticalExponent (K : Fin n →₀ ℕ) : combineExponents hj (baseExponent hj K) (verticalExponent j K) = K := by
  ext m
  by_cases h : (m : ℕ) < j
  · have : m = Fin.castLE hj ⟨m, h⟩ := rfl
    rw [this, combineExponents_apply_castLE, baseExponent_apply]
  · have : m = (⟨m, not_lt.1 h⟩ : Desingularization.NonarchimedeanAnalysis.FrameIndex n j).1 := rfl
    rw [this, combineExponents_apply_frameIndex, verticalExponent_apply]

lemma baseExponent_add (K L : Fin n →₀ ℕ) : baseExponent hj (K + L) = baseExponent hj K + baseExponent hj L := by
  ext m
  simp [baseExponent_apply]

lemma verticalExponent_add (K L : Fin n →₀ ℕ) : verticalExponent j (K + L) = verticalExponent j K + verticalExponent j L := by
  ext m
  simp [verticalExponent_apply]

lemma combineExponents_add (J J' : Fin j →₀ ℕ) (I I' : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    combineExponents hj J I + combineExponents hj J' I' = combineExponents hj (J + J') (I + I') := by
  unfold combineExponents
  rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add]
  abel

lemma combineExponents_zero (J : Fin j →₀ ℕ) : combineExponents hj J 0 = Finsupp.embDomain (baseEmbedding hj) J := by
  unfold combineExponents
  rw [Finsupp.mapDomain_zero, add_zero, Finsupp.embDomain_eq_mapDomain]
  rfl

lemma sum_antidiagonal_eq_sum_base_vertical {R : Type*} [AddCommMonoid R] (K : Fin n →₀ ℕ)
    (F : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) → R) :
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal K, F x.1 x.2 =
      ∑ y ∈ Finset.HasAntidiagonal.antidiagonal (verticalExponent j K), ∑ z ∈ Finset.HasAntidiagonal.antidiagonal (baseExponent hj K),
        F (combineExponents hj z.1 y.1) (combineExponents hj z.2 y.2) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun x => ((verticalExponent j x.1, verticalExponent j x.2), (baseExponent hj x.1, baseExponent hj x.2)))
    (fun w => (combineExponents hj w.2.1 w.1.1, combineExponents hj w.2.2 w.1.2)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_product] at hx ⊢
    rw [← verticalExponent_add, ← baseExponent_add, hx]
    exact ⟨rfl, rfl⟩
  · intro w hw
    simp only [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_product] at hw ⊢
    rw [combineExponents_add, hw.1, hw.2, combineExponents_baseExponent_verticalExponent]
  · intro x _
    simp [combineExponents_baseExponent_verticalExponent]
  · intro w _
    simp [baseExponent_combineExponents, verticalExponent_combineExponents]
  · intro x _
    simp [combineExponents_baseExponent_verticalExponent]

variable {P : Type u} [NormedField P]

lemma coeff_fiberCoeff (f : MvPowerSeries (Fin n) P) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) (J : Fin j →₀ ℕ) :
    coeff J (DeckTransformations.fiberCoeff hj f I) = coeff (combineExponents hj J I) f := rfl

lemma fiberCoeff_mul_eq_sum_antidiagonal (f g : MvPowerSeries (Fin n) P) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    DeckTransformations.fiberCoeff hj (f * g) I = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal I, DeckTransformations.fiberCoeff hj f x.1 * DeckTransformations.fiberCoeff hj g x.2 := by
  ext J
  rw [coeff_fiberCoeff, coeff_mul, sum_antidiagonal_eq_sum_base_vertical hj _ (fun a b => coeff a f * coeff b g), verticalExponent_combineExponents,
    baseExponent_combineExponents, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [coeff_mul]
  rfl

lemma fiberCoeff_add (f g : MvPowerSeries (Fin n) P) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    DeckTransformations.fiberCoeff hj (f + g) I = DeckTransformations.fiberCoeff hj f I + DeckTransformations.fiberCoeff hj g I := by
  ext J
  simp [coeff_fiberCoeff]

lemma fiberCoeff_zero_eq_killCompl (f : MvPowerSeries (Fin n) P) :
    DeckTransformations.fiberCoeff hj f 0 = killCompl (baseEmbedding hj) f := by
  ext J
  rw [coeff_fiberCoeff, coeff_killCompl, combineExponents_zero]

end
end Desingularization.LogResolution.FiberSystems.GenericTaylorMap

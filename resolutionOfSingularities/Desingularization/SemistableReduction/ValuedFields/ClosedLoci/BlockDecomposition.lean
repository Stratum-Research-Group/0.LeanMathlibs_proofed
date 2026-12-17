import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.StandardPropertyDatum
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FirstOrderDerivations
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

section
variable {n j : ℕ} (hj : j ≤ n)

abbrev embedding : Fin j ↪ Fin n := Fin.castLEEmb hj

noncomputable def glue (J : Fin j →₀ ℕ) (I : valuationVector n j →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.mapDomain (Fin.castLE hj) J + Finsupp.mapDomain Subtype.val I

noncomputable def unitPart (K : Fin n →₀ ℕ) : Fin j →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun m => K (Fin.castLE hj m)

noncomputable def valuationPart (j : ℕ) (K : Fin n →₀ ℕ) : valuationVector n j →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun m => K m.1

lemma fstBlock_apply (K : Fin n →₀ ℕ) (m : Fin j) : unitPart hj K m = K (Fin.castLE hj m) := rfl
lemma sndBlock_apply (K : Fin n →₀ ℕ) (m : valuationVector n j) : valuationPart j K m = K m.1 := rfl

lemma combine_apply_fst (J : Fin j →₀ ℕ) (I : valuationVector n j →₀ ℕ) (m : Fin j) :
    glue hj J I (Fin.castLE hj m) = J m := by
  unfold glue
  rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective (Fin.castLE_injective hj),
    Finsupp.mapDomain_of_notMem_range, add_zero]
  rintro ⟨l, hl⟩
  have h1 : ((Fin.castLE hj m : Fin n) : ℕ) = m := rfl
  have h2 := l.2
  rw [hl, h1] at h2
  exact absurd m.2 (not_lt.2 h2)

lemma combine_apply_snd (J : Fin j →₀ ℕ) (I : valuationVector n j →₀ ℕ) (l : valuationVector n j) :
    glue hj J I l.1 = I l := by
  unfold glue
  rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Subtype.val_injective,
    Finsupp.mapDomain_of_notMem_range, zero_add]
  rintro ⟨m, hm⟩
  have h1 : ((Fin.castLE hj m : Fin n) : ℕ) = m := rfl
  have h2 := l.2
  rw [← hm, h1] at h2
  exact absurd m.2 (not_lt.2 h2)

lemma fstBlock_combine (J : Fin j →₀ ℕ) (I : valuationVector n j →₀ ℕ) : unitPart hj (glue hj J I) = J := by
  ext m; rw [fstBlock_apply, combine_apply_fst]

lemma sndBlock_combine (J : Fin j →₀ ℕ) (I : valuationVector n j →₀ ℕ) : valuationPart j (glue hj J I) = I := by
  ext m; rw [sndBlock_apply, combine_apply_snd]

lemma combine_fstBlock_sndBlock (K : Fin n →₀ ℕ) : glue hj (unitPart hj K) (valuationPart j K) = K := by
  ext m
  by_cases h : (m : ℕ) < j
  · have : m = Fin.castLE hj ⟨m, h⟩ := rfl
    rw [this, combine_apply_fst, fstBlock_apply]
  · have : m = (⟨m, not_lt.1 h⟩ : valuationVector n j).1 := rfl
    rw [this, combine_apply_snd, sndBlock_apply]

lemma fstBlock_add (K L : Fin n →₀ ℕ) : unitPart hj (K + L) = unitPart hj K + unitPart hj L := by
  ext m; simp [fstBlock_apply]

lemma sndBlock_add (K L : Fin n →₀ ℕ) : valuationPart j (K + L) = valuationPart j K + valuationPart j L := by
  ext m; simp [sndBlock_apply]

lemma combine_add (J J' : Fin j →₀ ℕ) (I I' : valuationVector n j →₀ ℕ) :
    glue hj J I + glue hj J' I' = glue hj (J + J') (I + I') := by
  unfold glue; rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add]; abel

lemma combine_zero (J : Fin j →₀ ℕ) : glue hj J 0 = Finsupp.embDomain (embedding hj) J := by
  unfold glue
  rw [Finsupp.mapDomain_zero, add_zero, Finsupp.embDomain_eq_mapDomain]; rfl

lemma sum_antidiagonal_eq_sum_split {R : Type*} [AddCommMonoid R] (K : Fin n →₀ ℕ)
    (F : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) → R) :
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal K, F x.1 x.2 =
      ∑ y ∈ Finset.HasAntidiagonal.antidiagonal (valuationPart j K), ∑ z ∈ Finset.HasAntidiagonal.antidiagonal (unitPart hj K),
        F (glue hj z.1 y.1) (glue hj z.2 y.2) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun x => ((valuationPart j x.1, valuationPart j x.2), (unitPart hj x.1, unitPart hj x.2)))
    (fun w => (glue hj w.2.1 w.1.1, glue hj w.2.2 w.1.2)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_product] at hx ⊢
    rw [← sndBlock_add, ← fstBlock_add, hx]; exact ⟨rfl, rfl⟩
  · intro w hw
    simp only [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_product] at hw ⊢
    rw [combine_add, hw.1, hw.2, combine_fstBlock_sndBlock]
  · intro x _
    simp [combine_fstBlock_sndBlock]
  · intro w _
    simp [fstBlock_combine, sndBlock_combine]
  · intro x _
    simp [combine_fstBlock_sndBlock]

variable {P : Type u} [NormedField P]

lemma sndCoeff_apply (f : MvPowerSeries (Fin n) P) (I : valuationVector n j →₀ ℕ) (J : Fin j →₀ ℕ) :
    coeff J (AffineSemistableModels.coordinateValuation hj f I) = coeff (glue hj J I) f := rfl

lemma sndCoeff_mul (f g : MvPowerSeries (Fin n) P) (I : valuationVector n j →₀ ℕ) :
    AffineSemistableModels.coordinateValuation hj (f * g) I = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal I, AffineSemistableModels.coordinateValuation hj f x.1 * AffineSemistableModels.coordinateValuation hj g x.2 := by
  ext J
  rw [sndCoeff_apply, coeff_mul, sum_antidiagonal_eq_sum_split hj _ (fun a b => coeff a f * coeff b g), sndBlock_combine,
    fstBlock_combine, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [coeff_mul]; rfl

lemma sndCoeff_add (f g : MvPowerSeries (Fin n) P) (I : valuationVector n j →₀ ℕ) :
    AffineSemistableModels.coordinateValuation hj (f + g) I = AffineSemistableModels.coordinateValuation hj f I + AffineSemistableModels.coordinateValuation hj g I := by
  ext J; simp [sndCoeff_apply]

lemma sndCoeff_zero_eq_evalSndZero (f : MvPowerSeries (Fin n) P) :
    AffineSemistableModels.coordinateValuation hj f 0 = killCompl (embedding hj) f := by
  ext J; rw [sndCoeff_apply, coeff_killCompl, combine_zero]

end
end Desingularization.SemistableReduction.RegularModels.HullDynamics.FirstOrderDerivations

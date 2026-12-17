import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.LargeIndexTransfer
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FirstOrderDerivations
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

section
variable {n j : ℕ} (hj : j ≤ n) {P : Type u} [NormedField P]

lemma combine_eq_zero_iff (J : Fin j →₀ ℕ) (I : valuationVector n j →₀ ℕ) : glue hj J I = 0 ↔ J = 0 ∧ I = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← fstBlock_combine hj J I, h]; ext m; rfl
    · rw [← sndBlock_combine hj J I, h]; ext m; rfl
  · rintro ⟨rfl, rfl⟩
    simp [glue]

lemma sndCoeff_one (I : valuationVector n j →₀ ℕ) :
    AffineSemistableModels.coordinateValuation hj (1 : MvPowerSeries (Fin n) P) I = if I = 0 then 1 else 0 := by
  classical
  ext J
  rw [sndCoeff_apply, coeff_one]
  by_cases hI : I = 0
  · subst hI
    rw [if_pos rfl, coeff_one]
    simp only [combine_eq_zero_iff, and_true]
  · rw [if_neg hI, map_zero, if_neg]
    intro h; exact hI ((combine_eq_zero_iff hj J I).1 h).2

lemma sndCoeff_zero (I : valuationVector n j →₀ ℕ) : AffineSemistableModels.coordinateValuation hj (0 : MvPowerSeries (Fin n) P) I = 0 := by
  ext J; simp [sndCoeff_apply]

lemma sndCoeff_neg (f : MvPowerSeries (Fin n) P) (I : valuationVector n j →₀ ℕ) :
    AffineSemistableModels.coordinateValuation hj (-f) I = -AffineSemistableModels.coordinateValuation hj f I := by
  ext J; simp [sndCoeff_apply]

lemma sndCoeff_rename (f : GlobalFrames.series j P) (I : valuationVector n j →₀ ℕ) :
    AffineSemistableModels.coordinateValuation hj (rename (embedding hj) f) I = if I = 0 then f else 0 := by
  ext J
  rw [sndCoeff_apply]
  split_ifs with h
  · subst h
    rw [combine_zero, coeff_embDomain_rename]
  · rw [coeff_rename_of_not_mem_range hj, map_zero]
    intro hB
    apply h
    ext l
    have := hB l.1 l.2
    rw [combine_apply_snd] at this
    simp [this]

lemma sndCoeff_pderiv_snd (f : MvPowerSeries (Fin n) P) (l : valuationVector n j) :
    AffineSemistableModels.coordinateValuation hj (pairing l.1 f) 0 = AffineSemistableModels.coordinateValuation hj f (Finsupp.single l 1) := by
  ext J
  rw [sndCoeff_apply, sndCoeff_apply, coeff_pderiv]
  have h1 : (glue hj J 0) l.1 = 0 := by rw [combine_apply_snd]; rfl
  rw [h1, zero_add, Nat.cast_one, one_mul]
  congr 1
  rw [show Finsupp.single l.1 1 = glue hj 0 (Finsupp.single l 1) by
    ext m
    by_cases hm : (m : ℕ) < j
    · have : m = Fin.castLE hj ⟨m, hm⟩ := rfl
      rw [this, combine_apply_fst, Finsupp.single_apply, if_neg]
      · rfl
      · intro h; have := congrArg Fin.val h; simp at this; have := l.2; omega
    · have : m = (⟨m, not_lt.1 hm⟩ : valuationVector n j).1 := rfl
      rw [this, combine_apply_snd, Finsupp.single_apply, Finsupp.single_apply]
      congr 1
      exact propext ⟨fun h => Subtype.ext h, fun h => by rw [h]⟩, combine_add, add_zero, zero_add]

lemma sndCoeff_pderiv_fst (f : MvPowerSeries (Fin n) P) (b : Fin j) :
    AffineSemistableModels.coordinateValuation hj (pairing (Fin.castLE hj b) f) 0 = pairing b (AffineSemistableModels.coordinateValuation hj f 0) := by
  ext J
  rw [sndCoeff_apply, coeff_pderiv, coeff_pderiv, sndCoeff_apply, combine_apply_fst]
  congr 2
  rw [show Finsupp.single (Fin.castLE hj b) 1 = glue hj (Finsupp.single b 1) 0 by
    rw [combine_zero, Finsupp.embDomain_single]; rfl, combine_add, add_zero]

end

section
variable {n j : ℕ} (hj : j ≤ n) {P Q : Type u} [NormedField P] [CommRing Q]

lemma fstBlock_zero : unitPart hj (0 : Fin n →₀ ℕ) = 0 := by ext m; rfl
lemma sndBlock_zero : valuationPart j (0 : Fin n →₀ ℕ) = 0 := by ext m; rfl

lemma coeff_rename_eq_of_mem_range (f : MvPowerSeries (Fin j) Q) {K : Fin n →₀ ℕ} (hK : IsInBall (j := j) K) :
    coeff K (rename (embedding hj) f) = coeff (unitPart hj K) f := by
  conv_lhs => rw [← embDomain_fstBlock hj hK]
  exact coeff_embDomain_rename _ _ _

lemma coeff_rename_eq_zero_of_not_mem_range (f : MvPowerSeries (Fin j) Q) {K : Fin n →₀ ℕ} (hK : ¬ IsInBall (j := j) K) :
    coeff K (rename (embedding hj) f) = 0 :=
  coeff_rename_eq_zero _ _ (fun h => hK ((mem_range_iff hj K).1 h))

variable (R : Subring (GlobalFrames.series j P)) (φ : R →+* MvPowerSeries (Fin j) Q)

def seriesRing : Subring (MvPowerSeries (Fin n) P) where
  carrier := {f | ∀ I, AffineSemistableModels.coordinateValuation hj f I ∈ R}
  mul_mem' := by
    intro f g hf hg I
    show AffineSemistableModels.coordinateValuation hj (f * g) I ∈ R
    rw [sndCoeff_mul]
    exact Subring.sum_mem _ fun x _ => R.mul_mem (hf _) (hg _)
  one_mem' := by
    intro I
    show AffineSemistableModels.coordinateValuation hj 1 I ∈ R
    rw [sndCoeff_one]; split_ifs
    · exact R.one_mem
    · exact R.zero_mem
  add_mem' := by
    intro f g hf hg I
    show AffineSemistableModels.coordinateValuation hj (f + g) I ∈ R
    rw [sndCoeff_add]; exact R.add_mem (hf I) (hg I)
  zero_mem' := by
    intro I
    show AffineSemistableModels.coordinateValuation hj 0 I ∈ R
    rw [sndCoeff_zero]; exact R.zero_mem
  neg_mem' := by
    intro f hf I
    show AffineSemistableModels.coordinateValuation hj (-f) I ∈ R
    rw [sndCoeff_neg]; exact R.neg_mem (hf I)

variable {R}

noncomputable def valuationRing (f : seriesRing hj R) (I : valuationVector n j →₀ ℕ) : R := ⟨AffineSemistableModels.coordinateValuation hj f I, f.2 I⟩

noncomputable def flatFamily (f : seriesRing hj R) : MvPowerSeries (Fin n) Q :=
  fun K => coeff (unitPart hj K) (φ (valuationRing hj f (valuationPart j K)))

lemma coeff_flatten (f : seriesRing hj R) (K : Fin n →₀ ℕ) :
    coeff K (flatFamily hj φ f) = coeff (unitPart hj K) (φ (valuationRing hj f (valuationPart j K))) := rfl

lemma sndReduction_mul (f g : seriesRing hj R) (I : valuationVector n j →₀ ℕ) :
    valuationRing hj (f * g) I = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal I, valuationRing hj f x.1 * valuationRing hj g x.2 := by
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finsetSum]
  simp only [valuationRing, Subring.coe_mul]
  rw [sndCoeff_mul]

noncomputable def flatHom : seriesRing hj R →+* MvPowerSeries (Fin n) Q where
  toFun := flatFamily hj φ
  map_one' := by
    classical
    ext K
    rw [coeff_flatten, coeff_one]
    have h1 : valuationRing hj (1 : seriesRing hj R) (valuationPart j K) = if valuationPart j K = 0 then 1 else 0 := by
      apply Subtype.ext
      simp only [valuationRing]
      rw [show ((1 : seriesRing hj R) : MvPowerSeries (Fin n) P) = 1 from rfl, sndCoeff_one]
      split_ifs <;> rfl
    rw [h1]
    by_cases hv : valuationPart j K = 0
    · rw [if_pos hv, map_one, coeff_one]
      congr 1
      apply propext
      constructor
      · intro hu; rw [← combine_fstBlock_sndBlock hj K, hu, hv]; simp [glue]
      · intro hK; rw [hK]; exact fstBlock_zero hj
    · rw [if_neg hv, map_zero, map_zero, if_neg]
      intro hK; apply hv; rw [hK]; exact sndBlock_zero
  map_mul' f g := by
    ext K
    rw [coeff_flatten, coeff_mul, sum_antidiagonal_eq_sum_split hj K
      (fun a b => coeff a (flatFamily hj φ f) * coeff b (flatFamily hj φ g)), sndReduction_mul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_mul, coeff_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [coeff_flatten, coeff_flatten, fstBlock_combine, sndBlock_combine, fstBlock_combine, sndBlock_combine]
  map_zero' := by
    ext K
    rw [coeff_flatten]
    have : valuationRing hj (0 : seriesRing hj R) (valuationPart j K) = 0 := Subtype.ext (sndCoeff_zero hj _)
    rw [this, map_zero, map_zero, map_zero]
  map_add' f g := by
    ext K
    rw [map_add, coeff_flatten, coeff_flatten, coeff_flatten]
    have : valuationRing hj (f + g) (valuationPart j K) = valuationRing hj f (valuationPart j K) + valuationRing hj g (valuationPart j K) :=
      Subtype.ext (sndCoeff_add hj _ _ _)
    rw [this, map_add, map_add]

lemma flattenHom_apply (f : seriesRing hj R) : flatHom hj φ f = flatFamily hj φ f := rfl

lemma rename_mem_subring {β : GlobalFrames.series j P} (hβ : β ∈ R) : rename (embedding hj) β ∈ seriesRing hj R := by
  intro I
  show AffineSemistableModels.coordinateValuation hj _ I ∈ R
  rw [sndCoeff_rename]; split_ifs
  · exact hβ
  · exact R.zero_mem

lemma flattenHom_rename {β : GlobalFrames.series j P} (hβ : β ∈ R) :
    flatHom hj φ ⟨rename (embedding hj) β, rename_mem_subring hj hβ⟩ = rename (embedding hj) (φ ⟨β, hβ⟩) := by
  ext K
  rw [flattenHom_apply, coeff_flatten]
  by_cases hK : IsInBall (j := j) K
  · rw [coeff_rename_eq_of_mem_range hj _ hK]
    have hv : valuationPart j K = 0 := by ext l; exact hK l.1 l.2
    congr 2
    apply Subtype.ext
    simp only [valuationRing]
    rw [hv, sndCoeff_rename, if_pos rfl]
  · rw [coeff_rename_eq_zero_of_not_mem_range hj _ hK]
    have hv : valuationPart j K ≠ 0 := by
      intro hv; apply hK; intro x hx
      have := congrArg (fun I => I ⟨x, hx⟩) hv
      simpa [sndBlock_apply] using this
    have : valuationRing hj ⟨rename (embedding hj) β, rename_mem_subring hj hβ⟩ (valuationPart j K) = 0 := by
      apply Subtype.ext
      simp only [valuationRing]
      rw [sndCoeff_rename, if_neg hv]; rfl
    rw [this, map_zero, map_zero]

lemma coeff_single_flattenHom_fst (f : seriesRing hj R) (b : Fin j) :
    coeff (Finsupp.single (Fin.castLE hj b) 1) (flatHom hj φ f) =
      coeff (Finsupp.single b 1) (φ (valuationRing hj f 0)) := by
  rw [flattenHom_apply, coeff_flatten]
  have h1 : unitPart hj (Finsupp.single (Fin.castLE hj b) 1) = Finsupp.single b 1 := fstBlock_single hj b 1
  have h2 : valuationPart j (Finsupp.single (Fin.castLE hj b) 1) = 0 := by
    ext l
    rw [sndBlock_apply, Finsupp.single_apply, if_neg]
    · rfl
    · intro h; have := congrArg Fin.val h; have := l.2; simp at *; omega
  rw [h1, h2]

lemma coeff_single_flattenHom_snd (f : seriesRing hj R) (l : valuationVector n j) :
    coeff (Finsupp.single l.1 1) (flatHom hj φ f) =
      constantCoeff (φ (valuationRing hj f (Finsupp.single l 1))) := by
  rw [flattenHom_apply, coeff_flatten, ← coeff_zero_eq_constantCoeff_apply]
  have h1 : unitPart hj (Finsupp.single l.1 1) = 0 := by
    ext m
    rw [fstBlock_apply, Finsupp.single_apply, if_neg]
    · rfl
    · intro h; have := congrArg Fin.val h; have := l.2; have := m.2; simp at *; omega
  have h2 : valuationPart j (Finsupp.single l.1 1) = Finsupp.single l 1 := by
    ext l'
    rw [sndBlock_apply, Finsupp.single_apply, Finsupp.single_apply]
    congr 1
    exact propext ⟨fun h => Subtype.ext h, fun h => by rw [h]⟩
  rw [h1, h2]

end
end Desingularization.SemistableReduction.RegularModels.HullDynamics.FirstOrderDerivations

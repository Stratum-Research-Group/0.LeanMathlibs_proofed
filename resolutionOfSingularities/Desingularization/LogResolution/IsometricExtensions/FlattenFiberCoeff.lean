import Desingularization.LogResolution.IsometricExtensions.JacobianConstantCoeff
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.FiberSystems.GenericTaylorMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {n j : ℕ} (hj : j ≤ n) {P : Type u} [NormedField P]

lemma combineExponents_eq_zero_iff (J : Fin j →₀ ℕ) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : combineExponents hj J I = 0 ↔ J = 0 ∧ I = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← baseExponent_combineExponents hj J I, h]; ext m; rfl
    · rw [← verticalExponent_combineExponents hj J I, h]; ext m; rfl
  · rintro ⟨rfl, rfl⟩
    simp [combineExponents]

lemma fiberCoeff_one (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    DeckTransformations.fiberCoeff hj (1 : MvPowerSeries (Fin n) P) I = if I = 0 then 1 else 0 := by
  classical
  ext J
  rw [coeff_fiberCoeff, coeff_one]
  by_cases hI : I = 0
  · subst hI
    rw [if_pos rfl, coeff_one]
    simp only [combineExponents_eq_zero_iff, and_true]
  · rw [if_neg hI, map_zero, if_neg]
    intro h; exact hI ((combineExponents_eq_zero_iff hj J I).1 h).2

lemma fiberCoeff_zero (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : DeckTransformations.fiberCoeff hj (0 : MvPowerSeries (Fin n) P) I = 0 := by
  ext J; simp [coeff_fiberCoeff]

lemma fiberCoeff_neg (f : MvPowerSeries (Fin n) P) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    DeckTransformations.fiberCoeff hj (-f) I = -DeckTransformations.fiberCoeff hj f I := by
  ext J; simp [coeff_fiberCoeff]

lemma fiberCoeff_rename (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    DeckTransformations.fiberCoeff hj (rename (baseEmbedding hj) f) I = if I = 0 then f else 0 := by
  ext J
  rw [coeff_fiberCoeff]
  split_ifs with h
  · subst h
    rw [combineExponents_zero, coeff_embDomain_rename]
  · rw [coeff_rename_of_not_isBaseExponent hj, map_zero]
    intro hB
    apply h
    ext l
    have := hB l.1 l.2
    rw [combineExponents_apply_frameIndex] at this
    simp [this]

lemma fiberCoeff_formalPartialDeriv_frameIndex (f : MvPowerSeries (Fin n) P) (l : Desingularization.NonarchimedeanAnalysis.FrameIndex n j) :
    DeckTransformations.fiberCoeff hj (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l.1 f) 0 = DeckTransformations.fiberCoeff hj f (Finsupp.single l 1) := by
  ext J
  rw [coeff_fiberCoeff, coeff_fiberCoeff, coeff_formalPartialDeriv]
  have h1 : (combineExponents hj J 0) l.1 = 0 := by rw [combineExponents_apply_frameIndex]; rfl
  rw [h1, zero_add, Nat.cast_one, one_mul]
  congr 1
  rw [show Finsupp.single l.1 1 = combineExponents hj 0 (Finsupp.single l 1) by
    ext m
    by_cases hm : (m : ℕ) < j
    · have : m = Fin.castLE hj ⟨m, hm⟩ := rfl
      rw [this, combineExponents_apply_castLE, Finsupp.single_apply, if_neg]
      · rfl
      · intro h; have := congrArg Fin.val h; simp at this; have := l.2; omega
    · have : m = (⟨m, not_lt.1 hm⟩ : Desingularization.NonarchimedeanAnalysis.FrameIndex n j).1 := rfl
      rw [this, combineExponents_apply_frameIndex, Finsupp.single_apply, Finsupp.single_apply]
      congr 1
      exact propext ⟨fun h => Subtype.ext h, fun h => by rw [h]⟩, combineExponents_add, add_zero, zero_add]

lemma fiberCoeff_formalPartialDeriv_base (f : MvPowerSeries (Fin n) P) (b : Fin j) :
    DeckTransformations.fiberCoeff hj (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv (Fin.castLE hj b) f) 0 = Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (DeckTransformations.fiberCoeff hj f 0) := by
  ext J
  rw [coeff_fiberCoeff, coeff_formalPartialDeriv, coeff_formalPartialDeriv, coeff_fiberCoeff, combineExponents_apply_castLE]
  congr 2
  rw [show Finsupp.single (Fin.castLE hj b) 1 = combineExponents hj (Finsupp.single b 1) 0 by
    rw [combineExponents_zero, Finsupp.embDomain_single]; rfl, combineExponents_add, add_zero]

end

section
variable {n j : ℕ} (hj : j ≤ n) {P Q : Type u} [NormedField P] [CommRing Q]

lemma baseExponent_zero : baseExponent hj (0 : Fin n →₀ ℕ) = 0 := by ext m; rfl
lemma verticalExponent_zero : verticalExponent j (0 : Fin n →₀ ℕ) = 0 := by ext m; rfl

lemma coeff_rename_baseEmbedding_of_isBaseExponent (f : MvPowerSeries (Fin j) Q) {K : Fin n →₀ ℕ} (hK : IsBaseExponent (j := j) K) :
    coeff K (rename (baseEmbedding hj) f) = coeff (baseExponent hj K) f := by
  conv_lhs => rw [← embDomain_baseExponent hj hK]
  exact coeff_embDomain_rename _ _ _

lemma coeff_rename_baseEmbedding_eq_zero_of_not_isBaseExponent (f : MvPowerSeries (Fin j) Q) {K : Fin n →₀ ℕ} (hK : ¬ IsBaseExponent (j := j) K) :
    coeff K (rename (baseEmbedding hj) f) = 0 :=
  coeff_rename_eq_zero _ _ (fun h => hK ((mem_range_mapDomain_iff_isBaseExponent hj K).1 h))

variable (R : Subring (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (φ : R →+* MvPowerSeries (Fin j) Q)

def fiberCoeffSubring : Subring (MvPowerSeries (Fin n) P) where
  carrier := {f | ∀ I, DeckTransformations.fiberCoeff hj f I ∈ R}
  mul_mem' := by
    intro f g hf hg I
    show DeckTransformations.fiberCoeff hj (f * g) I ∈ R
    rw [fiberCoeff_mul_eq_sum_antidiagonal]
    exact Subring.sum_mem _ fun x _ => R.mul_mem (hf _) (hg _)
  one_mem' := by
    intro I
    show DeckTransformations.fiberCoeff hj 1 I ∈ R
    rw [fiberCoeff_one]; split_ifs
    · exact R.one_mem
    · exact R.zero_mem
  add_mem' := by
    intro f g hf hg I
    show DeckTransformations.fiberCoeff hj (f + g) I ∈ R
    rw [fiberCoeff_add]; exact R.add_mem (hf I) (hg I)
  zero_mem' := by
    intro I
    show DeckTransformations.fiberCoeff hj 0 I ∈ R
    rw [fiberCoeff_zero]; exact R.zero_mem
  neg_mem' := by
    intro f hf I
    show DeckTransformations.fiberCoeff hj (-f) I ∈ R
    rw [fiberCoeff_neg]; exact R.neg_mem (hf I)

variable {R}

noncomputable def fiberCoeff (f : fiberCoeffSubring hj R) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : R := ⟨Desingularization.LogResolution.DeckTransformations.fiberCoeff hj f I, f.2 I⟩

noncomputable def flatten (f : fiberCoeffSubring hj R) : MvPowerSeries (Fin n) Q :=
  fun K => coeff (baseExponent hj K) (φ (fiberCoeff hj f (verticalExponent j K)))

lemma coeff_flatten (f : fiberCoeffSubring hj R) (K : Fin n →₀ ℕ) :
    coeff K (flatten hj φ f) = coeff (baseExponent hj K) (φ (fiberCoeff hj f (verticalExponent j K))) := rfl

lemma fiberCoeff_mul (f g : fiberCoeffSubring hj R) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    fiberCoeff hj (f * g) I = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal I, fiberCoeff hj f x.1 * fiberCoeff hj g x.2 := by
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finsetSum]
  simp only [fiberCoeff, Subring.coe_mul]
  rw [fiberCoeff_mul_eq_sum_antidiagonal]

noncomputable def flattenRingHom : fiberCoeffSubring hj R →+* MvPowerSeries (Fin n) Q where
  toFun := flatten hj φ
  map_one' := by
    classical
    ext K
    rw [coeff_flatten, coeff_one]
    have h1 : fiberCoeff hj (1 : fiberCoeffSubring hj R) (verticalExponent j K) = if verticalExponent j K = 0 then 1 else 0 := by
      apply Subtype.ext
      simp only [fiberCoeff]
      rw [show ((1 : fiberCoeffSubring hj R) : MvPowerSeries (Fin n) P) = 1 from rfl, fiberCoeff_one]
      split_ifs <;> rfl
    rw [h1]
    by_cases hv : verticalExponent j K = 0
    · rw [if_pos hv, map_one, coeff_one]
      congr 1
      apply propext
      constructor
      · intro hu; rw [← combineExponents_baseExponent_verticalExponent hj K, hu, hv]; simp [combineExponents]
      · intro hK; rw [hK]; exact baseExponent_zero hj
    · rw [if_neg hv, map_zero, map_zero, if_neg]
      intro hK; apply hv; rw [hK]; exact verticalExponent_zero
  map_mul' f g := by
    ext K
    rw [coeff_flatten, coeff_mul, sum_antidiagonal_eq_sum_base_vertical hj K
      (fun a b => coeff a (flatten hj φ f) * coeff b (flatten hj φ g)), fiberCoeff_mul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_mul, coeff_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [coeff_flatten, coeff_flatten, baseExponent_combineExponents, verticalExponent_combineExponents, baseExponent_combineExponents, verticalExponent_combineExponents]
  map_zero' := by
    ext K
    rw [coeff_flatten]
    have : fiberCoeff hj (0 : fiberCoeffSubring hj R) (verticalExponent j K) = 0 := Subtype.ext (fiberCoeff_zero hj _)
    rw [this, map_zero, map_zero, map_zero]
  map_add' f g := by
    ext K
    rw [map_add, coeff_flatten, coeff_flatten, coeff_flatten]
    have : fiberCoeff hj (f + g) (verticalExponent j K) = fiberCoeff hj f (verticalExponent j K) + fiberCoeff hj g (verticalExponent j K) :=
      Subtype.ext (fiberCoeff_add hj _ _ _)
    rw [this, map_add, map_add]

lemma flattenRingHom_apply (f : fiberCoeffSubring hj R) : flattenRingHom hj φ f = flatten hj φ f := rfl

lemma rename_mem_fiberCoeffSubring {β : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hβ : β ∈ R) : rename (baseEmbedding hj) β ∈ fiberCoeffSubring hj R := by
  intro I
  show DeckTransformations.fiberCoeff hj _ I ∈ R
  rw [fiberCoeff_rename]; split_ifs
  · exact hβ
  · exact R.zero_mem

lemma flattenRingHom_rename {β : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hβ : β ∈ R) :
    flattenRingHom hj φ ⟨rename (baseEmbedding hj) β, rename_mem_fiberCoeffSubring hj hβ⟩ = rename (baseEmbedding hj) (φ ⟨β, hβ⟩) := by
  ext K
  rw [flattenRingHom_apply, coeff_flatten]
  by_cases hK : IsBaseExponent (j := j) K
  · rw [coeff_rename_baseEmbedding_of_isBaseExponent hj _ hK]
    have hv : verticalExponent j K = 0 := by ext l; exact hK l.1 l.2
    congr 2
    apply Subtype.ext
    simp only [fiberCoeff]
    rw [hv, fiberCoeff_rename, if_pos rfl]
  · rw [coeff_rename_baseEmbedding_eq_zero_of_not_isBaseExponent hj _ hK]
    have hv : verticalExponent j K ≠ 0 := by
      intro hv; apply hK; intro x hx
      have := congrArg (fun I => I ⟨x, hx⟩) hv
      simpa [verticalExponent_apply] using this
    have : fiberCoeff hj ⟨rename (baseEmbedding hj) β, rename_mem_fiberCoeffSubring hj hβ⟩ (verticalExponent j K) = 0 := by
      apply Subtype.ext
      simp only [fiberCoeff]
      rw [fiberCoeff_rename, if_neg hv]; rfl
    rw [this, map_zero, map_zero]

lemma coeff_single_flattenRingHom_base (f : fiberCoeffSubring hj R) (b : Fin j) :
    coeff (Finsupp.single (Fin.castLE hj b) 1) (flattenRingHom hj φ f) =
      coeff (Finsupp.single b 1) (φ (fiberCoeff hj f 0)) := by
  rw [flattenRingHom_apply, coeff_flatten]
  have h1 : baseExponent hj (Finsupp.single (Fin.castLE hj b) 1) = Finsupp.single b 1 := baseExponent_single hj b 1
  have h2 : verticalExponent j (Finsupp.single (Fin.castLE hj b) 1) = 0 := by
    ext l
    rw [verticalExponent_apply, Finsupp.single_apply, if_neg]
    · rfl
    · intro h; have := congrArg Fin.val h; have := l.2; simp at *; omega
  rw [h1, h2]

lemma coeff_single_flattenRingHom_frameIndex (f : fiberCoeffSubring hj R) (l : Desingularization.NonarchimedeanAnalysis.FrameIndex n j) :
    coeff (Finsupp.single l.1 1) (flattenRingHom hj φ f) =
      constantCoeff (φ (fiberCoeff hj f (Finsupp.single l 1))) := by
  rw [flattenRingHom_apply, coeff_flatten, ← coeff_zero_eq_constantCoeff_apply]
  have h1 : baseExponent hj (Finsupp.single l.1 1) = 0 := by
    ext m
    rw [baseExponent_apply, Finsupp.single_apply, if_neg]
    · rfl
    · intro h; have := congrArg Fin.val h; have := l.2; have := m.2; simp at *; omega
  have h2 : verticalExponent j (Finsupp.single l.1 1) = Finsupp.single l 1 := by
    ext l'
    rw [verticalExponent_apply, Finsupp.single_apply, Finsupp.single_apply]
    congr 1
    exact propext ⟨fun h => Subtype.ext h, fun h => by rw [h]⟩
  rw [h1, h2]

end
end Desingularization.LogResolution.FiberSystems.GenericTaylorMap

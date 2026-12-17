import Desingularization.SemistableReduction.DerivationLifting.TaylorInLastVariable
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.TaylorInLastVariable
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.AffinoidFrames

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : LevelData p η t (j + 1) hj .flat} {W : LineFlow Y} {Z : FlowStartData W}
  {T : TangentSetting p (Z.E.i.comp η) n 1 (j + 1)}

def TaylorCoeffEmbeddingFormula (hT : Z.IsTangentSettingAt T) : Prop :=
  (PowerSeries.map T.KK.subtype).comp ((taylorInLastVariable hT).comp (coeffEmbeddingToAmbientField hT)) =
      (PowerSeries.map Z.κ).comp ((PowerSeries.rescale (-1 : Y.T.K')).comp W.ψ)

lemma coe_coeff_taylorInLastVariable_coeffEmbedding {hT : Z.IsTangentSettingAt T} (hf : TaylorCoeffEmbeddingFormula hT) (x : Y.T.K') (m : ℕ) :
    ((PowerSeries.coeff m (taylorInLastVariable hT (coeffEmbeddingToAmbientField hT x)) : T.KK) : Z.E.Q) =
      Z.κ ((-1) ^ m * PowerSeries.coeff m (W.ψ x)) := by
  have := congrArg (fun φ => PowerSeries.coeff m (φ x)) hf
  simpa [PowerSeries.coeff_map, PowerSeries.coeff_rescale] using this

lemma coeff_taylorInLastVariable_coeffEmbeddingToAmbientField {hT : Z.IsTangentSettingAt T} (hf : TaylorCoeffEmbeddingFormula hT) (x : Y.T.K') (m : ℕ) :
    PowerSeries.coeff m (taylorInLastVariable hT (coeffEmbeddingToAmbientField hT x)) = coeffEmbeddingToAmbientField hT ((-1) ^ m * PowerSeries.coeff m (W.ψ x)) :=
  Subtype.ext (by rw [coe_coeff_taylorInLastVariable_coeffEmbedding hf, coe_coeffEmbeddingToAmbientField])

lemma isIterativeAt_coeffEmbeddingToAmbientField {hT : Z.IsTangentSettingAt T} (hf : TaylorCoeffEmbeddingFormula hT) (x : Y.T.K') : IsIterativeAt (taylorInLastVariable hT) (coeffEmbeddingToAmbientField hT x) := by
  intro l m
  apply Subtype.ext
  rw [coeff_taylorInLastVariable_coeffEmbeddingToAmbientField hf, coe_coeff_taylorInLastVariable_coeffEmbedding hf]
  have e1 : PowerSeries.coeff l (W.ψ ((-1) ^ m * PowerSeries.coeff m (W.ψ x))) =
      (-1) ^ m * (((l + m).choose l : Y.T.K') * PowerSeries.coeff (l + m) (W.ψ x)) := by
    rw [← W.iter x l m]
    rcases neg_one_pow_eq_or Y.T.K' m with h | h <;> simp [h]
  rw [e1]
  push_cast
  rw [coe_coeff_taylorInLastVariable_coeffEmbedding hf]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
  ring

lemma taylorInLastVariable_base (hT : Z.IsTangentSettingAt T) (g : K) :
    taylorInLastVariable hT ⟨_, T.L_le g⟩ = PowerSeries.C ⟨_, T.L_le g⟩ :=
  taylorInLastVariable_embedding hT ⟨η g, Y.T.L_le g⟩ (T.L_le g)

def closureOfCoeffFieldAndBase (T : TangentSetting p (Z.E.i.comp η) n 1 (j + 1)) : Subring Z.E.Q :=
  (Subring.closure ((T.K' : Set Z.E.Q) ∪ Set.range (Z.E.i.comp η))).topologicalClosure

lemma coe_closureOfCoeffFieldAndBase : (closureOfCoeffFieldAndBase T : Set Z.E.Q) = T.adjoinClosure := rfl

lemma mem_closureOfCoeffFieldAndBase_of_mem_coeffField (y : Z.E.Q) (hy : y ∈ T.K') : y ∈ closureOfCoeffFieldAndBase T :=
  Subring.le_topologicalClosure _ (Subring.subset_closure (Or.inl hy))

lemma base_mem_closureOfCoeffFieldAndBase (g : K) : (Z.E.i.comp η) g ∈ closureOfCoeffFieldAndBase T :=
  Subring.le_topologicalClosure _ (Subring.subset_closure (Or.inr ⟨g, rfl⟩))

lemma eq_coeffEmbedding_or_eq_base_of_mem_union (hT : Z.IsTangentSettingAt T) {y : Z.E.Q} (hy : y ∈ (T.K' : Set Z.E.Q) ∪ Set.range (Z.E.i.comp η)) :
    (∃ x : Y.T.K', y = Z.κ x) ∨ ∃ g, y = (Z.E.i.comp η) g := by
  rcases hy with hy | ⟨g, rfl⟩
  · left
    obtain ⟨x, hx⟩ := (SetLike.ext_iff.1 hT.K' _).1 hy
    exact ⟨x, hx.symm⟩
  · exact Or.inr ⟨g, rfl⟩

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.TaylorInLastVariable

namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.TaylorInLastVariable
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.AffinoidFrames

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : LevelData p η t (j + 1) hj .flat} {W : LineFlow Y} {Z : FlowStartData W}
  {T : TangentSetting p (Z.E.i.comp η) n 1 (j + 1)}

lemma norm_coeff_taylorInLastVariable_sub_le (hT : Z.IsTangentSettingAt T) (a b : T.KK) (m : ℕ) :
    ‖((PowerSeries.coeff m (taylorInLastVariable hT a) : T.KK) : Z.E.Q) - (PowerSeries.coeff m (taylorInLastVariable hT b) : T.KK)‖ ≤
      ‖(a : Z.E.Q) - b‖ := by
  have h := norm_coeff_taylorInLastVariable_le hT (a - b) m
  rw [map_sub, map_sub] at h
  exact h

def iterativeSet (hT : Z.IsTangentSettingAt T) : Set Z.E.Q := {y | ∃ h : y ∈ T.KK, IsIterativeAt (taylorInLastVariable hT) ⟨y, h⟩}

lemma isClosed_iterativeSet (hT : Z.IsTangentSettingAt T) : IsClosed (iterativeSet hT) := by
  let f : ℕ × ℕ → T.KK → Z.E.Q := fun i a =>
    ((PowerSeries.coeff i.1 (taylorInLastVariable hT (PowerSeries.coeff i.2 (taylorInLastVariable hT a))) : T.KK) : Z.E.Q)
  let g : ℕ × ℕ → T.KK → Z.E.Q := fun i a =>
    ((((i.1 + i.2).choose i.1 : T.KK) * PowerSeries.coeff (i.1 + i.2) (taylorInLastVariable hT a) : T.KK) : Z.E.Q)
  have hf : ∀ i a b, ‖f i a - f i b‖ ≤ ‖(a : Z.E.Q) - b‖ := by
    intro i a b
    refine (norm_coeff_taylorInLastVariable_sub_le hT _ _ i.1).trans ?_
    have := norm_coeff_taylorInLastVariable_sub_le hT a b i.2
    simpa using this
  have hg : ∀ i a b, ‖g i a - g i b‖ ≤ ‖(a : Z.E.Q) - b‖ := by
    intro i a b
    simp only [g]
    push_cast
    rw [← mul_sub, norm_mul]
    calc ‖((i.1 + i.2).choose i.1 : Z.E.Q)‖ * ‖((PowerSeries.coeff (i.1 + i.2) (taylorInLastVariable hT a) : T.KK) : Z.E.Q) -
          (PowerSeries.coeff (i.1 + i.2) (taylorInLastVariable hT b) : T.KK)‖
        ≤ 1 * ‖(a : Z.E.Q) - b‖ := mul_le_mul (IsUltrametricDist.norm_natCast_le_one Z.E.Q _)
          (norm_coeff_taylorInLastVariable_sub_le hT a b _) (norm_nonneg _) zero_le_one
      _ = ‖(a : Z.E.Q) - b‖ := one_mul _
  have e : iterativeSet hT = {y | ∃ h : y ∈ T.KK, ∀ i, f i ⟨y, h⟩ = g i ⟨y, h⟩} := by
    ext y
    constructor
    · rintro ⟨h, hI⟩
      exact ⟨h, fun i => congrArg Subtype.val (hI i.1 i.2)⟩
    · rintro ⟨h, hI⟩
      exact ⟨h, fun l m => Subtype.ext (hI (l, m))⟩
  rw [e]
  exact isClosed_eqOn T.KK T.closed f g hf hg

def coeffsInClosureSubring (hT : Z.IsTangentSettingAt T) : Subring Z.E.Q where
  carrier := {y | ∃ h : y ∈ T.KK, ∀ m, ((PowerSeries.coeff m (taylorInLastVariable hT ⟨y, h⟩) : T.KK) : Z.E.Q) ∈ closureOfCoeffFieldAndBase T}
  mul_mem' := by
    rintro a b ⟨ha, hA⟩ ⟨hb, hB⟩
    refine ⟨mul_mem ha hb, fun m => ?_⟩
    have : (⟨a * b, mul_mem ha hb⟩ : T.KK) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
    rw [this, map_mul, PowerSeries.coeff_mul]
    push_cast
    exact Subring.sum_mem _ fun x _ => mul_mem (hA _) (hB _)
  one_mem' := by
    refine ⟨one_mem _, fun m => ?_⟩
    have : (⟨1, one_mem _⟩ : T.KK) = 1 := rfl
    rw [this, map_one, PowerSeries.coeff_one]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  add_mem' := by
    rintro a b ⟨ha, hA⟩ ⟨hb, hB⟩
    refine ⟨add_mem ha hb, fun m => ?_⟩
    have : (⟨a + b, add_mem ha hb⟩ : T.KK) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
    rw [this, map_add, map_add, Subfield.coe_add]
    exact add_mem (hA _) (hB _)
  zero_mem' := by
    refine ⟨zero_mem _, fun m => ?_⟩
    have : (⟨0, zero_mem _⟩ : T.KK) = 0 := rfl
    rw [this, map_zero, map_zero]
    exact zero_mem _
  neg_mem' := by
    rintro a ⟨ha, hA⟩
    refine ⟨neg_mem ha, fun m => ?_⟩
    have : (⟨-a, neg_mem ha⟩ : T.KK) = -⟨a, ha⟩ := rfl
    rw [this, map_neg, map_neg, Subfield.coe_neg]
    exact neg_mem (hA _)

lemma isClosed_coeffsInClosureSubring (hT : Z.IsTangentSettingAt T) : IsClosed (coeffsInClosureSubring hT : Set Z.E.Q) :=
  isClosed_memOn T.KK T.closed (closureOfCoeffFieldAndBase T : Set Z.E.Q) isClosed_closure
    (fun m a => ((PowerSeries.coeff m (taylorInLastVariable hT a) : T.KK) : Z.E.Q))
    (fun m a b => norm_coeff_taylorInLastVariable_sub_le hT a b m)

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.TaylorInLastVariable

namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.TaylorInLastVariable
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.AffinoidFrames

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : LevelData p η t (j + 1) hj .flat} {W : LineFlow Y} {Z : FlowStartData W}
  {T : TangentSetting p (Z.E.i.comp η) n 1 (j + 1)}

theorem exists_isIterativeAt_of_mem_adjoinClosure (hT : Z.IsTangentSettingAt T) (hf : TaylorCoeffEmbeddingFormula hT) (y : Z.E.Q) (hy : y ∈ T.adjoinClosure) :
    ∃ h : y ∈ T.KK, IsIterativeAt (taylorInLastVariable hT) ⟨y, h⟩ ∧
      ∀ m, ((PowerSeries.coeff m (taylorInLastVariable hT ⟨y, h⟩) : T.KK) : Z.E.Q) ∈ T.adjoinClosure := by
  have h1 : Subring.closure ((T.K' : Set Z.E.Q) ∪ Set.range (Z.E.i.comp η)) ≤ coeffsInClosureSubring hT := by
    rw [Subring.closure_le]
    intro y hy
    rcases eq_coeffEmbedding_or_eq_base_of_mem_union hT hy with ⟨x, rfl⟩ | ⟨g, rfl⟩
    · refine ⟨T.le₂ (coeffEmbedding_mem_coeffField hT x), fun m => ?_⟩
      show ((PowerSeries.coeff m (taylorInLastVariable hT (coeffEmbeddingToAmbientField hT x)) : T.KK) : Z.E.Q) ∈ closureOfCoeffFieldAndBase T
      rw [coe_coeff_taylorInLastVariable_coeffEmbedding hf]
      exact mem_closureOfCoeffFieldAndBase_of_mem_coeffField _ (coeffEmbedding_mem_coeffField hT _)
    · refine ⟨T.L_le g, fun m => ?_⟩
      rw [taylorInLastVariable_base, PowerSeries.coeff_C]
      split_ifs
      · exact base_mem_closureOfCoeffFieldAndBase g
      · exact zero_mem _
  have h1' : T.adjoinClosure ⊆ coeffsInClosureSubring hT := closure_minimal h1 (isClosed_coeffsInClosureSubring hT)
  have h2 : Subring.closure ((T.K' : Set Z.E.Q) ∪ Set.range (Z.E.i.comp η)) ≤
      (iterativeSubring (taylorInLastVariable hT)).map T.KK.subtype := by
    rw [Subring.closure_le]
    intro y hy
    rcases eq_coeffEmbedding_or_eq_base_of_mem_union hT hy with ⟨x, rfl⟩ | ⟨g, rfl⟩
    · exact Subring.mem_map.2 ⟨coeffEmbeddingToAmbientField hT x, isIterativeAt_coeffEmbeddingToAmbientField hf x, rfl⟩
    · refine Subring.mem_map.2 ⟨⟨_, T.L_le g⟩, ?_, rfl⟩
      exact isIterativeAt_of_eq_C (taylorInLastVariable_base hT g)
  have h3 : (((iterativeSubring (taylorInLastVariable hT)).map T.KK.subtype : Subring Z.E.Q) : Set Z.E.Q) ⊆ iterativeSet hT := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a.2, ha⟩
  have h2' : T.adjoinClosure ⊆ iterativeSet hT := closure_minimal (fun z hz => h3 (h2 hz)) (isClosed_iterativeSet hT)
  obtain ⟨h, hm⟩ := h1' hy
  obtain ⟨h', hi⟩ := h2' hy
  exact ⟨h, hi, hm⟩

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.TaylorInLastVariable

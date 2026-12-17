import Mathlib
import Desingularization.SemistableReduction.LevelModels.CompleteValuedGrounds.CompleteValuedFieldWithParameter
import Desingularization.SemistableReduction.LevelModels.CompleteValuedGrounds.CountableSpectralNormRange
noncomputable section
open scoped NNReal
namespace Desingularization.SemistableReduction.LevelSubrings.LaurentSeriesValuedField.AdicCompletionValuedField
universe u

variable {kk : Type u} [Field kk] {F : Type u} [Field F] [Algebra kk F]

abbrev CompletionAlgClosure (B : CompleteValuedFieldWithParameter kk F) : Type u := AlgebraicClosure B.K

abbrev FunctionFieldAlgClosure (F : Type u) [Field F] : Type u := AlgebraicClosure F

@[reducible] def algebraCompletionAlgClosure (B : CompleteValuedFieldWithParameter kk F) : Algebra F (CompletionAlgClosure B) :=
  ((algebraMap B.K (CompletionAlgClosure B)).comp B.ι.toRingHom).toAlgebra

attribute [local instance] algebraCompletionAlgClosure

def algClosureLift (B : CompleteValuedFieldWithParameter kk F) : FunctionFieldAlgClosure F →ₐ[F] CompletionAlgClosure B := IsAlgClosed.lift

theorem algClosureLift_algebraMap_baseField (B : CompleteValuedFieldWithParameter kk F) (r : F) :
    algClosureLift B (algebraMap F (FunctionFieldAlgClosure F) r) = algebraMap B.K (CompletionAlgClosure B) (B.ι r) :=
  (algClosureLift B).commutes r

theorem algClosureLift_algebraMap_constant (B : CompleteValuedFieldWithParameter kk F) (c : kk) :
    algClosureLift B (algebraMap kk (FunctionFieldAlgClosure F) c) = algebraMap B.K (CompletionAlgClosure B) (algebraMap kk B.K c) := by
  rw [IsScalarTower.algebraMap_apply kk F (FunctionFieldAlgClosure F) c, algClosureLift_algebraMap_baseField, B.ι.commutes]

theorem spectralNorm_completionAlgClosure_mul (B : CompleteValuedFieldWithParameter kk F) (x y : CompletionAlgClosure B) :
    spectralNorm B.K (CompletionAlgClosure B) (x * y) = spectralNorm B.K (CompletionAlgClosure B) x * spectralNorm B.K (CompletionAlgClosure B) y :=
  spectralAlgNorm_mul x y

def spectralNormNonneg (B : CompleteValuedFieldWithParameter kk F) (x : FunctionFieldAlgClosure F) : ℝ≥0 := ⟨spectralNorm B.K (CompletionAlgClosure B) (algClosureLift B x), spectralNorm_nonneg _⟩

theorem coe_spectralNormNonneg (B : CompleteValuedFieldWithParameter kk F) (x : FunctionFieldAlgClosure F) : ((spectralNormNonneg B x : ℝ≥0) : ℝ) = spectralNorm B.K (CompletionAlgClosure B) (algClosureLift B x) := rfl

def spectralValuation (B : CompleteValuedFieldWithParameter kk F) : Valuation (FunctionFieldAlgClosure F) ℝ≥0 where
  toFun := spectralNormNonneg B
  map_zero' := NNReal.eq (by rw [coe_spectralNormNonneg, map_zero, spectralNorm_zero, NNReal.coe_zero])
  map_one' := NNReal.eq (by rw [coe_spectralNormNonneg, map_one, spectralNorm_one, NNReal.coe_one])
  map_mul' x y := NNReal.eq (by rw [coe_spectralNormNonneg, NNReal.coe_mul, coe_spectralNormNonneg, coe_spectralNormNonneg, map_mul, spectralNorm_completionAlgClosure_mul])
  map_add_le_max' x y := by
    show spectralNormNonneg B (x + y) ≤ max (spectralNormNonneg B x) (spectralNormNonneg B y)
    rw [← NNReal.coe_le_coe, NNReal.coe_max, coe_spectralNormNonneg, coe_spectralNormNonneg, coe_spectralNormNonneg, map_add]
    exact isNonarchimedean_spectralNorm _ _

theorem coe_spectralValuation (B : CompleteValuedFieldWithParameter kk F) (x : FunctionFieldAlgClosure F) : ((spectralValuation B x : ℝ≥0) : ℝ) = spectralNorm B.K (CompletionAlgClosure B) (algClosureLift B x) := rfl

theorem spectralValuation_algebraMap (B : CompleteValuedFieldWithParameter kk F) (r : F) :
    ((spectralValuation B (algebraMap F (FunctionFieldAlgClosure F) r) : ℝ≥0) : ℝ) = ‖B.ι r‖ := by
  rw [coe_spectralValuation, algClosureLift_algebraMap_baseField, spectralNorm_extends]

def baseFieldRange (kk : Type u) [Field kk] (F : Type u) [Field F] [Algebra kk F] : IntermediateField kk (FunctionFieldAlgClosure F) :=
  (IsScalarTower.toAlgHom kk F (FunctionFieldAlgClosure F)).fieldRange

theorem mem_baseFieldRange {x : FunctionFieldAlgClosure F} : x ∈ baseFieldRange kk F ↔ ∃ r : F, algebraMap F (FunctionFieldAlgClosure F) r = x :=
  AlgHom.mem_fieldRange

def toBaseFieldRange (kk : Type u) [Field kk] (F : Type u) [Field F] [Algebra kk F] : F →+* baseFieldRange kk F where
  toFun r := ⟨algebraMap F (FunctionFieldAlgClosure F) r, mem_baseFieldRange.2 ⟨r, rfl⟩⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem norm_embedding_le_exp_neg_one_of_lt_one (B : CompleteValuedFieldWithParameter kk F) (r : F) (h : ‖B.ι r‖ < 1) : ‖B.ι r‖ ≤ Real.exp (-1) := by
  by_cases hr : r = 0
  · simp [hr, (Real.exp_pos _).le]
  · obtain ⟨n, hn⟩ := B.h5 (B.ι r) ((map_ne_zero B.ι).2 hr)
    rw [hn] at h ⊢
    have h0 : (n : ℝ) < 0 := by simpa using h
    have h1 : n ≤ -1 := by
      have : n < 0 := by exact_mod_cast h0
      omega
    exact Real.exp_le_exp.2 (by exact_mod_cast h1)

theorem algebraMap_mem_adjoin_parameter (B : CompleteValuedFieldWithParameter kk F) (r : IntermediateField.adjoin kk {B.t}) :
    algebraMap F (FunctionFieldAlgClosure F) r ∈ IntermediateField.adjoin kk {algebraMap F (FunctionFieldAlgClosure F) B.t} := by
  have e : (IntermediateField.adjoin kk {B.t}).map (IsScalarTower.toAlgHom kk F (FunctionFieldAlgClosure F)) =
      IntermediateField.adjoin kk {algebraMap F (FunctionFieldAlgClosure F) B.t} := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  rw [← e]
  exact (IntermediateField.mem_map _).2 ⟨r, r.2, rfl⟩

def adjoinParameterRingHom (B : CompleteValuedFieldWithParameter kk F) : IntermediateField.adjoin kk {B.t} →+* IntermediateField.adjoin kk {algebraMap F (FunctionFieldAlgClosure F) B.t} where
  toFun r := ⟨algebraMap F (FunctionFieldAlgClosure F) r, algebraMap_mem_adjoin_parameter B r⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

def valuedGroundOfResidueCountable [IsAlgClosed kk] (B : CompleteValuedFieldWithParameter kk F)
    (hres : ∀ x : AlgebraicClosure B.K, spectralNorm B.K _ x ≤ 1 →
      ∃ c : kk, spectralNorm B.K _ (x - algebraMap B.K _ (algebraMap kk B.K c)) < 1)
    (hcount : (Set.range (spectralNorm B.K (AlgebraicClosure B.K))).Countable)
    (hfg : ∃ s : Finset F, (⊤ : IntermediateField kk F) = IntermediateField.adjoin kk (s : Set F))
    (htr : ∀ x : F, IsAlgebraic (IntermediateField.adjoin kk {B.t}) x) : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk where
  Eb := FunctionFieldAlgClosure F
  vE := spectralValuation B
  ground := by
    refine ⟨inferInstance, ⟨algebraMap F (FunctionFieldAlgClosure F) B.t, ?_, ?_⟩, ?_⟩
    · intro h
      have := congrArg (fun z : ℝ≥0 => (z : ℝ)) h
      simp only [spectralValuation_algebraMap, B.h3, NNReal.coe_zero] at this
      exact (Real.exp_pos _).ne' this
    · intro h
      have := congrArg (fun z : ℝ≥0 => (z : ℝ)) h
      simp only [spectralValuation_algebraMap, B.h3, NNReal.coe_one] at this
      have h2 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
      linarith
    · refine (hcount.image Real.toNNReal).mono ?_
      rintro _ ⟨x, rfl⟩
      refine ⟨_, ⟨algClosureLift B x, rfl⟩, ?_⟩
      ext
      simp [Real.coe_toNNReal _ (spectralNorm_nonneg _), coe_spectralValuation]
  triv c hc := by
    ext
    rw [coe_spectralValuation, algClosureLift_algebraMap_constant, spectralNorm_extends, B.h1 c hc, NNReal.coe_one]
  res x hx := by
    have hx' : spectralNorm B.K (CompletionAlgClosure B) (algClosureLift B x) ≤ 1 := by
      rw [← coe_spectralValuation]; exact_mod_cast hx
    obtain ⟨c, hc⟩ := hres (algClosureLift B x) hx'
    refine ⟨c, ?_⟩
    rw [← NNReal.coe_lt_coe, coe_spectralValuation, map_sub, algClosureLift_algebraMap_constant]
    simpa using hc
  E₀ := baseFieldRange kk F
  algc x := by
    have h : RingHom.comp (algebraMap (baseFieldRange kk F) (FunctionFieldAlgClosure F)) (toBaseFieldRange kk F) =
        RingHom.comp (RingHom.id (FunctionFieldAlgClosure F)) (algebraMap F (FunctionFieldAlgClosure F)) := by
      ext r; rfl
    exact IsAlgebraic.ringHom_of_comp_eq (toBaseFieldRange kk F) (RingHom.id (FunctionFieldAlgClosure F))
      (Algebra.IsAlgebraic.isAlgebraic x) (toBaseFieldRange kk F).injective h
  π := algebraMap F (FunctionFieldAlgClosure F) B.t
  π_mem := mem_baseFieldRange.2 ⟨_, rfl⟩
  π_ne := (map_ne_zero _).2 B.parameter_ne_zero
  π_lt := by
    rw [← NNReal.coe_lt_coe, spectralValuation_algebraMap, B.h3, NNReal.coe_one]
    exact Real.exp_lt_one_iff.2 (by norm_num)
  nrm := by rw [spectralValuation_algebraMap, B.h3]
  unif x hx hlt := by
    obtain ⟨r, rfl⟩ := mem_baseFieldRange.1 hx
    have hlt' : ‖B.ι r‖ < 1 := by
      rw [← spectralValuation_algebraMap]; exact_mod_cast hlt
    have hle := norm_embedding_le_exp_neg_one_of_lt_one B r hlt'
    refine ⟨algebraMap F (FunctionFieldAlgClosure F) (r / B.t), mem_baseFieldRange.2 ⟨_, rfl⟩, ?_, ?_⟩
    · rw [← NNReal.coe_le_coe, spectralValuation_algebraMap, map_div₀, norm_div, B.h3, NNReal.coe_one]
      rw [div_le_one (Real.exp_pos _)]
      exact hle
    · rw [← map_mul, mul_div_cancel₀ _ B.parameter_ne_zero]
  fg := by
    classical
    obtain ⟨s, hs⟩ := hfg
    refine ⟨s.image (algebraMap F (FunctionFieldAlgClosure F)), ?_⟩
    rw [Finset.coe_image, baseFieldRange, AlgHom.fieldRange_eq_map, hs, IntermediateField.adjoin_map]
    rfl
  tr1 x hx := by
    obtain ⟨r, rfl⟩ := mem_baseFieldRange.1 hx
    have h : RingHom.comp (algebraMap (IntermediateField.adjoin kk {algebraMap F (FunctionFieldAlgClosure F) B.t}) (FunctionFieldAlgClosure F)) (adjoinParameterRingHom B) =
        RingHom.comp (algebraMap F (FunctionFieldAlgClosure F)) (algebraMap (IntermediateField.adjoin kk {B.t}) F) := by
      ext r; rfl
    exact IsAlgebraic.ringHom_of_comp_eq (adjoinParameterRingHom B) (algebraMap F (FunctionFieldAlgClosure F)) (htr r) (adjoinParameterRingHom B).injective h

def valuedGroundOfFG [IsAlgClosed kk] (B : CompleteValuedFieldWithParameter kk F)
    (hfg : ∃ s : Finset F, (⊤ : IntermediateField kk F) = IntermediateField.adjoin kk (s : Set F))
    (htr : ∀ x : F, IsAlgebraic (IntermediateField.adjoin kk {B.t}) x) : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk :=
  valuedGroundOfResidueCountable B (fun x hx => exists_spectralNorm_sub_algebraMap_lt_one B x hx) (range_spectralNorm_algebraicClosure_countable B) hfg htr

end Desingularization.SemistableReduction.LevelSubrings.LaurentSeriesValuedField.AdicCompletionValuedField

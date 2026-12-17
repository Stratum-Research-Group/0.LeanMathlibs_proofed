import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.FrobeniusConditions.Defs
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CotangentHomology.CotangentHomologyVanishing
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CotangentHomologyValuationRing.CotangentOfCover
open IntermediateField Algebra
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.AlgClosedReduction

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

theorem closure_mono {L L' : IntermediateField k Ω} (h : L ≤ L') : algClosure L ≤ algClosure L' := by
  intro x hx
  rw [mem_closure] at hx ⊢
  obtain ⟨f, hf, hx⟩ := hx
  refine ⟨f.map (IntermediateField.inclusion h).toRingHom, ?_, ?_⟩
  · rwa [Ne, Polynomial.map_eq_zero]
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hx

theorem isAlgClosed_closure (L : IntermediateField k Ω) : IsAlgClosedValued (algClosure L) := by
  intro x hx
  rw [mem_closure] at hx ⊢
  have h1 : IsAlgebraic (algebraicClosure L Ω) x := hx
  exact h1.restrictScalars L

theorem flat_of_isAlgClosedNontrivialCountableValued {K K' : IntermediateField k Ω} (h : K ≤ K') :
    letI := valuationRingAlgebra w h
    Module.Flat (IsAdmissibleExtension w K) (IsAdmissibleExtension w K') := by
  letI := valuationRingAlgebra w h
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, eq_bot_iff]
  intro x hx
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).1 hx
  rw [Submodule.mem_bot]
  have h1 : valuationRingHom w h a * x = 0 := ha
  refine (mul_eq_zero.1 h1).resolve_left fun h2 => ?_
  exact nonZeroDivisors.ne_zero a.2 (integersHom_injective w h (by rw [h2, map_zero]))

theorem condition_succ {K K' : IntermediateField k Ω} (h : K ≤ K') (h1 : CountableCondition w K) (h2 : RelativeCondition w h) : CountableCondition w K' := by
  letI := closureAlgebra w K; letI := closureAlgebra w K'; letI := valuationRingAlgebra w h
  have := isTower_closure w h
  have := flat_of_isAlgClosedNontrivialCountableValued w h
  exact CotangentHomology.firstCotangentHomology_subsingleton_comp_of_flat (valuationRingOfClosure (k := k) w) (IsAdmissibleExtension w K) (IsAdmissibleExtension w K') h1 h2

theorem condition_bot : CountableCondition w (⊥ : IntermediateField k Ω) := by
  letI := closureAlgebra w (⊥ : IntermediateField k Ω)
  have hb : Function.Bijective (Algebra.ofId (valuationRingOfClosure (k := k) w) (IsAdmissibleExtension w (⊥ : IntermediateField k Ω))) := by
    constructor
    · intro a b e
      have e' := congrArg (fun y : IsAdmissibleExtension w (⊥ : IntermediateField k Ω) => ((y : (⊥ : IntermediateField k Ω)) : Ω)) e
      exact Subtype.ext ((algebraMap k Ω).injective e')
    · rintro ⟨⟨x, hx⟩, hx1⟩
      obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 hx
      exact ⟨⟨c, hx1⟩, rfl⟩
  have : Algebra.FormallySmooth (valuationRingOfClosure (k := k) w) (IsAdmissibleExtension w (⊥ : IntermediateField k Ω)) :=
    .of_equiv (AlgEquiv.ofBijective _ hb)
  change Subsingleton _
  infer_instance

noncomputable def valuationRingAlgHom {K K' : IntermediateField k Ω} (h : K ≤ K') :
    letI := closureAlgebra w K; letI := closureAlgebra w K'
    IsAdmissibleExtension w K →ₐ[valuationRingOfClosure (k := k) w] IsAdmissibleExtension w K' :=
  letI := closureAlgebra w K; letI := closureAlgebra w K'
  { valuationRingHom w h with commutes' := fun _ => rfl }

theorem exists_isAlgClosedNontrivialCountableValued (hL : LineCondition (k := k) w) (hA : AlgebraCondition (k := k) w) {K : IntermediateField k Ω} (hK : IsAlgClosedValued K) (S : Finset Ω)
    (hS : ∀ x ∈ S, x ∈ K) : ∃ E : IntermediateField k Ω, IsAlgClosedValued E ∧ CountableCondition w E ∧ E ≤ K ∧ ∀ x ∈ S, x ∈ E := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨algClosure ⊥, isAlgClosed_closure _, condition_succ w (le_closure _) (condition_bot w) (hA ⊥), (closure_mono bot_le).trans hK, by simp⟩
  | insert t S _ ih =>
    obtain ⟨E, h1, h2, h3, h4⟩ := ih fun x hx => hS x (Finset.mem_insert_of_mem hx)
    have ht : t ∈ line E t := (le_sup_right : k⟮t⟯ ≤ line E t) (mem_adjoin_simple_self k t)
    refine ⟨algClosure (line E t), isAlgClosed_closure _, condition_succ w (le_closure _) (condition_succ w (le_line E t) h2 (hL E h1 t)) (hA _),
      (closure_mono (sup_le h3 ?_)).trans hK, ?_⟩
    · rw [adjoin_simple_le_iff]; exact hS t (Finset.mem_insert_self _ _)
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact le_closure _ ht
      · exact le_closure _ (le_line E t (h4 x hx))

theorem condition_of_isAlgClosedNontrivialCountableValued (hL : LineCondition (k := k) w) (hA : AlgebraCondition (k := k) w) : AlgClosedCondition (k := k) w := by
  classical
  intro K hK
  letI := closureAlgebra w K
  apply FormalSmoothness.subsingleton_firstCotangentHomology_of_cover
  intro S
  obtain ⟨E, -, h2, h3, h4⟩ := exists_isAlgClosedNontrivialCountableValued w hL hA hK (S.image fun y : IsAdmissibleExtension w K => ((y : K) : Ω)) (by
    intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
    exact (y : K).2)
  letI := closureAlgebra w E
  refine ⟨(valuationRingAlgHom w h3).range, ?_, ?_⟩
  · intro a ha
    have hm : ((a : K) : Ω) ∈ S.image (fun y : IsAdmissibleExtension w K => ((y : K) : Ω)) := Finset.mem_image.2 ⟨a, ha, rfl⟩
    have := h4 _ hm
    exact ⟨⟨⟨_, this⟩, a.2⟩, rfl⟩
  · have e := AlgEquiv.ofInjective (valuationRingAlgHom w h3) (integersHom_injective w h3)
    exact (H1Cotangent.mapEquiv _ _ _ e).symm.toEquiv.subsingleton_congr.2 h2

theorem ringCondition_of_polynomial_condition : ReductionToCountable.{u} := fun _ _ _ _ _ _ _ _ _ w _ _ _ hL hA => condition_of_isAlgClosedNontrivialCountableValued w hL hA

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.AlgClosedReduction

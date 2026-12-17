import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.ExistsCommonCenter
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.PurelyTranscendentalSeparability
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsStableChartOnGaussExtension
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls Polynomial
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

noncomputable def polynomialEvalAlgHom (i : K →ₐ[k] K') (t : K') : K[X] →ₐ[k] K' :=
  { Polynomial.eval₂RingHom (i : K →+* K') t with
    commutes' := fun c => by
      simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.coe_coe,
        Polynomial.coe_eval₂RingHom, Polynomial.algebraMap_apply, eval₂_C]
      exact i.commutes c }

theorem polynomialEvalAlgHom_apply (i : K →ₐ[k] K') (t : K') (q : K[X]) : polynomialEvalAlgHom i t q = q.eval₂ (i : K →+* K') t := rfl

theorem polynomialEvalAlgHom_ne_zero {s : ℕ} (i : K →ₐ[k] K') (v : Fin (s + 1) → K') (hv : IsPurelyTranscendentalBy i v) (q : K[X]) (hq : q ≠ 0) :
    polynomialEvalAlgHom i (v 0) q ≠ 0 := by
  have ht : Transcendental i.fieldRange (v 0) := hv.1.transcendental 0
  rw [transcendental_iff_injective] at ht
  let g : K →+* i.fieldRange :=
    (i.codRestrict i.fieldRange.toSubalgebra (fun x => (IntermediateField.mem_toSubalgebra _ _).2
      (AlgHom.mem_fieldRange.2 ⟨x, rfl⟩))).toRingHom
  have e : polynomialEvalAlgHom i (v 0) q = aeval (v 0) (q.map g) := by
    rw [polynomialEvalAlgHom_apply, aeval_def, eval₂_map]; rfl
  rw [e]; intro h0
  have h1 := ht (h0.trans (map_zero (aeval (R := i.fieldRange) (v 0))).symm)
  exact hq (Polynomial.map_injective g g.injective (by rw [h1, Polynomial.map_zero]))

noncomputable def ratFuncLift {s : ℕ} (i : K →ₐ[k] K') (v : Fin (s + 1) → K') (hv : IsPurelyTranscendentalBy i v) : RatFunc K →ₐ[k] K' :=
  RatFunc.liftAlgHom (polynomialEvalAlgHom i (v 0)) (fun q hq => by
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    exact polynomialEvalAlgHom_ne_zero i v hv q (nonZeroDivisors.ne_zero hq))

variable {s : ℕ} (i : K →ₐ[k] K') (v : Fin (s + 1) → K') (hv : IsPurelyTranscendentalBy i v)

theorem ratFuncLift_div_algebraMap (p q : K[X]) : ratFuncLift i v hv (algebraMap _ _ p / algebraMap _ _ q) = polynomialEvalAlgHom i (v 0) p / polynomialEvalAlgHom i (v 0) q :=
  RatFunc.liftAlgHom_apply_div _ _ p q

theorem ratFuncLift_algebraMap_polynomial (p : K[X]) : ratFuncLift i v hv (algebraMap _ _ p) = polynomialEvalAlgHom i (v 0) p := by
  have h := ratFuncLift_div_algebraMap i v hv p 1
  rw [map_one, div_one, map_one, div_one] at h; exact h

theorem ratFuncLift_algebraMap_const (a : K) : ratFuncLift i v hv (algebraMap K (RatFunc K) a) = i a := by
  rw [IsScalarTower.algebraMap_apply K K[X] (RatFunc K), ratFuncLift_algebraMap_polynomial, polynomialEvalAlgHom_apply, Polynomial.algebraMap_eq, eval₂_C]; rfl

theorem ratFuncLift_X : ratFuncLift i v hv RatFunc.X = v 0 := by
  rw [← RatFunc.algebraMap_X, ratFuncLift_algebraMap_polynomial, polynomialEvalAlgHom_apply, eval₂_X]

theorem ratFuncLift_comp_toAlgHom : (ratFuncLift i v hv).comp (IsScalarTower.toAlgHom k K (RatFunc K)) = i := by
  ext a; rw [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, ratFuncLift_algebraMap_const]

theorem mem_fieldRange_ratFuncLift_iff (x : K') : x ∈ (ratFuncLift i v hv).fieldRange ↔
    x ∈ IntermediateField.adjoin i.fieldRange (Set.range (fun _ : Fin 1 => v 0)) := by
  constructor
  · rintro ⟨r, rfl⟩
    show (ratFuncLift i v hv) r ∈ _
    rw [← RatFunc.num_div_denom r, ratFuncLift_div_algebraMap, polynomialEvalAlgHom_apply, polynomialEvalAlgHom_apply]
    have hp : ∀ q : K[X], q.eval₂ (i : K →+* K') (v 0) ∈ IntermediateField.adjoin i.fieldRange (Set.range (fun _ : Fin 1 => v 0)) := by
      intro q
      rw [eval₂_eq_sum_range]
      refine IntermediateField.sum_mem _ fun n _ => IntermediateField.mul_mem _ ?_ (pow_mem ?_ _)
      · exact IntermediateField.algebraMap_mem _ (⟨i (q.coeff n), AlgHom.mem_fieldRange.2 ⟨_, rfl⟩⟩ : i.fieldRange)
      · exact IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩
    exact IntermediateField.div_mem _ (hp _) (hp _)
  · intro hx
    refine (IntermediateField.adjoin_le_subfield (F := i.fieldRange) (S := Set.range (fun _ : Fin 1 => v 0))
      (K := (ratFuncLift i v hv).fieldRange.toSubfield) ?_ ?_) hx
    · rintro _ ⟨⟨y, hy⟩, rfl⟩
      obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hy
      exact AlgHom.mem_fieldRange.2 ⟨_, ratFuncLift_algebraMap_const i v hv f⟩
    · rintro _ ⟨_, rfl⟩
      exact AlgHom.mem_fieldRange.2 ⟨_, ratFuncLift_X i v hv⟩

theorem isPurelyTranscendentalBy_ratFuncLift_tail : IsPurelyTranscendentalBy (ratFuncLift i v hv) (Fin.tail v) := by
  refine ⟨?_, ?_⟩
  · set F := i.fieldRange
    let e' : Fin s ⊕ Fin 1 → Fin (s + 1) := Sum.elim Fin.succ (fun _ => 0)
    have he' : Function.Injective e' := by
      rintro (a | a) (b | b) h
      · simp only [e', Sum.elim_inl] at h; rw [Fin.succ_injective _ h]
      · simp only [e', Sum.elim_inl, Sum.elim_inr] at h; exact absurd h (Fin.succ_ne_zero a)
      · simp only [e', Sum.elim_inl, Sum.elim_inr] at h; exact absurd h.symm (Fin.succ_ne_zero b)
      · rw [Subsingleton.elim a b]
    have h1 : AlgebraicIndependent F (Sum.elim (Fin.tail v) (fun _ : Fin 1 => v 0)) := by
      have := hv.1.comp e' he'
      convert this using 1
      funext o; rcases o with a | a <;> rfl
    have h2 := (AlgebraicIndependent.sumElim_iff.1 h1).2
    have h3 := IntermediateField.algebraicIndependent_adjoin_iff.2 h2
    set E1 := IntermediateField.adjoin F (Set.range (fun _ : Fin 1 => v 0))
    let f : E1 →+* (ratFuncLift i v hv).fieldRange :=
      { toFun := fun x => ⟨x.1, (mem_fieldRange_ratFuncLift_iff i v hv x.1).2 x.2⟩
        map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have h4 := h3.ringHom_of_comp_eq f (RingHom.id K')
      (fun y => ⟨⟨y.1, (mem_fieldRange_ratFuncLift_iff i v hv y.1).1 y.2⟩, rfl⟩) Function.injective_id (by ext x; rfl)
    exact h4
  · rw [eq_top_iff, ← hv.2, IntermediateField.adjoin_le_iff]
    rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨_, ratFuncLift_algebraMap_const i v hv f⟩)
    · refine Fin.cases ?_ (fun b => ?_) a
      · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨_, ratFuncLift_X i v hv⟩)
      · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨b, rfl⟩)

theorem exists_field_isPurelyTranscendentalBy_single_lift (k K : Type u) [Field k] [Field K] [Algebra k K] :
    ∃ (K₁ : Type u) (_ : Field K₁) (_ : Algebra k K₁) (i₁ : K →ₐ[k] K₁) (u : K₁), IsPurelyTranscendentalBy i₁ ![u] ∧
      ∀ (K' : Type u) [Field K'] [Algebra k K'] (s : ℕ) (i : K →ₐ[k] K') (v : Fin (s + 1) → K'), IsPurelyTranscendentalBy i v →
        ∃ i' : K₁ →ₐ[k] K', i'.comp i₁ = i ∧ i' u = v 0 ∧ IsPurelyTranscendentalBy i' (Fin.tail v) :=
  ⟨RatFunc K, inferInstance, inferInstance, IsScalarTower.toAlgHom k K (RatFunc K), RatFunc.X, Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ScaledBallExtension.isPurelyTranscendentalBy_ratFuncX,
    fun _ _ _ _ i v hv => ⟨ratFuncLift i v hv, ratFuncLift_comp_toAlgHom i v hv, ratFuncLift_X i v hv, isPurelyTranscendentalBy_ratFuncLift_tail i v hv⟩⟩

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsStableChartOnGaussExtension

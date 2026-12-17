import Mathlib

open UniformSpace

universe u

namespace Foliation.Curves.Local.Derivations

noncomputable section

noncomputable def expNegWithTop : WithTop ℝ → ℝ
  | ⊤ => 0
  | (r : ℝ) => Real.exp (-r)

theorem expNegWithTop_coe (r : ℝ) : expNegWithTop (r : WithTop ℝ) = Real.exp (-r) := rfl

theorem expNegWithTop_top : expNegWithTop ⊤ = 0 := rfl

theorem expNegWithTop_nonneg (a : WithTop ℝ) : 0 ≤ expNegWithTop a := by
  induction a using WithTop.recTopCoe with
  | top => exact le_rfl
  | coe r => exact (Real.exp_pos _).le

theorem expNegWithTop_add (a b : WithTop ℝ) : expNegWithTop (a + b) = expNegWithTop a * expNegWithTop b := by
  induction a using WithTop.recTopCoe with
  | top => rw [WithTop.top_add, expNegWithTop_top, zero_mul]
  | coe r =>
    induction b using WithTop.recTopCoe with
    | top => rw [WithTop.add_top, expNegWithTop_top, mul_zero]
    | coe s =>
      rw [← WithTop.coe_add, expNegWithTop_coe, expNegWithTop_coe, expNegWithTop_coe, ← Real.exp_add]; ring_nf

theorem expNegWithTop_antitone {a b : WithTop ℝ} (h : a ≤ b) : expNegWithTop b ≤ expNegWithTop a := by
  induction b using WithTop.recTopCoe with
  | top => exact expNegWithTop_nonneg a
  | coe s =>
    induction a using WithTop.recTopCoe with
    | top => exact absurd h (by simp)
    | coe r =>
      rw [expNegWithTop_coe, expNegWithTop_coe]
      exact Real.exp_le_exp.mpr (by have := WithTop.coe_le_coe.mp h; linarith)

theorem expNegWithTop_eq_zero_iff {a : WithTop ℝ} : expNegWithTop a = 0 ↔ a = ⊤ := by
  induction a using WithTop.recTopCoe with
  | top => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | coe r => simp [expNegWithTop_coe, (Real.exp_pos _).ne']

theorem expNegWithTop_min (a b : WithTop ℝ) : expNegWithTop (min a b) = max (expNegWithTop a) (expNegWithTop b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_left (expNegWithTop_antitone h)]
  · rw [min_eq_right h, max_eq_right (expNegWithTop_antitone h)]

variable {K : Type u} [Field K]

noncomputable def absoluteValueOfValuation (ν : AddValuation K (WithTop ℝ)) : AbsoluteValue K ℝ where
  toFun a := expNegWithTop (ν a)
  map_mul' a b := by show expNegWithTop _ = expNegWithTop _ * expNegWithTop _; rw [AddValuation.map_mul, expNegWithTop_add]
  nonneg' a := expNegWithTop_nonneg _
  eq_zero' a := by show expNegWithTop _ = 0 ↔ _; rw [expNegWithTop_eq_zero_iff, AddValuation.top_iff]
  add_le' a b := by
    show expNegWithTop _ ≤ expNegWithTop _ + expNegWithTop _
    calc expNegWithTop (ν (a + b)) ≤ expNegWithTop (min (ν a) (ν b)) := expNegWithTop_antitone (ν.map_add a b)
      _ = max (expNegWithTop (ν a)) (expNegWithTop (ν b)) := expNegWithTop_min _ _
      _ ≤ expNegWithTop (ν a) + expNegWithTop (ν b) :=
        max_le (le_add_of_nonneg_right (expNegWithTop_nonneg _)) (le_add_of_nonneg_left (expNegWithTop_nonneg _))

theorem absoluteValueOfValuation_apply (ν : AddValuation K (WithTop ℝ)) (a : K) : absoluteValueOfValuation ν a = expNegWithTop (ν a) := rfl

theorem absoluteValueOfValuation_add_le_max (ν : AddValuation K (WithTop ℝ)) (a b : K) :
    absoluteValueOfValuation ν (a + b) ≤ max (absoluteValueOfValuation ν a) (absoluteValueOfValuation ν b) := by
  rw [absoluteValueOfValuation_apply, absoluteValueOfValuation_apply, absoluteValueOfValuation_apply, ← expNegWithTop_min]
  exact expNegWithTop_antitone (ν.map_add a b)

def WithValuationNorm (_ν : AddValuation K (WithTop ℝ)) : Type u := K

variable (ν : AddValuation K (WithTop ℝ))

noncomputable instance instNormedFieldWithValuationNorm : NormedField (WithValuationNorm ν) := (absoluteValueOfValuation ν).toNormedField

noncomputable def toWithValuationNorm : K →+* WithValuationNorm ν := RingHom.id K

theorem norm_toWithValuationNorm (a : K) : ‖toWithValuationNorm ν a‖ = expNegWithTop (ν a) := rfl

instance instIsUltrametricDistWithValuationNorm : IsUltrametricDist (WithValuationNorm ν) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    (fun a b => absoluteValueOfValuation_add_le_max ν a b)

instance instCharZeroWithValuationNorm [CharZero K] : CharZero (WithValuationNorm ν) := inferInstanceAs (CharZero K)

theorem withValuationNorm_exists_one_lt_norm (hν : ∃ f : K, f ≠ 0 ∧ ν f ≠ 0) : ∃ a : WithValuationNorm ν, 1 < ‖a‖ := by
  obtain ⟨f, hf0, hf⟩ := hν
  have htop : ν f ≠ ⊤ := fun h => hf0 ((AddValuation.top_iff ν).mp h)
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp htop
  have hr0 : r ≠ 0 := by rintro rfl; exact hf (by rw [← hr]; rfl)
  have hn : ‖toWithValuationNorm ν f‖ = Real.exp (-r) := by rw [norm_toWithValuationNorm, ← hr, expNegWithTop_coe]
  rcases lt_or_gt_of_ne hr0 with h | h
  · exact ⟨toWithValuationNorm ν f, by rw [hn, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)⟩
  · refine ⟨(toWithValuationNorm ν f)⁻¹, ?_⟩
    rw [norm_inv, hn, ← Real.exp_neg, neg_neg]
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr h

variable [hν : Fact (∃ f : K, f ≠ 0 ∧ ν f ≠ 0)]

noncomputable instance instNontriviallyNormedFieldWithValuationNorm : NontriviallyNormedField (WithValuationNorm ν) :=
  { (inferInstance : NormedField (WithValuationNorm ν)) with non_trivial := withValuationNorm_exists_one_lt_norm ν hν.out }

abbrev ValuationCompletion := Completion (WithValuationNorm ν)

instance instIsUltrametricDistValuationCompletion : IsUltrametricDist (ValuationCompletion ν) := IsUltrametricDist.of_normedAlgebra (WithValuationNorm ν)

noncomputable instance instNontriviallyNormedFieldValuationCompletion : NontriviallyNormedField (ValuationCompletion ν) :=
  { (inferInstance : NormedField (ValuationCompletion ν)) with
    non_trivial := by
      obtain ⟨a, ha⟩ := withValuationNorm_exists_one_lt_norm ν hν.out
      exact ⟨(a : ValuationCompletion ν), by rw [Completion.norm_coe]; exact ha⟩ }

abbrev ValuationCompletionAlgClosure := AlgebraicClosure (ValuationCompletion ν)

noncomputable instance instNormedFieldValuationCompletionAlgClosure : NormedField (ValuationCompletionAlgClosure ν) := spectralNorm.normedField (ValuationCompletion ν) (ValuationCompletionAlgClosure ν)

instance instIsUltrametricDistValuationCompletionAlgClosure : IsUltrametricDist (ValuationCompletionAlgClosure ν) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    (isNonarchimedean_spectralNorm (K := ValuationCompletion ν) (L := ValuationCompletionAlgClosure ν))

theorem norm_algebraMap_valuationCompletionAlgClosure (y : ValuationCompletion ν) : ‖algebraMap (ValuationCompletion ν) (ValuationCompletionAlgClosure ν) y‖ = ‖y‖ :=
  spectralNorm_extends (K := ValuationCompletion ν) (L := ValuationCompletionAlgClosure ν) y

abbrev AlgClosureInValuationCompletion := algebraicClosure (WithValuationNorm ν) (ValuationCompletionAlgClosure ν)

instance instIsUltrametricDistAlgClosureInValuationCompletion : IsUltrametricDist (AlgClosureInValuationCompletion ν) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    (fun a b => (IsUltrametricDist.norm_add_le_max (a : ValuationCompletionAlgClosure ν) (b : ValuationCompletionAlgClosure ν) : _))

instance instIsAlgClosedAlgClosureInValuationCompletion : IsAlgClosed (AlgClosureInValuationCompletion ν) := (algebraicClosure.isAlgClosure (WithValuationNorm ν) (ValuationCompletionAlgClosure ν)).isAlgClosed

abbrev CompletedAlgClosure := Completion (AlgClosureInValuationCompletion ν)

noncomputable def toCompletedAlgClosure : K →+* CompletedAlgClosure ν :=
  (algebraMap (AlgClosureInValuationCompletion ν) (CompletedAlgClosure ν)).comp ((algebraMap (WithValuationNorm ν) (AlgClosureInValuationCompletion ν)).comp (toWithValuationNorm ν))

theorem norm_toCompletedAlgClosure (a : K) : ‖toCompletedAlgClosure ν a‖ = expNegWithTop (ν a) := by
  show ‖((algebraMap (WithValuationNorm ν) (AlgClosureInValuationCompletion ν) (toWithValuationNorm ν a) : AlgClosureInValuationCompletion ν) : CompletedAlgClosure ν)‖ = _
  rw [Completion.norm_coe]
  show ‖algebraMap (WithValuationNorm ν) (ValuationCompletionAlgClosure ν) (toWithValuationNorm ν a)‖ = _
  rw [IsScalarTower.algebraMap_apply (WithValuationNorm ν) (ValuationCompletion ν) (ValuationCompletionAlgClosure ν), norm_algebraMap_valuationCompletionAlgClosure]
  show ‖((toWithValuationNorm ν a : WithValuationNorm ν) : ValuationCompletion ν)‖ = _
  rw [Completion.norm_coe, norm_toWithValuationNorm]

instance instIsUltrametricDistCompletedAlgClosure : IsUltrametricDist (CompletedAlgClosure ν) := IsUltrametricDist.of_normedAlgebra (AlgClosureInValuationCompletion ν)

noncomputable instance instNontriviallyNormedFieldCompletedAlgClosure : NontriviallyNormedField (CompletedAlgClosure ν) :=
  { (inferInstance : NormedField (CompletedAlgClosure ν)) with
    non_trivial := by
      obtain ⟨a, ha⟩ := withValuationNorm_exists_one_lt_norm ν hν.out
      refine ⟨toCompletedAlgClosure ν (show K from a), ?_⟩
      rw [norm_toCompletedAlgClosure]; exact ha }

instance instCharZeroAlgClosureInValuationCompletion [CharZero K] : CharZero (AlgClosureInValuationCompletion ν) :=
  charZero_of_injective_algebraMap (R := WithValuationNorm ν) (A := AlgClosureInValuationCompletion ν) (algebraMap (WithValuationNorm ν) (AlgClosureInValuationCompletion ν)).injective

instance instCharZeroCompletedAlgClosure [CharZero K] : CharZero (CompletedAlgClosure ν) :=
  charZero_of_injective_algebraMap (R := AlgClosureInValuationCompletion ν) (A := CompletedAlgClosure ν) (algebraMap (AlgClosureInValuationCompletion ν) (CompletedAlgClosure ν)).injective

instance instIsAlgClosedCompletedAlgClosure [CharZero K] : IsAlgClosed (CompletedAlgClosure ν) :=
  IsAlgClosed.of_denseRange (K := AlgClosureInValuationCompletion ν) (L := CompletedAlgClosure ν) Completion.denseRange_coe

theorem denseRange_algClosureInValuationCompletion : DenseRange (algebraMap (AlgClosureInValuationCompletion ν) (CompletedAlgClosure ν)) := Completion.denseRange_coe

theorem exists_polynomial_of_algClosureInValuationCompletion (e : AlgClosureInValuationCompletion ν) :
    ∃ p : Polynomial (WithValuationNorm ν), p ≠ 0 ∧
      Polynomial.eval₂ ((algebraMap (AlgClosureInValuationCompletion ν) (CompletedAlgClosure ν)).comp (algebraMap (WithValuationNorm ν) (AlgClosureInValuationCompletion ν)))
        (algebraMap (AlgClosureInValuationCompletion ν) (CompletedAlgClosure ν) e) p = 0 := by
  have he : IsAlgebraic (WithValuationNorm ν) (e : ValuationCompletionAlgClosure ν) := (mem_algebraicClosure_iff).mp e.2
  obtain ⟨p, hp0, hp⟩ := he
  refine ⟨p, hp0, ?_⟩
  rw [← Polynomial.hom_eval₂]
  have h1 : ((Polynomial.aeval e p : AlgClosureInValuationCompletion ν) : ValuationCompletionAlgClosure ν) = Polynomial.aeval (e : ValuationCompletionAlgClosure ν) p :=
    (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom (WithValuationNorm ν) (AlgClosureInValuationCompletion ν) (ValuationCompletionAlgClosure ν)) e p).symm
  have h0 : Polynomial.aeval e p = 0 := by
    apply Subtype.ext
    rw [h1, hp]; rfl
  rw [← Polynomial.aeval_def, h0, map_zero]

end

end Foliation.Curves.Local.Derivations

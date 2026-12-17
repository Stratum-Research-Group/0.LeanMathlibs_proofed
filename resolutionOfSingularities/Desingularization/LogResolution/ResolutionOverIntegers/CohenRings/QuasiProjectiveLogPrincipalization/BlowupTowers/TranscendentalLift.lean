import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TranscendentalExtensionLift
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.UntiltPointTranscendentalLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Polynomial
universe u

namespace LiftedPoint
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltPointExtension (polynomialToField polynomialToField_injective polynomialToField_C polynomialToField_X coeff_mul_eq_of_polynomialToField_eq)
variable {Λ K K₂ : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K₂] [Algebra Λ K₂] [Algebra K K₂]
  [IsScalarTower Λ K K₂]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {m : ℕ} {t : Fin m → Λ}

noncomputable def polynomialEvalUntilt (Q : UntiltPoint Vp Λ K t) (cT : UntiltField Vp Q.ξ) : Polynomial Q.R →+* UntiltField Vp Q.ξ :=
  Polynomial.eval₂RingHom Q.η cT

theorem polynomialEvalUntilt_C (Q : UntiltPoint Vp Λ K t) (cT : UntiltField Vp Q.ξ) (s : Q.R) : polynomialEvalUntilt Q cT (C s) = Q.η s := by
  simp [polynomialEvalUntilt]

theorem polynomialEvalUntilt_X (Q : UntiltPoint Vp Λ K t) (cT : UntiltField Vp Q.ξ) : polynomialEvalUntilt Q cT X = cT := by
  simp [polynomialEvalUntilt]

theorem exists_eval_coeff_ne_zero (Q : UntiltPoint Vp Λ K t) (cT : UntiltField Vp Q.ξ) {b : Polynomial Q.R} (h : polynomialEvalUntilt Q cT b ≠ 0) :
    ∃ i, Q.η (b.coeff i) ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  simp only [polynomialEvalUntilt, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  simp [hc i]

section
variable (Q : UntiltPoint Vp Λ K t) (T : K₂) (cT : UntiltField Vp Q.ξ) [IsDomain (UntiltRing Vp Q.ξ)]

def liftedSupport : Subalgebra Λ K₂ where
  carrier := {f | ∃ a b : Polynomial Q.R, polynomialEvalUntilt Q cT b ≠ 0 ∧ f * polynomialToField Q.R T b = polynomialToField Q.R T a}
  mul_mem' := by
    rintro x y ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
    refine ⟨a * a', b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_⟩
    rw [map_mul, map_mul, ← h, ← h']; ring
  add_mem' := by
    rintro x y ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
    refine ⟨a * b' + a' * b, b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, ← h, ← h']; ring
  algebraMap_mem' := by
    intro r
    refine ⟨C (algebraMap Λ Q.R r), 1, by simp, ?_⟩
    rw [map_one, mul_one, polynomialToField_C, IsScalarTower.algebraMap_apply Λ K K₂]
    rfl

variable {Q T cT}

theorem mem_liftedSupport_iff {f : K₂} : f ∈ liftedSupport Q T cT ↔ ∃ a b : Polynomial Q.R, polynomialEvalUntilt Q cT b ≠ 0 ∧ f * polynomialToField Q.R T b = polynomialToField Q.R T a :=
  Iff.rfl

theorem polynomialEvalUntilt_mul_eq_of_eq_ratio (hT : Transcendental K T) {f : K₂} {a b a' b' : Polynomial Q.R}
    (h : f * polynomialToField Q.R T b = polynomialToField Q.R T a) (h' : f * polynomialToField Q.R T b' = polynomialToField Q.R T a') :
    polynomialEvalUntilt Q cT a * polynomialEvalUntilt Q cT b' = polynomialEvalUntilt Q cT a' * polynomialEvalUntilt Q cT b := by
  have e : a * b' = a' * b := by
    apply polynomialToField_injective Q.R hT
    rw [map_mul, map_mul, ← h, ← h']; ring
  rw [← map_mul, ← map_mul, e]

noncomputable def fractionEval (x : liftedSupport Q T cT) : UntiltField Vp Q.ξ :=
  polynomialEvalUntilt Q cT (x.2.choose) / polynomialEvalUntilt Q cT (x.2.choose_spec.choose)

theorem fractionEval_eq_div (hT : Transcendental K T) (x : liftedSupport Q T cT) {a b : Polynomial Q.R} (hb : polynomialEvalUntilt Q cT b ≠ 0)
    (h : (x : K₂) * polynomialToField Q.R T b = polynomialToField Q.R T a) : fractionEval x = polynomialEvalUntilt Q cT a / polynomialEvalUntilt Q cT b := by
  obtain ⟨hb0, h0⟩ := x.2.choose_spec.choose_spec
  unfold fractionEval
  rw [div_eq_div_iff hb0 hb]
  exact polynomialEvalUntilt_mul_eq_of_eq_ratio hT h0 h

noncomputable def fractionEvalRingHom (hT : Transcendental K T) : liftedSupport Q T cT →+* UntiltField Vp Q.ξ where
  toFun := fractionEval
  map_one' := by
    rw [fractionEval_eq_div hT 1 (a := 1) (b := 1) (by simp) (by simp)]; simp
  map_mul' := by
    intro x y
    obtain ⟨a, b, hb, h⟩ := x.2
    obtain ⟨a', b', hb', h'⟩ := y.2
    have hbb : polynomialEvalUntilt Q cT (b * b') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hb'
    rw [fractionEval_eq_div hT x hb h, fractionEval_eq_div hT y hb' h', fractionEval_eq_div hT (x * y) hbb (a := a * a')
      (by rw [Subalgebra.coe_mul, map_mul, map_mul, ← h, ← h']; ring)]
    rw [map_mul, map_mul, mul_div_mul_comm]
  map_zero' := by
    rw [fractionEval_eq_div hT 0 (a := 0) (b := 1) (by simp) (by simp)]; simp
  map_add' := by
    intro x y
    obtain ⟨a, b, hb, h⟩ := x.2
    obtain ⟨a', b', hb', h'⟩ := y.2
    have hbb : polynomialEvalUntilt Q cT (b * b') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hb'
    rw [fractionEval_eq_div hT x hb h, fractionEval_eq_div hT y hb' h', fractionEval_eq_div hT (x + y) hbb (a := a * b' + a' * b)
      (by rw [Subalgebra.coe_add, map_add, map_mul, map_mul, map_mul, ← h, ← h']; ring)]
    rw [div_add_div _ _ hb hb', map_add, map_mul, map_mul, map_mul]
    congr 1; ring

theorem liftedEval_algebraMap (hT : Transcendental K T) (c : Λ) :
    fractionEvalRingHom hT (algebraMap Λ (liftedSupport Q T cT) c) = Q.η (algebraMap Λ Q.R c) := by
  have hm : ((algebraMap Λ (liftedSupport Q T cT) c : liftedSupport Q T cT) : K₂) * polynomialToField Q.R T 1 =
      polynomialToField Q.R T (C (algebraMap Λ Q.R c)) := by
    rw [map_one, mul_one, polynomialToField_C, Subalgebra.coe_algebraMap, IsScalarTower.algebraMap_apply Λ K K₂]; rfl
  show fractionEval _ = _
  rw [fractionEval_eq_div hT _ (by simp) hm, map_one, div_one, polynomialEvalUntilt_C]

theorem liftedEval_eq_zero_iff_not_isUnitIn (hT : Transcendental K T) (x : liftedSupport Q T cT) :
    fractionEvalRingHom hT x = 0 ↔ ¬ IsUnitIn (liftedSupport Q T cT) (x : K₂) := by
  constructor
  · rintro h0 ⟨-, hne, hinv⟩
    have e : x * (⟨(x : K₂)⁻¹, hinv⟩ : liftedSupport Q T cT) = 1 := Subtype.ext (by simp [hne])
    have := congrArg (fractionEvalRingHom hT) e
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  · intro hU
    by_contra h0
    apply hU
    obtain ⟨a, b, hb, h⟩ := x.2
    have hpa : polynomialEvalUntilt Q cT a ≠ 0 := by
      intro hz; apply h0; show fractionEval x = 0; rw [fractionEval_eq_div hT x hb h, hz, zero_div]
    have hx0 : (x : K₂) ≠ 0 := by
      intro hz; apply hpa
      have : a = 0 := polynomialToField_injective Q.R hT (by rw [← h, hz, zero_mul, map_zero])
      rw [this, map_zero]
    refine ⟨x.2, hx0, b, a, hpa, ?_⟩
    rw [← h, inv_mul_cancel_left₀ hx0]

noncomputable def liftedPoint (hT : Transcendental K T) : UntiltPoint Vp Λ K₂ t where
  ξ := Q.ξ
  dist := Q.dist
  R := liftedSupport Q T cT
  η := fractionEvalRingHom hT
  ker := liftedEval_eq_zero_iff_not_isUnitIn hT
  adm := fun i => by rw [liftedEval_algebraMap]; exact Q.adm i
  bdd := fun c => by rw [liftedEval_algebraMap]; exact Q.bdd c

theorem liftedPoint_restrict (hT : Transcendental K T) :
    UntiltRestrictsTo (IsScalarTower.toAlgHom Λ K K₂) (liftedPoint (Q := Q) (cT := cT) hT) Q := by
  refine ⟨rfl, ?_, ?_⟩
  · ext f
    simp only [Subalgebra.mem_comap]
    constructor
    · intro hf
      refine ⟨C ⟨f, hf⟩, 1, by simp, ?_⟩
      rw [map_one, mul_one, polynomialToField_C]; rfl
    · rintro ⟨a, b, hb, h⟩
      have h' : algebraMap K K₂ f * polynomialToField Q.R T b = polynomialToField Q.R T a := h
      obtain ⟨i, hi⟩ := exists_eval_coeff_ne_zero Q cT hb
      have hU : IsUnitIn Q.R ((b.coeff i : Q.R) : K) := by
        by_contra hn; exact hi ((Q.ker _).2 hn)
      have hc := coeff_mul_eq_of_polynomialToField_eq Q.R hT h' i
      have e : f = (a.coeff i : K) * ((b.coeff i : Q.R) : K)⁻¹ := by
        rw [← hc, mul_inv_cancel_right₀ hU.2.1]
      rw [e]; exact Q.R.mul_mem (a.coeff i).2 hU.2.2
  · intro x hx hx'
    have hx'' : IsScalarTower.toAlgHom Λ K K₂ x ∈ liftedSupport Q T cT := hx'
    show Q.η ⟨x, hx⟩ = fractionEval (⟨_, hx''⟩ : liftedSupport Q T cT)
    have hm : ((⟨IsScalarTower.toAlgHom Λ K K₂ x, hx''⟩ : liftedSupport Q T cT) : K₂) * polynomialToField Q.R T 1 =
        polynomialToField Q.R T (C ⟨x, hx⟩) := by
      rw [map_one, mul_one, polynomialToField_C]; rfl
    have e := fractionEval_eq_div hT _ (by simp) hm
    rw [map_one, div_one, polynomialEvalUntilt_C] at e
    exact e.symm

theorem liftedPoint_eval_variable_eq (hT : Transcendental K T) : ∃ h : T ∈ (liftedPoint (Q := Q) (cT := cT) hT).R,
    (liftedPoint (Q := Q) (cT := cT) hT).η ⟨T, h⟩ = cT := by
  have hm : T * polynomialToField Q.R T 1 = polynomialToField Q.R T X := by rw [map_one, mul_one, polynomialToField_X]
  have hmem : T ∈ liftedSupport Q T cT := mem_liftedSupport_iff.2 ⟨X, 1, by simp, hm⟩
  refine ⟨hmem, ?_⟩
  have e := fractionEval_eq_div hT (⟨T, hmem⟩ : liftedSupport Q T cT) (a := X) (b := 1) (by simp) hm
  rw [map_one, div_one, polynomialEvalUntilt_X] at e
  exact e

theorem adjoin_le_liftedPoint_support (hT : Transcendental K T) :
    Algebra.adjoin Λ (((mapToExtensionField (K' := K₂) Q.R : Subalgebra Λ K₂) : Set K₂) ∪ {T}) ≤ (liftedPoint (Q := Q) (cT := cT) hT).R := by
  refine Algebra.adjoin_le ?_
  rintro y (hy | hy)
  · obtain ⟨s, hs, rfl⟩ := Subalgebra.mem_map.1 hy
    refine ⟨C ⟨s, hs⟩, 1, by simp, ?_⟩
    rw [map_one, mul_one, polynomialToField_C]; rfl
  · rw [Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨X, 1, by simp, by rw [map_one, mul_one, polynomialToField_X]⟩

end

end LiftedPoint

section
variable (Λ : Type u) [CommRing Λ] (p : ℕ) [Fact p.Prime] {m : ℕ} (t : Fin m → Λ)

theorem existsLiftToTranscendentalExtension : ExistsLiftToTranscendentalExtension Λ p t := by
  intro K K₂ _ _ _ _ _ _ O _ _ _ Vp hcy T Q c hT
  have : IsDomain (UntiltRing Vp Q.ξ) := (hcy Q.ξ Q.dist).2.1
  let cT : UntiltField Vp Q.ξ := algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p c))
  refine ⟨LiftedPoint.liftedPoint (Q := Q) (cT := cT) hT, LiftedPoint.liftedPoint_restrict hT, ?_, LiftedPoint.adjoin_le_liftedPoint_support hT⟩
  exact LiftedPoint.liftedPoint_eval_variable_eq hT

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls

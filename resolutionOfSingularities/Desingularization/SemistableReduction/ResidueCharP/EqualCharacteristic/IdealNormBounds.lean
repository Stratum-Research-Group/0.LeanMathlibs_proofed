import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IdealNormArithmetic
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ModelProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.FrameSpaceModel
noncomputable section
namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IdealNormBounds
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ValuationPointProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

theorem idealNorm_mul_add_pow_integralClosure_bounds (hIcl : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureProperties vk K) {W : ModelSpace vk K} {I J : IdealSheaf vk K} {w : SeminormPoint vk K} (hW : IsSeparatedVariety W)
    (hI : IsCoherentIdealSheaf W I) (hJ : IsCoherentIdealSheaf W J) (h : ∃ R ∈ W, w.HasCenter R) :
    idealNorm W (idealMul I J) w = idealNorm W I w * idealNorm W J w ∧
    idealNorm W (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.idealAdd I J) w = max (idealNorm W I w) (idealNorm W J w) ∧
    (∀ n, idealNorm W (idealPow I n) w = idealNorm W I w ^ n) ∧
    idealNorm W (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal I) w = idealNorm W I w ∧ 0 ≤ idealNorm W I w ∧ idealNorm W I w ≤ 1 ∧
    ∀ R ∈ W, w.HasCenter R → (idealNorm W I w = 1 ↔ (1 : K) ∈ I R) := by
  obtain ⟨R, hR, c⟩ := h
  obtain ⟨a, ha, SI, hIS, hbI, eI⟩ := exists_mem_idealNorm_eq_toFun hW hI hR c
  obtain ⟨b, hb, SJ, hJS, hbJ, eJ⟩ := exists_mem_idealNorm_eq_toFun hW hJ hR c
  have haR := (hbI a ha).1
  have hbR := (hbJ b hb).1
  have hva1 : w.v a ≤ 1 := (c.2 a haR).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eI, eJ, ← w.mul _ (c.1 haR) _ (c.1 hbR)]
    refine idealNorm_eq_of_forall_le hW hR c (Submodule.subset_span ⟨a, ha, b, hb, rfl⟩) fun f hf => ?_
    rw [w.mul _ (c.1 haR) _ (c.1 hbR)]
    refine (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.toFun_le_of_mem_span c ?_ (mul_nonneg (w.nonneg a) (w.nonneg b)) ?_ f hf).2
    · rintro _ ⟨x, hx, y, hy, rfl⟩; exact mul_mem (hbI x hx).1 (hbJ y hy).1
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      rw [w.mul _ (c.1 (hbI x hx).1) _ (c.1 (hbJ y hy).1)]
      exact mul_le_mul (hbI x hx).2 (hbJ y hy).2 (w.nonneg _) (w.nonneg _)
  · have sub : I R ∪ J R ⊆ R := by rintro x (hx | hx); exacts [(hbI x hx).1, (hbJ x hx).1]
    rcases le_total (w.v a) (w.v b) with hab | hab
    · rw [eI, eJ, max_eq_right hab]
      refine idealNorm_eq_of_forall_le hW hR c (Submodule.subset_span (Or.inr hb)) fun f hf =>
        (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.toFun_le_of_mem_span c sub (w.nonneg b) ?_ f hf).2
      rintro x (hx | hx); exacts [(hbI x hx).2.trans hab, (hbJ x hx).2]
    · rw [eI, eJ, max_eq_left hab]
      refine idealNorm_eq_of_forall_le hW hR c (Submodule.subset_span (Or.inl ha)) fun f hf =>
        (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.toFun_le_of_mem_span c sub (w.nonneg a) ?_ f hf).2
      rintro x (hx | hx); exacts [(hbI x hx).2, (hbJ x hx).2.trans hab]
  · have hspan : ∀ y ∈ Submodule.span R (I R), y ∈ R ∧ w.v y ≤ w.v a :=
      Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.toFun_le_of_mem_span c (fun x hx => (hbI x hx).1) (w.nonneg a) (fun x hx => (hbI x hx).2)
    have hpow : ∀ n : ℕ, ∀ f ∈ (Submodule.span R (I R)) ^ n, f ∈ R ∧ w.v f ≤ w.v a ^ n := by
      intro n
      induction n with
      | zero =>
        intro f hf
        rw [pow_zero] at hf
        obtain ⟨r, rfl⟩ := Submodule.mem_one.1 hf
        exact ⟨r.2, by rw [pow_zero]; exact (c.2 r r.2).1⟩
      | succ n ih =>
        intro f hf
        rw [pow_succ] at hf
        refine Submodule.mul_induction_on hf (fun x hx y hy => ?_) (fun x y hx hy => ?_)
        · have h1 := ih x hx
          have h2 := hspan y hy
          refine ⟨mul_mem h1.1 h2.1, ?_⟩
          rw [w.mul _ (c.1 h1.1) _ (c.1 h2.1), pow_succ]
          exact mul_le_mul h1.2 h2.2 (w.nonneg _) (pow_nonneg (w.nonneg _) _)
        · exact ⟨add_mem hx.1 hy.1, (w.add _ (c.1 hx.1) _ (c.1 hy.1)).trans (max_le hx.2 hy.2)⟩
    have hvpow : ∀ n : ℕ, w.v (a ^ n) = w.v a ^ n := by
      intro n
      induction n with
      | zero => simp [w.one]
      | succ n ih => rw [pow_succ, pow_succ, w.mul _ (c.1 (pow_mem haR n)) _ (c.1 haR), ih]
    intro n
    rw [eI, ← hvpow n]
    exact idealNorm_eq_of_forall_le hW hR c (Submodule.pow_mem_pow _ (Submodule.subset_span ha) n)
      fun f hf => hvpow n ▸ (hpow n f hf).2
  · rw [eI]
    refine idealNorm_eq_of_forall_le hW hR c (hIcl.span.2.2.1 (Submodule.subset_span ha)) fun f hf => ?_
    by_cases hfw : f ∈ w.R
    · exact hIcl.norm c (fun x hx => c.1 (hbI x hx).1) hfw hf (w.nonneg a) (fun x hx => (hbI x hx).2)
    · rw [w.junk f hfw]; exact w.nonneg a
  · rw [eI]; exact w.nonneg a
  · rw [eI]; exact hva1
  · intro R' hR' c'
    have e := eq_of_hasCenter_of_hasCenter hW hR' hR c' c
    subst e
    rw [eI]
    constructor
    · intro h1
      have hu : IsUnitIn R' a := by
        by_contra hn
        have := ((c.2 a haR).2).2 hn
        linarith
      rw [hIS] at ha ⊢
      have e1 : (1 : K) = (⟨a⁻¹, hu.2.2⟩ : R') • a := by
        show (1 : K) = a⁻¹ * a
        rw [inv_mul_cancel₀ hu.2.1]
      rw [e1]
      exact Submodule.smul_mem _ _ ha
    · intro h1
      have := (hbI 1 h1).2
      rw [w.one] at this
      linarith

end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IdealNormBounds

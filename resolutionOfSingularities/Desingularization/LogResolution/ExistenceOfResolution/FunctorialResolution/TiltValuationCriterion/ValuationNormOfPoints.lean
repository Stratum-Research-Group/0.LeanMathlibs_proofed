import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.IdentityChartPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.AffineIdealSheaves
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveBlowup.SpecIdealSheafComap
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.ValuationNormOfPoints
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.exists_ringHom_valuation_eq (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hF1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp) {A : Type u} [CommRing A] (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.IsFiniteTypeOverZMod p A)
    (w : Valuation A ℝ≥0) (hw : ∀ a, w a ≤ 1) : ∃ φ : A →+* O, ∀ a, Vp.v (φ a) = w a := by
  obtain ⟨N, ψ, hψ⟩ := hA
  have hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsMulUltrametricSeminorm (fun f => w (ψ f)) := by
    refine ⟨by simp, by simp, fun x y => by simp, fun x y => ?_⟩
    show w (ψ (x + y)) ≤ max (w (ψ x)) (w (ψ y))
    rw [map_add]
    exact w.map_add _ _
  obtain ⟨τ, hτ⟩ := hF1 N (fun f => w (ψ f)) hS (fun f => hw _)
  let g : MvPolynomial (Fin N) (ZMod p) →+* O :=
    MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl p) O) τ
  have hg : ∀ f, Vp.v (g f) = w (ψ f) := fun f => (hτ f).symm
  have hker : RingHom.ker ψ ≤ RingHom.ker g := by
    intro f hf
    rw [RingHom.mem_ker] at hf ⊢
    apply Vp.eq_zero
    rw [hg, hf, map_zero]
  refine ⟨ψ.liftOfSurjective hψ ⟨g, hker⟩, fun a => ?_⟩
  obtain ⟨f, rfl⟩ := hψ a
  rw [RingHom.liftOfSurjective_comp_apply]
  exact hg f

end

section
variable {A : Type u} [CommRing A]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.le_valuationNorm {w : Valuation A ℝ≥0} (hw : ∀ a, w a ≤ 1) {I : Ideal A} {a : A} (ha : a ∈ I) :
    (w a : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.valuationNorm w I :=
  le_csSup ⟨1, by rintro _ ⟨b, -, rfl⟩; exact_mod_cast hw b⟩ ⟨a, ha, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.valuationNorm_nonneg (w : Valuation A ℝ≥0) (I : Ideal A) : 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.valuationNorm w I := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.valuationNorm
  by_cases hb : BddAbove ((fun a => (w a : ℝ)) '' (I : Set A))
  · exact le_trans (by simp) (le_csSup hb ⟨0, I.zero_mem, rfl⟩)
  · rw [csSup_of_not_bddAbove hb]; simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.valuationNorm_map {B : Type u} [CommRing B] (φ : A →+* B) (w : Valuation A ℝ≥0) (hw : ∀ a, w a ≤ 1)
    (v : Valuation B ℝ≥0) (hv : ∀ b, v b ≤ 1) (hφ : ∀ a, v (φ a) = w a) (I : Ideal A) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.valuationNorm v (I.map φ) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.valuationNorm w I := by
  apply le_antisymm
  · refine csSup_le ⟨_, 0, (I.map φ).zero_mem, rfl⟩ ?_
    rintro _ ⟨b, hb, rfl⟩
    have key : ∀ b ∈ I.map φ, (v b : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.valuationNorm w I := by
      intro b hb
      rw [Ideal.map] at hb
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
      · rintro _ ⟨a, ha, rfl⟩; rw [hφ]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.le_valuationNorm hw ha
      · simpa using _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.valuationNorm_nonneg w I
      · intro x y _ _ hx hy
        calc (v (x + y) : ℝ) ≤ max (v x : ℝ) (v y) := by exact_mod_cast v.map_add x y
          _ ≤ _ := max_le hx hy
      · intro c x _ hx
        rw [smul_eq_mul, map_mul]
        calc ((v c * v x : ℝ≥0) : ℝ) = (v c : ℝ) * v x := by push_cast; ring
          _ ≤ 1 * v x := by gcongr; exact_mod_cast hv c
          _ ≤ _ := by rw [one_mul]; exact hx
    exact key b hb
  · refine csSup_le ⟨_, 0, I.zero_mem, rfl⟩ ?_
    rintro _ ⟨a, ha, rfl⟩
    show (w a : ℝ) ≤ _
    rw [← hφ]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.le_valuationNorm hv (Ideal.mem_map_of_mem φ ha)

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.ValuationNormOfPoints

import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.FractionRepresentation
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionEvaluation
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfTubePoint
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfTubePoint
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm (isUnitIn_inv isUnitIn_of_toFun_ne_zero toFun_ne_zero_of_isUnitIn toFun_zero algebraMap_fractionRing_ne_zero)
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfTubePoint.tiltRingHom {N : ℕ} (τ : MvPolynomial (Fin N) kb →+* O) : MvPolynomial (Fin N) kb →+* O := τ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfTubePoint.tiltRingHom_ne_zero_of_toFun_eval_ne_zero (V : PerfectCompleteValuation p O) (w : LocalSeminorm kb Kb) {N : ℕ} {b : Fin N → Kb} {τ : MvPolynomial (Fin N) kb →+* O}
    (hτ : ∀ f, (V.v (tiltRingHom τ f) : ℝ) = w.v (eval b f)) {g : MvPolynomial (Fin N) kb}
    (hg : w.v (eval b g) ≠ 0) : tiltRingHom τ g ≠ 0 := fun h =>
  hg (by rw [← hτ, h, V.v.map_zero, NNReal.coe_zero])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfTubePoint.tiltRingHom_div_eq_of_eval_div_eq [IsDomain O] (V : PerfectCompleteValuation p O) (w : LocalSeminorm kb Kb) {N : ℕ} {b : Fin N → Kb} {τ : MvPolynomial (Fin N) kb →+* O}
    (hτ : ∀ f, (V.v (tiltRingHom τ f) : ℝ) = w.v (eval b f)) {f g f' g' : MvPolynomial (Fin N) kb}
    (hg : w.v (eval b g) ≠ 0) (hg' : w.v (eval b g') ≠ 0)
    (h : eval b f / eval b g = eval b f' / eval b g') :
    algebraMap O (FractionRing O) (tiltRingHom τ f) / algebraMap O (FractionRing O) (tiltRingHom τ g)
      = algebraMap O (FractionRing O) (tiltRingHom τ f') / algebraMap O (FractionRing O) (tiltRingHom τ g') := by
  rw [div_eq_div_iff (eval_ne_zero_of_toFun_ne_zero w hg) (eval_ne_zero_of_toFun_ne_zero w hg')] at h
  have h0 : eval b (f * g' - f' * g) = 0 := by
    rw [map_sub, map_mul, map_mul, h]; ring
  have h1 : tiltRingHom τ (f * g' - f' * g) = 0 := by
    apply V.eq_zero
    have h2 := hτ (f * g' - f' * g)
    rw [h0, toFun_zero] at h2
    exact_mod_cast h2
  rw [map_sub, map_mul, map_mul, sub_eq_zero] at h1
  rw [div_eq_div_iff (algebraMap_fractionRing_ne_zero (tiltRingHom_ne_zero_of_toFun_eval_ne_zero V w hτ hg)) (algebraMap_fractionRing_ne_zero (tiltRingHom_ne_zero_of_toFun_eval_ne_zero V w hτ hg'))]
  have h3 := congrArg (algebraMap O (FractionRing O)) h1
  rw [map_mul, map_mul] at h3
  exact h3

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfTubePoint.toFun_eq_div_of_eq_eval_div (w : LocalSeminorm kb Kb) {N : ℕ} {b : Fin N → Kb} (hb : ∀ i, b i ∈ w.R) {x : Kb} (hxR : x ∈ w.R)
    {f g : MvPolynomial (Fin N) kb} (hg : w.v (eval b g) ≠ 0)
    (hx : x = eval b f / eval b g) : w.v x = w.v (eval b f) / w.v (eval b g) := by
  rw [eq_div_iff (eval_ne_zero_of_toFun_ne_zero w hg)] at hx
  rw [eq_div_iff hg, ← w.mul _ hxR _ (eval_mem w b hb g), hx]

section
variable [IsDomain O] (V : PerfectCompleteValuation p O) (w : LocalSeminorm kb Kb) {N : ℕ} (b : Fin N → Kb) (τ : MvPolynomial (Fin N) kb →+* O)
  (hτ : ∀ f, (V.v (tiltRingHom τ f) : ℝ) = w.v (eval b f)) (hrep : ∀ x ∈ w.R, HasFractionRepresentation w b x)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfTubePoint.toFractionRing (x : w.R) : FractionRing O :=
  algebraMap O (FractionRing O) (tiltRingHom τ (hrep x x.2).choose) /
    algebraMap O (FractionRing O) (tiltRingHom τ (hrep x x.2).choose_spec.choose)

include hτ in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfTubePoint.toFractionRing_eq_of_eq_eval_div (x : w.R) {f g : MvPolynomial (Fin N) kb} (hg : w.v (eval b g) ≠ 0)
    (hx : (x : Kb) = eval b f / eval b g) :
    toFractionRing w b τ hrep x = algebraMap O (FractionRing O) (tiltRingHom τ f) / algebraMap O (FractionRing O) (tiltRingHom τ g) := by
  have hs := (hrep x x.2).choose_spec.choose_spec
  exact tiltRingHom_div_eq_of_eval_div_eq V w hτ hs.1 hg (hs.2.symm.trans hx)
end

section
variable [IsDomain O] (V : PerfectCompleteValuation p O) (w : LocalSeminorm kb Kb) {N : ℕ} (b : Fin N → Kb) (τ : MvPolynomial (Fin N) kb →+* O)
  (hτ : ∀ f, (V.v (tiltRingHom τ f) : ℝ) = w.v (eval b f)) (hrep : ∀ x ∈ w.R, HasFractionRepresentation w b x)
  (hb : ∀ i, b i ∈ w.R)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfTubePoint.toFun_eval_one_ne_zero : w.v (eval b (1 : MvPolynomial (Fin N) kb)) ≠ 0 := by
  rw [map_one, w.one]; exact one_ne_zero

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfTubePoint.toFractionRingHom : w.R →+* FractionRing O where
  toFun := toFractionRing w b τ hrep
  map_one' := by
    rw [toFractionRing_eq_of_eq_eval_div V w b τ hτ hrep 1 (f := 1) (toFun_eval_one_ne_zero w b) (by simp)]
    simp
  map_zero' := by
    rw [toFractionRing_eq_of_eq_eval_div V w b τ hτ hrep 0 (f := 0) (toFun_eval_one_ne_zero w b) (by simp)]
    simp
  map_mul' x y := by
    obtain ⟨f, g, hg, hx⟩ := hrep x x.2
    obtain ⟨f', g', hg', hy⟩ := hrep y y.2
    have hgg : w.v (eval b (g * g')) ≠ 0 := by rw [toFun_eval_mul w hb]; exact mul_ne_zero hg hg'
    rw [toFractionRing_eq_of_eq_eval_div V w b τ hτ hrep x hg hx, toFractionRing_eq_of_eq_eval_div V w b τ hτ hrep y hg' hy,
      toFractionRing_eq_of_eq_eval_div V w b τ hτ hrep (x * y) (f := f * f') hgg
        (by rw [Subalgebra.coe_mul, hx, hy, div_mul_div_comm, map_mul, map_mul])]
    rw [div_mul_div_comm, map_mul, map_mul, map_mul, map_mul]
  map_add' x y := by
    obtain ⟨f, g, hg, hx⟩ := hrep x x.2
    obtain ⟨f', g', hg', hy⟩ := hrep y y.2
    have hgg : w.v (eval b (g * g')) ≠ 0 := by rw [toFun_eval_mul w hb]; exact mul_ne_zero hg hg'
    rw [toFractionRing_eq_of_eq_eval_div V w b τ hτ hrep x hg hx, toFractionRing_eq_of_eq_eval_div V w b τ hτ hrep y hg' hy,
      toFractionRing_eq_of_eq_eval_div V w b τ hτ hrep (x + y) (f := f * g' + f' * g) hgg
        (by rw [Subalgebra.coe_add, hx, hy, div_add_div _ _ (eval_ne_zero_of_toFun_ne_zero w hg) (eval_ne_zero_of_toFun_ne_zero w hg')]
            simp only [map_add, map_mul]; ring)]
    rw [div_add_div _ _ (algebraMap_fractionRing_ne_zero (tiltRingHom_ne_zero_of_toFun_eval_ne_zero V w hτ hg)) (algebraMap_fractionRing_ne_zero (tiltRingHom_ne_zero_of_toFun_eval_ne_zero V w hτ hg'))]
    simp only [map_add, map_mul]
    ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfTubePoint.toFractionRingHom_apply (x : w.R) : toFractionRingHom V w b τ hτ hrep hb x = toFractionRing w b τ hrep x := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfTubePoint.toFractionRingHom_eq_zero_iff (x : w.R) : toFractionRingHom V w b τ hτ hrep hb x = 0 ↔ ¬ IsUnitIn w.R (x : Kb) := by
  obtain ⟨f, g, hg, hx⟩ := hrep x x.2
  rw [toFractionRingHom_apply, toFractionRing_eq_of_eq_eval_div V w b τ hτ hrep x hg hx, ← w.supp x x.2, toFun_eq_div_of_eq_eval_div w hb x.2 hg hx,
    div_eq_zero_iff, div_eq_zero_iff, or_iff_left (algebraMap_fractionRing_ne_zero (tiltRingHom_ne_zero_of_toFun_eval_ne_zero V w hτ hg)), or_iff_left hg,
    map_eq_zero_iff _ (IsFractionRing.injective O (FractionRing O)), ← hτ]
  constructor
  · intro h; rw [h, V.v.map_zero, NNReal.coe_zero]
  · intro h; exact V.eq_zero _ (by exact_mod_cast h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfTubePoint.fractionNorm_toFractionRingHom (x : w.R) : (fractionNorm V (toFractionRingHom V w b τ hτ hrep hb x) : ℝ) = w.v x := by
  obtain ⟨f, g, hg, hx⟩ := hrep x x.2
  rw [toFractionRingHom_apply, toFractionRing_eq_of_eq_eval_div V w b τ hτ hrep x hg hx, fractionNorm_div V _ _ (tiltRingHom_ne_zero_of_toFun_eval_ne_zero V w hτ hg), NNReal.coe_div,
    hτ, hτ, toFun_eq_div_of_eq_eval_div w hb x.2 hg hx]
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfTubePoint

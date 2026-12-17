import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuotientOfEvaluations
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb] [CharP Kb p]

noncomputable def evalZModInRing {N : ℕ} (τ : Fin N → O) : MvPolynomial (Fin N) (ZMod p) →+* O :=
  MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl p) O) τ

theorem evalZModInRing_ne_zero (V : PerfectCompleteValuation p O) (w : LocalSeminorm kb Kb) {N : ℕ} {b : Fin N → Kb} {τ : Fin N → O}
    (hτ : ∀ f, (V.v (evalZModInRing τ f) : ℝ) = w.v (evalZMod (p := p) b f)) {g : MvPolynomial (Fin N) (ZMod p)}
    (hg : w.v (evalZMod (p := p) b g) ≠ 0) : evalZModInRing τ g ≠ 0 := by
  intro h
  apply hg
  rw [← hτ, h, V.v.map_zero, NNReal.coe_zero]

theorem algebraMap_fractionRing_ne_zero [IsDomain O] {x : O} (hx : x ≠ 0) : algebraMap O (FractionRing O) x ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective O (FractionRing O))).2 hx

theorem div_evalZModInRing_eq_of_div_evalZMod_eq [IsDomain O] (V : PerfectCompleteValuation p O) (w : LocalSeminorm kb Kb) {N : ℕ} {b : Fin N → Kb} {τ : Fin N → O}
    (hτ : ∀ f, (V.v (evalZModInRing τ f) : ℝ) = w.v (evalZMod (p := p) b f)) {f g f' g' : MvPolynomial (Fin N) (ZMod p)}
    (hg : w.v (evalZMod (p := p) b g) ≠ 0) (hg' : w.v (evalZMod (p := p) b g') ≠ 0)
    (h : evalZMod (p := p) b f / evalZMod (p := p) b g = evalZMod (p := p) b f' / evalZMod (p := p) b g') :
    algebraMap O (FractionRing O) (evalZModInRing τ f) / algebraMap O (FractionRing O) (evalZModInRing τ g)
      = algebraMap O (FractionRing O) (evalZModInRing τ f') / algebraMap O (FractionRing O) (evalZModInRing τ g') := by
  rw [div_eq_div_iff (evalZMod_ne_zero_of_toFun_ne_zero w hg) (evalZMod_ne_zero_of_toFun_ne_zero w hg')] at h
  have h0 : evalZMod (p := p) b (f * g' - f' * g) = 0 := by
    rw [map_sub, map_mul, map_mul, h]; ring
  have h1 : evalZModInRing τ (f * g' - f' * g) = 0 := by
    apply V.eq_zero
    have h2 := hτ (f * g' - f' * g)
    rw [h0, toFun_zero] at h2
    exact_mod_cast h2
  rw [map_sub, map_mul, map_mul, sub_eq_zero] at h1
  rw [div_eq_div_iff (algebraMap_fractionRing_ne_zero (evalZModInRing_ne_zero V w hτ hg)) (algebraMap_fractionRing_ne_zero (evalZModInRing_ne_zero V w hτ hg'))]
  have h3 := congrArg (algebraMap O (FractionRing O)) h1
  rw [map_mul, map_mul] at h3
  exact h3

section
variable [IsDomain O] (V : PerfectCompleteValuation p O) (w : LocalSeminorm kb Kb) {N : ℕ} (b : Fin N → Kb) (τ : Fin N → O)
  (hτ : ∀ f, (V.v (evalZModInRing τ f) : ℝ) = w.v (evalZMod (p := p) b f)) (hrep : ∀ x ∈ w.R, IsQuotientOfEvals (p := p) w b x)

noncomputable def evalFraction (x : w.R) : FractionRing O :=
  algebraMap O (FractionRing O) (evalZModInRing τ (hrep x x.2).choose) /
    algebraMap O (FractionRing O) (evalZModInRing τ (hrep x x.2).choose_spec.choose)

include hτ in
theorem evalFraction_eq (x : w.R) {f g : MvPolynomial (Fin N) (ZMod p)} (hg : w.v (evalZMod (p := p) b g) ≠ 0)
    (hx : (x : Kb) = evalZMod (p := p) b f / evalZMod (p := p) b g) :
    evalFraction w b τ hrep x = algebraMap O (FractionRing O) (evalZModInRing τ f) / algebraMap O (FractionRing O) (evalZModInRing τ g) := by
  have hs := (hrep x x.2).choose_spec.choose_spec
  exact div_evalZModInRing_eq_of_div_evalZMod_eq V w hτ hs.1 hg (hs.2.symm.trans hx)
end

section
variable [IsDomain O] (V : PerfectCompleteValuation p O) (w : LocalSeminorm kb Kb) {N : ℕ} (b : Fin N → Kb) (τ : Fin N → O)
  (hτ : ∀ f, (V.v (evalZModInRing τ f) : ℝ) = w.v (evalZMod (p := p) b f)) (hrep : ∀ x ∈ w.R, IsQuotientOfEvals (p := p) w b x)
  (hb : ∀ i, b i ∈ w.R)

theorem toFun_evalZMod_one_ne_zero : w.v (evalZMod (p := p) b (1 : MvPolynomial (Fin N) (ZMod p))) ≠ 0 := by
  rw [map_one, w.one]; exact one_ne_zero

noncomputable def evalFractionHom : w.R →+* FractionRing O where
  toFun := evalFraction w b τ hrep
  map_one' := by
    rw [evalFraction_eq V w b τ hτ hrep 1 (f := 1) (toFun_evalZMod_one_ne_zero w b) (by simp)]
    simp
  map_zero' := by
    rw [evalFraction_eq V w b τ hτ hrep 0 (f := 0) (toFun_evalZMod_one_ne_zero w b) (by simp)]
    simp
  map_mul' x y := by
    obtain ⟨f, g, hg, hx⟩ := hrep x x.2
    obtain ⟨f', g', hg', hy⟩ := hrep y y.2
    have hgg : w.v (evalZMod (p := p) b (g * g')) ≠ 0 := by rw [toFun_evalZMod_mul w hb]; exact mul_ne_zero hg hg'
    rw [evalFraction_eq V w b τ hτ hrep x hg hx, evalFraction_eq V w b τ hτ hrep y hg' hy,
      evalFraction_eq V w b τ hτ hrep (x * y) (f := f * f') hgg
        (by rw [Subalgebra.coe_mul, hx, hy, div_mul_div_comm, map_mul, map_mul])]
    rw [div_mul_div_comm, map_mul, map_mul, map_mul, map_mul]
  map_add' x y := by
    obtain ⟨f, g, hg, hx⟩ := hrep x x.2
    obtain ⟨f', g', hg', hy⟩ := hrep y y.2
    have hgg : w.v (evalZMod (p := p) b (g * g')) ≠ 0 := by rw [toFun_evalZMod_mul w hb]; exact mul_ne_zero hg hg'
    rw [evalFraction_eq V w b τ hτ hrep x hg hx, evalFraction_eq V w b τ hτ hrep y hg' hy,
      evalFraction_eq V w b τ hτ hrep (x + y) (f := f * g' + f' * g) hgg
        (by rw [Subalgebra.coe_add, hx, hy, div_add_div _ _ (evalZMod_ne_zero_of_toFun_ne_zero w hg) (evalZMod_ne_zero_of_toFun_ne_zero w hg')]
            simp only [map_add, map_mul]; ring)]
    rw [div_add_div _ _ (algebraMap_fractionRing_ne_zero (evalZModInRing_ne_zero V w hτ hg)) (algebraMap_fractionRing_ne_zero (evalZModInRing_ne_zero V w hτ hg'))]
    simp only [map_add, map_mul]
    ring

theorem evalFractionHom_apply (x : w.R) : evalFractionHom V w b τ hτ hrep hb x = evalFraction w b τ hrep x := rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm

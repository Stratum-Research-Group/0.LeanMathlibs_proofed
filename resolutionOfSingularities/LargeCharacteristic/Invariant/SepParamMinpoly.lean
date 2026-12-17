import LargeCharacteristic.Invariant.SepParamFinDim
import LargeCharacteristic.Foundations.SeparablePoint

noncomputable section

namespace LargeCharacteristic

theorem sepMinpoly_exists {p : ℕ} [Fact p.Prime] {k C : Type*} [Field k] [CharP k p]
    [CommRing C] [IsDomain C] [CharP C p] (Φ : PowerSeries k →+* C) (hfin : Φ.Finite)
    (hinj : Function.Injective Φ) (ρ : LaurentSeries k →+* FractionRing C)
    (hρ : ∀ a, ρ (algebraMap (PowerSeries k) (LaurentSeries k) a) =
      algebraMap C (FractionRing C) (Φ a))
    (hadj : letI := ρ.toAlgebra
      IntermediateField.adjoin (LaurentSeries k) (Set.range fun x : FractionRing C => x ^ p) = ⊤)
    (x : C) :
    ∃ G : Polynomial (PowerSeries k), G.Monic ∧ (G.map Φ).eval x = 0 ∧
      (G.derivative.map Φ).eval x ≠ 0 := by
  classical
  let _ : Algebra (LaurentSeries k) (FractionRing C) := ρ.toAlgebra
  have hfd : FiniteDimensional (LaurentSeries k) (FractionRing C) :=
    sepCore_finiteDimensional Φ hfin ρ hρ
  have : CharP (LaurentSeries k) p :=
    charP_of_injective_algebraMap (algebraMap k (LaurentSeries k)).injective p
  have : CharP (FractionRing C) p :=
    charP_of_injective_algebraMap (IsFractionRing.injective C (FractionRing C)) p
  have hfg : (⊤ : IntermediateField (LaurentSeries k) (FractionRing C)).FG :=
    IntermediateField.fg_of_noetherian _
  obtain ⟨-, hsep⟩ := finite_isSeparable_of_adjoin_pow_eq_top (p := p) hfg hadj
  let ι := algebraMap C (FractionRing C)
  have hι : Function.Injective ι := IsFractionRing.injective C (FractionRing C)
  let _ : Algebra (PowerSeries k) (FractionRing C) := (ι.comp Φ).toAlgebra
  have hA : algebraMap (PowerSeries k) (FractionRing C) = ι.comp Φ := rfl
  have : IsScalarTower (PowerSeries k) (LaurentSeries k) (FractionRing C) :=
    IsScalarTower.of_algebraMap_eq fun a => (hρ a).symm
  have hev : ∀ P : Polynomial (PowerSeries k),
      ι ((P.map Φ).eval x) = Polynomial.aeval (ι x) P := by
    intro P
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, Polynomial.aeval_def, hA]
  have hint : IsIntegral (PowerSeries k) (ι x) := by
    obtain ⟨P, hPm, hP⟩ := hfin.to_isIntegral x
    refine ⟨P, hPm, ?_⟩
    rw [hA, ← Polynomial.hom_eval₂, hP, map_zero]
  have hmin := minpoly.isIntegrallyClosed_eq_field_fractions' (LaurentSeries k) hint
  refine ⟨minpoly (PowerSeries k) (ι x), minpoly.monic hint, ?_, ?_⟩
  · apply hι
    rw [hev, minpoly.aeval, map_zero]
  · intro h
    have h' := congrArg ι h
    rw [hev, map_zero] at h'
    have hs := (Algebra.IsSeparable.isSeparable (LaurentSeries k) (ι x)).aeval_derivative_ne_zero
      (minpoly.aeval (LaurentSeries k) (ι x))
    rw [hmin, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap] at hs
    exact hs h'

end LargeCharacteristic

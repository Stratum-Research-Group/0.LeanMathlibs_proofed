import Desingularization.LogResolution.IsometricExtensions.LinearIndependenceOverPolynomials
import Desingularization.LogResolution.IsometricExtensions.FiberSystem
import Mathlib.RingTheory.Unramified.Field
universe u
namespace Desingularization.LogResolution.FiberSystems.ReductionSpanFiltration

section
variable {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [Algebra k P] {m : ℕ}

noncomputable def toFractionRingHom (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) :
    L →+* FractionRing (MvPowerSeries (Fin m) P) :=
  (algebraMap (MvPowerSeries (Fin m) P) (FractionRing (MvPowerSeries (Fin m) P))).comp Ψ.toRingHom

lemma toFractionRingHom_apply (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) (t : L) :
    toFractionRingHom Ψ t = algebraMap (MvPowerSeries (Fin m) P) (FractionRing (MvPowerSeries (Fin m) P)) (Ψ t) :=
  rfl

end

section
variable {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [Algebra k P] {m : ℕ}

lemma exists_eq_aeval_div_aeval_of_mem_adjoin {E : Type*} [Field E] [Algebra P E] (ξE : Fin m → E) (w : E)
    (hw : w ∈ IntermediateField.adjoin P (Set.range ξE)) :
    ∃ A D : MvPolynomial (Fin m) P, MvPolynomial.aeval ξE D ≠ 0 ∧
      w = MvPolynomial.aeval ξE A / MvPolynomial.aeval ξE D := by
  obtain ⟨a, ha, d, hd, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hw
  rw [Algebra.adjoin_range_eq_range_aeval] at ha hd
  obtain ⟨A, rfl⟩ := ha
  obtain ⟨D, rfl⟩ := hd
  by_cases h0 : MvPolynomial.aeval ξE D = 0
  · exact ⟨0, 1, by simp, by simp [h0]⟩
  · exact ⟨A, D, h0, rfl⟩

end

end Desingularization.LogResolution.FiberSystems.ReductionSpanFiltration

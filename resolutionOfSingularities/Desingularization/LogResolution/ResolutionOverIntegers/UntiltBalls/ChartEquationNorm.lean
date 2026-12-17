import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace ChartEquationNorm

theorem untiltNorm_eq_of_span_eq (V : PerfectCompleteValuation p O) {ξ ξ' : WittVector p O}
    (hs : Ideal.span {ξ} = Ideal.span {ξ'}) (x : WittVector p O) :
    untiltNorm V ξ x = untiltNorm V ξ' x := by
  unfold untiltNorm
  congr 2
  ext c
  simp only [Set.mem_ofPred_eq]
  rw [Ideal.span_insert, Ideal.span_insert, hs]

theorem untiltNorm_eq_of_sub_mem_span (V : PerfectCompleteValuation p O) {ξ x y : WittVector p O}
    (hxy : x - y ∈ Ideal.span {ξ}) :
    untiltNorm V ξ x = untiltNorm V ξ y := by
  unfold untiltNorm
  congr 2
  ext c
  simp only [Set.mem_ofPred_eq]
  have hle : Ideal.span {ξ} ≤
      Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) :=
    Ideal.span_mono (by simp)
  have h := hle hxy
  constructor
  · intro hx
    have := Ideal.sub_mem _ hx h
    simpa using this
  · intro hy
    have := Ideal.add_mem _ hy h
    simpa using this

noncomputable def constantCoeffAlgHom (n : ℕ) :
    MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O :=
  { (MvPowerSeries.constantCoeff :
      MvPowerSeries (Fin n) (WittVector p O) →+* WittVector p O) with
    commutes' := fun a => by simp [← MvPowerSeries.c_eq_algebraMap] }

theorem constantCoeffAlgHom_apply (n : ℕ) (f : MvPowerSeries (Fin n) (WittVector p O)) :
    constantCoeffAlgHom n f = MvPowerSeries.constantCoeff f := rfl

theorem isOpenUnitBallPoint_constantCoeffAlgHom (V : PerfectCompleteValuation p O) (n : ℕ) :
    IsOpenUnitBallPoint V (0 : Fin n → O) (constantCoeffAlgHom n) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · simp
  · rw [constantCoeffAlgHom_apply]; simp

end ChartEquationNorm

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

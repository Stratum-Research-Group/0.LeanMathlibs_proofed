import Desingularization.LogResolution.ContractionFlows.ArtinSchreierTower
import Desingularization.LogResolution.ContractionFlows.TaylorShiftSubstitution
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ArtinSchreierFlows.PowerVariableSubstitution Desingularization.LogResolution.ArtinSchreierFlows Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma charP_mvPowerSeries {Q : Type u} [Field Q] (p : ℕ) [CharP Q p] (σ : Type) : CharP (MvPowerSeries σ Q) p :=
  charP_of_injective_algebraMap (algebraMap Q (MvPowerSeries σ Q)).injective p

lemma mvTaylorShiftSubConst_artinSchreierSubst {p : ℕ} [Fact p.Prime] [CharP P p] {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) (a : Fin j) {π : P}
    (hπ : ‖π‖ ≤ 1) (n : Fin j) : mvTaylorShiftSubConst x (artinSchreierSubst p a π n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = artinSchreierSubst p a π n := by
  haveI := charP_mvPowerSeries (Q := P) p (Fin j)
  unfold artinSchreierSubst
  split_ifs with h
  · have hc : ‖π ^ (p - 1)‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hπ
    have hXp : CoeffNormLeOne (X n ^ p : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := coeffNormLeOne_pow (coeffNormLeOne_X n) p
    have hcX : CoeffNormLeOne (C (π ^ (p - 1)) * X n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := coeffNormLeOne_mul (coeffNormLeOne_C hc) (coeffNormLeOne_X n)
    obtain ⟨-, -, e3, -, -⟩ := comp_translateSubst_mul_add_sub_pow_C hx hXp hcX 0 p
    obtain ⟨e1, -, -, -, e5⟩ := comp_translateSubst_mul_add_sub_pow_C hx (coeffNormLeOne_C hc) (coeffNormLeOne_X n) (π ^ (p - 1)) p
    obtain ⟨-, -, -, e4, -⟩ := comp_translateSubst_mul_add_sub_pow_C hx (coeffNormLeOne_X n) (coeffNormLeOne_X n) 0 p
    have E : Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) (X n ^ p - C (π ^ (p - 1)) * X n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) =
        (X n ^ p - C (π ^ (p - 1)) * X n) + C (x n ^ p - π ^ (p - 1) * x n) := by
      rw [e3, e4, e1, e5, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]
      simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst]
      rw [add_pow_char, ← map_pow, map_sub, map_mul]
      ring
    rw [mvTaylorShiftSubConst, ← constantCoeff_comp_translateSubst hx (hasBoundedCoeffs_of_coeffNormLeOne (coeffNormLeOne_sub hXp hcX)), E, map_add]
    have : constantCoeff (X n ^ p - C (π ^ (p - 1)) * X n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := by
      simp [(Fact.out : p.Prime).pos.ne']
    rw [this, zero_add, constantCoeff_C, add_sub_cancel_right]
  · exact (mvTaylorShiftSubConst_X hx n).1

lemma isArtinSchreierUniversal_sub_constantCoeff {p : ℕ} [Fact p.Prime] [CharP P p] {π : P} {H e y : PowerSeries P} (h : IsArtinSchreierUniversal p π H e y) :
    IsArtinSchreierUniversal p π (H - PowerSeries.C (PowerSeries.constantCoeff H)) e (y - PowerSeries.C (PowerSeries.constantCoeff y)) := by
  obtain ⟨he0, heI, heu, he1, hyI, hyeq, hU⟩ := h
  haveI := charP_mvPowerSeries (Q := P) p Unit
  set y0 := PowerSeries.constantCoeff y
  set H0 := PowerSeries.constantCoeff H
  have hy0 : ‖y0‖ ≤ 1 := by
    have := hyI 0
    rwa [coeff_zero_eq_constantCoeff_apply] at this
  have hc0 : y0 ^ p - π ^ (p - 1) * y0 = H0 := by
    have := congrArg PowerSeries.constantCoeff hyeq
    rw [constantCoeff_subst he0] at this
    simpa using this
  have hsub : PowerSeries.subst e (H - PowerSeries.C H0) = PowerSeries.subst e H - PowerSeries.C H0 := by
    rw [PowerSeries.subst_sub (PowerSeries.HasSubst.of_constantCoeff_zero he0), PowerSeries.subst_C]
    rfl
  refine ⟨he0, heI, heu, he1, coeffNormLeOne_sub hyI (coeffNormLeOne_C hy0), ?_, ?_⟩
  · rw [hsub, ← hyeq, sub_pow_char, ← map_pow, ← hc0, map_sub, map_mul, map_pow]
    ring
  intro Q _ _ i hi σ _ x f hx hx0 hf hf0 hxf
  haveI : CharP Q p := charP_of_injective_ringHom i.injective p
  haveI := charP_mvPowerSeries (Q := Q) p σ
  have hiy0 : ‖i y0‖ ≤ 1 := by
    rw [hi]
    exact hy0
  have hx0' : constantCoeff x = 0 := by
    rw [hx0]
    simp [y0]
  obtain ⟨θ, hθI, hθ0, hθe, hθy⟩ := hU Q i hi σ (x + C (i y0)) f (coeffNormLeOne_add hx (coeffNormLeOne_C hiy0))
    (by rw [map_add, hx0', constantCoeff_C, zero_add]) hf hf0 (by
      rw [add_pow_char, ← map_pow]
      have h2 : PowerSeries.subst f (PowerSeries.map i H) =
          PowerSeries.subst f (PowerSeries.map i (H - PowerSeries.C H0)) + C (i H0) := by
        rw [map_sub, PowerSeries.map_C, PowerSeries.subst_sub (PowerSeries.HasSubst.of_constantCoeff_zero hf0),
          PowerSeries.subst_C]
        simp
      rw [h2, ← hxf, ← hc0]
      simp only [map_pow, map_mul, map_sub]
      ring)
  refine ⟨θ, hθI, hθ0, hθe, ?_⟩
  rw [map_sub, PowerSeries.map_C, PowerSeries.subst_sub (PowerSeries.HasSubst.of_constantCoeff_zero hθ0),
    PowerSeries.subst_C, hθy]
  simp

def IsUniversalLeaf (F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (U u : Fin j → PowerSeries P) (A : PowerSeries P) : Prop :=
  (∀ m, CoeffNormLeOne (u m) ∧ PowerSeries.constantCoeff (u m) = 0) ∧ CoeffNormLeOne A ∧ PowerSeries.constantCoeff A = 0 ∧
  ∀ S₀ : P, ‖S₀‖ < 1 → IsUniversalLeafDisc (fun m => mvTaylorShiftSubConst (fun l => evalViaTaylorShift S₀ (u l)) (F m)) (fun m => taylorShiftSubConst (evalViaTaylorShift S₀ A) (U m))
    (fun m => taylorShiftSubConst S₀ (u m)) (taylorShiftSubConst S₀ A)

end
end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels

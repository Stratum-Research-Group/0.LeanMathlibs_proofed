import Desingularization.SemistableReduction.PthRootSeries.ArtinSchreierTower
import Desingularization.SemistableReduction.PthRootSeries.TaylorSubValueOfSubst
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.ArtinSchreierLeafTower
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.ArtinSchreierDiscs.PowerVariableSubstitution Desingularization.SemistableReduction.ArtinSchreierDiscs Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma charP_mvPowerSeries {Q : Type u} [Field Q] (p : ℕ) [CharP Q p] (σ : Type) : CharP (MvPowerSeries σ Q) p :=
  charP_of_injective_algebraMap (algebraMap Q (MvPowerSeries σ Q)).injective p

lemma mvTaylorSubValue_artinSchreierSubst {p : ℕ} [Fact p.Prime] [CharP P p] {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) (a : Fin j) {π : P}
    (hπ : ‖π‖ ≤ 1) (n : Fin j) : mvTaylorSubValue x (artinSchreierSubst p a π n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = artinSchreierSubst p a π n := by
  haveI := charP_mvPowerSeries (Q := P) p (Fin j)
  unfold artinSchreierSubst
  split_ifs with h
  · have hc : ‖π ^ (p - 1)‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hπ
    have hXp : CoeffsNormLeOne (X n ^ p : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := coeffsNormLeOne_pow (coeffsNormLeOne_X n) p
    have hcX : CoeffsNormLeOne (C (π ^ (p - 1)) * X n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := coeffsNormLeOne_mul (coeffsNormLeOne_C hc) (coeffsNormLeOne_X n)
    obtain ⟨-, -, e3, -, -⟩ := comp_translate_map_ring_ops hx hXp hcX 0 p
    obtain ⟨e1, -, -, -, e5⟩ := comp_translate_map_ring_ops hx (coeffsNormLeOne_C hc) (coeffsNormLeOne_X n) (π ^ (p - 1)) p
    obtain ⟨-, -, -, e4, -⟩ := comp_translate_map_ring_ops hx (coeffsNormLeOne_X n) (coeffsNormLeOne_X n) 0 p
    have E : Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) (X n ^ p - C (π ^ (p - 1)) * X n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) =
        (X n ^ p - C (π ^ (p - 1)) * X n) + C (x n ^ p - π ^ (p - 1) * x n) := by
      rw [e3, e4, e1, e5, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]
      simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst]
      rw [add_pow_char, ← map_pow, map_sub, map_mul]
      ring
    rw [mvTaylorSubValue, ← constantCoeff_comp_translate hx (isBdd_of_coeffsNormLeOne (coeffsNormLeOne_sub hXp hcX)), E, map_add]
    have : constantCoeff (X n ^ p - C (π ^ (p - 1)) * X n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := by
      simp [(Fact.out : p.Prime).pos.ne']
    rw [this, zero_add, constantCoeff_C, add_sub_cancel_right]
  · exact (mvTaylorSubValue_X_and_evalAt_X hx n).1

lemma isUniversalArtinSchreierSolution_sub_constantCoeff {p : ℕ} [Fact p.Prime] [CharP P p] {π : P} {H e y : PowerSeries P} (h : IsUniversalArtinSchreierSolution p π H e y) :
    IsUniversalArtinSchreierSolution p π (H - PowerSeries.C (PowerSeries.constantCoeff H)) e (y - PowerSeries.C (PowerSeries.constantCoeff y)) := by
  obtain ⟨he0, heI, heu, he1, hyI, hyeq, hU⟩ := h
  haveI := charP_mvPowerSeries (Q := P) p Unit
  set y0 := PowerSeries.constantCoeff y
  set H0 := PowerSeries.constantCoeff H
  have hy0 : ‖y0‖ ≤ 1 := by
    have := hyI 0
    rwa [coeff_zero_eq_constantCoeff_apply] at this
  have hc0 : y0 ^ p - π ^ (p - 1) * y0 = H0 := by
    have := congrArg PowerSeries.constantCoeff hyeq
    rw [powerSeries_constantCoeff_subst he0] at this
    simpa using this
  have hsub : PowerSeries.subst e (H - PowerSeries.C H0) = PowerSeries.subst e H - PowerSeries.C H0 := by
    rw [PowerSeries.subst_sub (PowerSeries.HasSubst.of_constantCoeff_zero he0), PowerSeries.subst_C]
    rfl
  refine ⟨he0, heI, heu, he1, coeffsNormLeOne_sub hyI (coeffsNormLeOne_C hy0), ?_, ?_⟩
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
  obtain ⟨θ, hθI, hθ0, hθe, hθy⟩ := hU Q i hi σ (x + C (i y0)) f (coeffsNormLeOne_add hx (coeffsNormLeOne_C hiy0))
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

def IsUniversalLeafOnDisc (F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (U u : Fin j → PowerSeries P) (A : PowerSeries P) : Prop :=
  (∀ m, CoeffsNormLeOne (u m) ∧ PowerSeries.constantCoeff (u m) = 0) ∧ CoeffsNormLeOne A ∧ PowerSeries.constantCoeff A = 0 ∧
  ∀ S₀ : P, ‖S₀‖ < 1 → IsLeafDisc (fun m => mvTaylorSubValue (fun l => valueAt S₀ (u l)) (F m)) (fun m => taylorSubValue (valueAt S₀ A) (U m))
    (fun m => taylorSubValue S₀ (u m)) (taylorSubValue S₀ A)

end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.ArtinSchreierLeafTower

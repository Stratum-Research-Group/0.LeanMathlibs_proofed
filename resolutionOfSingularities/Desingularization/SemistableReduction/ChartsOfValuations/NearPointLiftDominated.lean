import Desingularization.SemistableReduction.ChartsOfValuations.ProductCharts
import Desingularization.SemistableReduction.ChartsOfValuations.MonomialDomination
open Polynomial Desingularization.SemistableReduction.LocalMonomialization
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts.ChartPolynomialRoot

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

theorem exists_isDominatedBy_isMonomial_of_mem (hE : HasLocalMonomialization w K) (C : MonomialChart w K) {g h' : Ω} (hg : g ∈ C.R) (hh : h' ∈ C.R)
    (hg0 : g ≠ 0) (hh0 : h' ≠ 0) : ∃ C' : MonomialChart w K, C.IsDominatedBy C' ∧ C'.IsMonomial g ∧ C'.IsMonomial h' := by
  classical
  obtain ⟨B, hB, hRB⟩ := C.exists_isAffineModel_localRing_eq
  obtain ⟨C', hC'B, hC'S⟩ := hE B hB (insert g (insert h' (Finset.univ.image C.x))) (by
    intro ψ hψ
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hψ
    rcases hψ with rfl | rfl | ⟨i, rfl⟩
    · exact ⟨C.mem_field_of_mem_localRing hg, hg0⟩
    · exact ⟨C.mem_field_of_mem_localRing hh, hh0⟩
    · exact ⟨C.mem_field_of_mem_localRing (C.x_mem i).1, C.monomialCoordinates_ne_zero i⟩)
  have hle : C.R ≤ C'.R := by
    rw [hRB, ← C'.localizationAtCenterSubalgebra_localRing]
    exact localizationAtCenterSubalgebra_mono hC'B.1
  refine ⟨C', ⟨hC'B.mono (by rw [hRB]; exact le_localizationAtCenterSubalgebra B) hle, fun i => (hC'S _ (by simp)).1⟩,
    (hC'S g (by simp)).1, (hC'S h' (by simp)).1⟩

variable {F : Type u} [Field F] [Algebra k F] [IsAlgClosed F] (v : Valuation F ℝ≥0)

theorem exists_valuation_sub_le_of_isDominatedBy (hB : Desingularization.SemistableReduction.LocalMonomialization.ChartPointLifting k Ω w) (hL : LipschitzOfNear k Ω w) (hJ : LogJacobianExistsUniqueMul k Ω w)
    (C C' : MonomialChart w K) (hLE : C.IsDominatedBy C') (hK : C.R ≤ K.toSubalgebra) (P : K →ₐ[k] F)
    (Q : C.R →ₐ[k] F) (δ : ℝ≥0) (hPw : ∀ f : K, v (P f) = w f)
    (hN : IsNear v C (P.comp (Subalgebra.inclusion hK)) Q δ) (hδ : δ < C.infLogJacobianValuation ^ 2) :
    ∃ J : Ω, C.infLogJacobianValuation ≤ w J ∧ w J ≤ 1 ∧ 0 < w J ∧ ∀ g : C.R, C'.IsMonomial g →
      v (Q g - P ⟨g, hK g.2⟩) ≤ δ / w J * v (P ⟨g, hK g.2⟩) := by
  obtain ⟨⟨J, hJL⟩, hJall⟩ := hJ K C C' hLE
  obtain ⟨-, hJR, -⟩ := hJall J hJL
  have hJe : C.infLogJacobianValuation ≤ w J := csInf_le (OrderBot.bddBelow _) ⟨C', J, hLE, hJL, rfl⟩
  have he0 : 0 < C.infLogJacobianValuation := by
    rcases eq_or_lt_of_le (zero_le (a := C.infLogJacobianValuation)) with h0 | h0
    · rw [← h0] at hδ
      simp at hδ
    · exact h0
  have hJ0 : 0 < w J := lt_of_lt_of_le he0 hJe
  have hJ1 : w J ≤ 1 := C'.valuation_le_one hJR
  have hK' : C'.R ≤ K.toSubalgebra := fun f hf => C'.mem_field_of_mem_localRing hf
  let P' : C'.R →ₐ[k] F := P.comp (Subalgebra.inclusion hK')
  have hP'w : ∀ f : C'.R, v (P' f) = w f := fun f => hPw _
  have hcent : ∀ f : C'.R, v (P' f) ≤ 1 ∧ (w f < 1 → v (P' f) < 1) := fun f => by
    rw [hP'w]
    exact ⟨C'.valuation_le_one f.2, id⟩
  have hδJ2 : δ < w J ^ 2 := lt_of_lt_of_le hδ (pow_le_pow_left₀ (zero_le (a := _)) hJe 2)
  have hδJ : δ < v (P' ⟨J, hJR⟩) ^ 2 := by
    rw [hP'w]
    exact hδJ2
  obtain ⟨Q', hQ'e, hQ'n, hQ'b⟩ := hB K C C' hLE.localRing_le hLE ⟨J, hJR⟩ hJL F v P' Q δ hcent
    (fun i f hf h0 => by
      have := hP'w f
      rw [h0, map_zero, hf, eq_comm, Valuation.zero_iff] at this
      exact C'.monomialCoordinates_ne_zero i this)
    (fun f => hN.1 f) (fun i f n hf hn => hN.2 i f n hf hn) hδJ
  have hδ' : δ / w J ≤ 1 := by
    rw [div_le_one₀ hJ0]
    refine le_trans hδJ2.le ?_
    calc w J ^ 2 ≤ w J ^ 1 := pow_le_pow_of_le_one (zero_le (a := _)) hJ1 (by norm_num)
      _ = w J := pow_one _
  have hN' : IsNear v C' P' Q' (δ / w J) := ⟨hQ'n, fun i f n hf hn => by
    have := hQ'b i f n hf hn
    rw [hP'w ⟨J, hJR⟩] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ hJ0]
    exact this⟩
  have hlip := (hL K C' F v P' Q' (δ / w J) hcent hN' hδ').2
  refine ⟨J, hJe, hJ1, hJ0, fun g hg => ?_⟩
  have := hlip ⟨g, hLE.localRing_le g.2⟩ hg
  rw [hQ'e g] at this
  exact this

end Desingularization.SemistableReduction.Charts.ChartPolynomialRoot

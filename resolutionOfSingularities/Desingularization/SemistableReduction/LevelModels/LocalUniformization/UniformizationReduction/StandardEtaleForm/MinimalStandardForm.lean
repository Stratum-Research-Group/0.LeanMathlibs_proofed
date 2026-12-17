import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.StandardEtaleForm.StandardEtalePresentation
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.LocalizationAtCenter
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.ChartDescent

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

theorem isIntegrallyClosed_coordSubalgebra {S : ValuationChart w K} (hN : IsCoordSubalgebraIntegrallyClosed S) : IsIntegrallyClosed (coordSubalgebra S) := by
  rw [isIntegrallyClosed_iff (FractionRing (coordSubalgebra S))]
  intro x hx
  let g : coordSubalgebra S →ₐ[coordSubalgebra S] Ω := Algebra.ofId _ _
  have hg : Function.Injective g := Subtype.val_injective
  let ι : FractionRing (coordSubalgebra S) →ₐ[coordSubalgebra S] Ω := IsFractionRing.liftAlgHom hg
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := coordSubalgebra S) x
  have hb0 : (b : Ω) ≠ 0 := fun h => nonZeroDivisors.ne_zero hb (Subtype.ext h)
  have hι : ∀ c : coordSubalgebra S, ι (algebraMap (coordSubalgebra S) (FractionRing (coordSubalgebra S)) c) = c :=
    fun c => ι.commutes c
  have hιx : ι (algebraMap (coordSubalgebra S) (FractionRing (coordSubalgebra S)) a /
      algebraMap (coordSubalgebra S) (FractionRing (coordSubalgebra S)) b) = (a : Ω) / b := by
    rw [map_div₀, hι, hι]
  have hint : IsIntegral (coordSubalgebra S) ((a : Ω) / b) := hιx ▸ hx.map ι
  have hmem := hN a a.2 b b.2 hb0 hint
  refine ⟨⟨_, hmem⟩, ι.toRingHom.injective ?_⟩
  show ι _ = ι _
  rw [hι, hιx]

set_option maxHeartbeats 1600000 in
theorem hasMinimalStandardFormOfNormal (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) :
    HasMinimalStandardFormOfNormal k Ω w := by
  intro K S hN ⟨θ, G, hGm, hGc, hG0, hG1, hR⟩
  have := isIntegrallyClosed_coordSubalgebra hN
  let f : coordSubalgebra S →+* Ω := algebraMap (coordSubalgebra S) Ω
  have hlift : ∀ F : Polynomial Ω, (∀ i, F.coeff i ∈ coordSubalgebra S) → F ∈ lifts f := fun F hF =>
    (lifts_iff_coeff_lifts F).2 fun n => ⟨⟨_, hF n⟩, rfl⟩
  obtain ⟨GD, hGD, -, hGDm⟩ := lifts_and_natDegree_eq_and_monic (hlift G hGc) hGm
  have aev : ∀ P : Polynomial (coordSubalgebra S), aeval θ P = (P.map f).eval θ := fun P => by
    rw [aeval_def, eval_map]
  have hint : IsIntegral (coordSubalgebra S) θ := ⟨GD, hGDm, by rw [← eval_map, hGD]; exact hG0⟩
  have hdvd : ∀ P : Polynomial (coordSubalgebra S), aeval θ P = 0 → minpoly (coordSubalgebra S) θ ∣ P := fun P hP =>
    minpoly.isIntegrallyClosed_dvd hint hP
  obtain ⟨Q, hQ⟩ := hdvd GD (by rw [aev, hGD, hG0])
  set m := minpoly (coordSubalgebra S) θ
  obtain ⟨B, hB, hRB⟩ := S.aff
  have hRle : ∀ g ∈ S.R, w g ≤ 1 := by
    intro g hg
    have : g ∈ (S.R : Set Ω) := hg
    rw [hRB] at this
    obtain ⟨g', hg', h, -, h1, rfl⟩ := this
    rw [map_div₀, h1, div_one]
    exact hB.2.1 g' hg'
  have hDR : ∀ P : Polynomial (coordSubalgebra S), (P.map f).eval θ ∈ S.R := by
    intro P
    have h1 : (P.map f).eval θ ∈ coordSubalgebra S ⊔ Algebra.adjoin (groundValuationRing k w) {θ} := by
      rw [eval_map]
      exact eval₂_mem_of_coeff_mem _ _ _ (fun i => (le_sup_left : coordSubalgebra S ≤ _) (P.coeff i).2)
        ((le_sup_right : Algebra.adjoin (groundValuationRing k w) {θ} ≤ _) (Algebra.subset_adjoin rfl))
    have h2 : (P.map f).eval θ ∈ (S.R : Set Ω) := by
      rw [hR]
      exact le_localizationAtCenter (w := w) _ h1
    exact h2
  have hm0 : (m.map f).eval θ = 0 := by
    rw [← aev]
    exact minpoly.aeval _ _
  have hGfac : G = m.map f * Q.map f := by rw [← hGD, hQ, Polynomial.map_mul]
  have hder : (derivative G).eval θ = (derivative (m.map f)).eval θ * (Q.map f).eval θ := by
    rw [hGfac, derivative_mul, eval_add, eval_mul, eval_mul, hm0, zero_mul, add_zero]
  have hd1 : w ((derivative (m.map f)).eval θ) = 1 := by
    refine left_eq_one_of_mul_eq_one_of_le_one ?_ (hRle _ (hDR Q)) ?_
    · rw [derivative_map]
      exact hRle _ (hDR _)
    · rw [← map_mul, ← hder, hG1]
  refine ⟨θ, m.map f, ⟨(minpoly.monic hint).map f, fun i => by
    rw [coeff_map]; exact (m.coeff i).2, hm0, hd1, hR⟩, ?_⟩
  intro F hFc hF0
  obtain ⟨FD, hFD'⟩ := hlift F hFc
  have hFD : FD.map f = F := hFD'
  obtain ⟨Q', hQ'⟩ := hdvd FD (by rw [aev, hFD, hF0])
  exact ⟨Q'.map f, fun i => by rw [coeff_map]; exact (Q'.coeff i).2, by
    rw [← hFD, hQ', Polynomial.map_mul]⟩

end Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.LocalizationAtCenter

import Desingularization.LogResolution.ContractionFlows.ImageArc
import Desingularization.LogResolution.ContractionFlows.EvalTsumDifferenceBound
import Desingularization.LogResolution.ContractionFlows.OneVariableEvalCoeffBound
import Desingularization.LogResolution.ContractionFlows.StrictCoeffNormSubst
import Desingularization.CompleteValuedFields.PolydiscAutomorphism
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArcSubstitution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ArtinSchreierFlows Desingularization.NilpotentDerivations Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution

lemma evalTsum_zero {σ : Type} {Q : Type u} [NormedField Q] (f : MvPowerSeries σ Q) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (0 : σ → Q) f = constantCoeff f := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, tsum_eq_single 0]
  · simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_zero]
  · intro I hI
    obtain ⟨s, hs⟩ := Finsupp.ne_iff.1 hI
    have : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (0 : σ → Q) I = 0 := by
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod]
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hs) (by simp [zero_pow hs])
    rw [this, mul_zero]

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} {Z : FlowStartData W}
  {T : UltrametricSetting p (Z.E.i.comp η) n 1 (j + 1)} (hT : Z.IsCompatibleSetting T)
  {ψ : closedSubring T →+* PowerSeries Z.E.Q} {τ : Fin n → PowerSeries Z.E.Q}
  (hψ0 : ∀ y, PowerSeries.constantCoeff (ψ y) = y)
  (hτ : ∀ m, PowerSeries.constantCoeff (τ m) = 0)
include hψ0 hτ

lemma norm_coeff_endArc_le [Fact p.Prime] {c₂ : ℝ} (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ ≤ 1)
    (hτbd : ∀ m d, ‖PowerSeries.coeff d (τ m)‖ ≤ c₂) (l : Fin (j + 1)) (d : ℕ) :
    ‖PowerSeries.coeff d (endArc (Y := Y) (Z := Z) τ l)‖ ≤ c₂ := by
  have hZ : ConstantCoeffsZero (Sum.elim τ (Fin.elim0 : Fin 0 → PowerSeries Z.E.Q)) := by
    rintro (m | m); exacts [hτ m, m.elim0]
  have hG : ∀ s, WeightedCoeffBounded 1 ((Sum.elim τ (Fin.elim0 : Fin 0 → PowerSeries Z.E.Q)) s) c₂ := by
    rintro (m | m)
    · intro e; rw [one_pow, mul_one]; exact hτbd m e
    · exact m.elim0
  have hg := weightedCoeffBounded_subst zero_lt_one hc₂0 hc₂0 hZ hG (G := map (Z.E.i : P →+* Z.E.Q) (Y.T.st l)) (fun I => by
    rw [coeff_map, show ‖(Z.E.i : P →+* Z.E.Q) (coeff I (Y.T.st l))‖ = ‖coeff I (Y.T.st l)‖ from Z.E.iso _]
    by_cases hI : I = 0
    · subst hI; rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_baseSeries, norm_zero, zero_mul]; exact hc₂0
    · have h1 : 1 ≤ I.degree := Nat.one_le_iff_ne_zero.2 fun h => hI ((Finsupp.degree_eq_zero_iff I).1 h)
      calc ‖coeff I (Y.T.st l)‖ * c₂ ^ I.degree ≤ 1 * c₂ ^ 1 :=
            mul_le_mul (coeffNormLeOne_baseSeries l I) (pow_le_pow_of_le_one hc₂0 hc₂1 h1) (by positivity) zero_le_one
        _ = c₂ := by ring)
  simpa [endArc] using hg d

lemma constantCoeffsZero_imageArc : ConstantCoeffsZero (imageArc hT ψ τ) := fun l => by
  show constantCoeff (subst _ _) = 0
  rw [Desingularization.LogResolution.ArtinSchreierFlows.ScaledLine.constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeffsZero_arcSubst hT hψ0 hτ), constantCoeff_map,
    (W.flow.1 l).2, map_zero]

omit hψ0 hτ in
lemma coeffNormLeOne_of_weightedCoeffBounded {f : PowerSeries Z.E.Q} (hf : WeightedCoeffBounded 1 f 1) : CoeffNormLeOne f := fun I => by
  rw [coeff_unit_eq_powerSeries_coeff]; simpa using hf (I ())

lemma coeffNormLeOne_imageArc (hfbI : CoeffNormLeOne (displacement hT ψ)) (haI : ∀ l, CoeffNormLeOne (endArc (Y := Y) (Z := Z) τ l)) (l : Fin (j + 1)) :
    CoeffNormLeOne (imageArc hT ψ τ l) := by
  have hO : ∀ o, CoeffNormLeOne (arcSubst hT ψ τ o) := by
    rintro (_ | l')
    · intro I; show ‖coeff I (-displacement hT ψ)‖ ≤ 1; rw [map_neg, norm_neg]; exact hfbI I
    · exact haI l'
  refine coeffNormLeOne_of_weightedCoeffBounded (weightedCoeffBounded_subst zero_lt_one zero_le_one zero_le_one (constantCoeffsZero_arcSubst hT hψ0 hτ)
    (weightedCoeffBounded_one_of_coeffNormLeOne hO) (G := map (Z.E.i : P →+* Z.E.Q) (W.φ l)) fun I => ?_)
  rw [one_pow, mul_one, coeff_map,
    show ‖(Z.E.i : P →+* Z.E.Q) (coeff I (W.φ l))‖ = ‖coeff I (W.φ l)‖ from Z.E.iso _]
  exact (W.flow.1 l).1 I

theorem norm_coeff_displacement_le [Fact p.Prime] [CompleteSpace Z.E.Q] {χ : Fin (j + 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) Z.E.Q}
    (hχ : IsAutFixingOrigin χ)
    (he : ∀ m, ψ (coeffFieldToClosedSubring hT (Y.T.u m)) - PowerSeries.C (Z.κ (Y.T.u m)) = subst (imageArc hT ψ τ) (χ m))
    {c₁ c₂ r' : ℝ} (hc₁0 : 0 ≤ c₁) (hc₁ : c₁ < 1) (hc₂0 : 0 ≤ c₂) (hc₂ : c₂ < 1)
    (hebd : ∀ m d, ‖PowerSeries.coeff d (ψ (coeffFieldToClosedSubring hT (Y.T.u m)) - PowerSeries.C (Z.κ (Y.T.u m)))‖ ≤ c₁)
    (hτbd : ∀ m d, ‖PowerSeries.coeff d (τ m)‖ ≤ c₂) (hfbI : CoeffNormLeOne (displacement hT ψ))
    (h2pt : ∀ (A B : Fin (j + 1) → Z.E.Q) (F : Z.E.Q), (∀ m, ‖A m‖ ≤ max c₁ c₂) →
      (∀ m, ‖B m‖ ≤ max c₁ c₂) → ‖F‖ < 1 → (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum B (map (Z.E.i : P →+* Z.E.Q) (Y.β' m)) =
        Desingularization.NonarchimedeanAnalysis.evalTsum A (map (Z.E.i : P →+* Z.E.Q) (Y.β' m)) -
          if m = Fin.last j then Z.E.i (W.lam : P) * F else 0) → ‖F‖ ≤ r') :
    ∀ d, ‖PowerSeries.coeff d (displacement hT ψ)‖ ≤ r' := by
  have haI : ∀ l, CoeffNormLeOne (endArc (Y := Y) (Z := Z) τ l) := fun l I => by
    rw [coeff_unit_eq_powerSeries_coeff]; exact (norm_coeff_endArc_le hψ0 hτ hc₂0 hc₂.le hτbd l _).trans hc₂.le
  have hfb0 : PowerSeries.constantCoeff (displacement hT ψ) = 0 := constantCoeffsZero_arcCoords hT hψ0 hτ (.inr 0)
  have heZ := constantCoeffsZero_imageArc hT hψ0 hτ
  have heI := coeffNormLeOne_imageArc hT hψ0 hτ hfbI haI
  have haZ := constantCoeffsZero_endArc (Y := Y) (Z := Z) hψ0 hτ
  obtain ⟨σ', hσA, hσ1, -⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hχ.1
  have hσ0 : ∀ m, constantCoeff (σ' m) = 0 := fun m => by
    have h := congrArg constantCoeff (hσ1 m)
    rwa [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hχ.2, Desingularization.LogResolution.ArtinSchreierFlows.ScaledLine.constantCoeff_subst_of_constantCoeff_eq_zero hχ.2, constantCoeff_X] at h
  have hpt : ∀ T₀ : Z.E.Q, ‖T₀‖ < 1 → ‖evalAtPoint T₀ (displacement hT ψ)‖ ≤ r' := by
    intro T₀ hT₀
    have hT1 : ∀ _ : Unit, ‖T₀‖ < 1 := fun _ => hT₀
    have hTp : ∀ n : ℕ, ‖T₀‖ ^ n ≤ 1 := fun n => pow_le_one₀ (norm_nonneg _) hT₀.le
    set A : Fin (j + 1) → Z.E.Q := fun l => evalAtPoint T₀ (endArc (Y := Y) (Z := Z) τ l) with hAdef
    set B : Fin (j + 1) → Z.E.Q := fun l => evalAtPoint T₀ (imageArc hT ψ τ l) with hBdef
    have hA : ∀ m, ‖A m‖ ≤ max c₁ c₂ := fun m =>
      (norm_evalAtPoint_le hc₂0 fun n => (mul_le_mul (norm_coeff_endArc_le hψ0 hτ hc₂0 hc₂.le hτbd m n) (hTp n)
        (by positivity) hc₂0).trans (by rw [mul_one])).trans (le_max_right _ _)
    have hBint : ∀ m, ‖B m‖ ≤ ‖T₀‖ := fun m => norm_evalAtPoint_le_norm_of_coeffNormLeOne hT₀.le (heI m) (heZ m)
    have hzB : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum B (χ m) =
        evalAtPoint T₀ (ψ (coeffFieldToClosedSubring hT (Y.T.u m)) - PowerSeries.C (Z.κ (Y.T.u m))) := fun m => by
      rw [he m]; exact (evalAtPoint_subst hT₀ heZ heI ⟨1, (hχ.1.1 m).1⟩).symm
    have hz : ∀ m, ‖Desingularization.NonarchimedeanAnalysis.evalTsum B (χ m)‖ ≤ c₁ := fun m => by
      rw [hzB m]
      exact norm_evalAtPoint_le hc₁0 fun n => (mul_le_mul (hebd m n) (hTp n) (by positivity) hc₁0).trans
        (by rw [mul_one])
    have hB : ∀ m, ‖B m‖ ≤ max c₁ c₂ := by
      intro m
      have hadm : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ‖T₀‖ χ := fun l => ⟨(hχ.1.1 l).1, by rw [hχ.2 l, norm_zero]; exact norm_nonneg _⟩
      have e1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hadm (norm_nonneg _) hT₀ hBint (f := σ' m) ⟨1, (hσA.1 m).1⟩
      rw [hσ1 m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X] at e1
      rw [e1]
      have hzD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum B (χ l)) := fun l => (hz l).trans_lt hc₁
      have h0D : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (0 : Fin (j + 1) → Z.E.Q) := fun l => by simp
      have := norm_evalTsum_sub_evalTsum_le (hσA.1 m).1 hzD h0D hc₁0 (fun l => by simpa using hz l)
      rw [evalTsum_zero, hσ0, sub_zero] at this
      exact this.trans (le_max_left _ _)
    have hrel : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum B (map (Z.E.i : P →+* Z.E.Q) (Y.β' m)) =
        Desingularization.NonarchimedeanAnalysis.evalTsum A (map (Z.E.i : P →+* Z.E.Q) (Y.β' m)) -
          if m = Fin.last j then Z.E.i (W.lam : P) * evalAtPoint T₀ (displacement hT ψ) else 0 := by
      intro m
      have hG : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (Z.E.i : P →+* Z.E.Q) (Y.β' m)) :=
        Desingularization.LogResolution.ArtinSchreierFlows.ScaledLine.hasBoundedCoeffs_map _ Z.E.iso (Y.st.fac m).1
      have e := congrArg (evalAtPoint T₀) (subst_imageArc_normalFormSeries hT hψ0 hτ m)
      rw [evalAtPoint_subst hT₀ heZ heI hG] at e
      rw [e]
      have hsB := hasBoundedCoeffs_subst_of_coeffNormLeOne haZ haI hG
      split_ifs with hm
      · have hfbB : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (displacement hT ψ) := ⟨1, hfbI⟩
        have hCB : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (PowerSeries.C (Z.E.i (W.lam : P)) : PowerSeries Z.E.Q) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _
        have hCe : Desingularization.NonarchimedeanAnalysis.evalTsum (fun _ : Unit => T₀) (PowerSeries.C (Z.E.i (W.lam : P)) : PowerSeries Z.E.Q) =
            Z.E.i (W.lam : P) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C _ _
        have hs := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hT1 hsB (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul hCB hfbB)
        have hm' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hT1 hCB hfbB
        rw [evalAtPoint, hs, hm', hCe, ← evalAtPoint, evalAtPoint_subst hT₀ haZ haI hG]
        rfl
      · rw [sub_zero, sub_zero, evalAtPoint_subst hT₀ haZ haI hG]
    have hF1 : ‖evalAtPoint T₀ (displacement hT ψ)‖ < 1 := (norm_evalAtPoint_le_norm_of_coeffNormLeOne hT₀.le hfbI hfb0).trans_lt hT₀
    exact h2pt A B _ hA hB hF1 hrel
  intro d
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.le_of_forall_mul_pow_le (n := d) fun r hr0 hr1 => ?_
  obtain ⟨T₀, hT₀r, hge⟩ := exists_norm_coeff_mul_pow_le_norm_evalAtPoint Z.E.big hfbI hr0 hr1 d
  exact hge.trans (hpt T₀ (hT₀r.trans_lt hr1))

end

end Desingularization.LogResolution.ArtinSchreierFlows.ArcSubstitution

import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.Arcs
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.EvaluationLipschitz
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.GenericPoint
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.SmallCoefficients
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.AdmissibleAutomorphism
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.Rescaling
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.UniversalSplitting Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ArcZeroSet

lemma evalAt_zero_eq_constantCoeff {σ : Type} {Q : Type u} [NormedField Q] (f : MvPowerSeries σ Q) :
    evalAt (0 : σ → Q) f = constantCoeff f := by
  rw [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.eval_eq_tsum, tsum_eq_single 0]
  · simp [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial_zero]
  · intro I hI
    obtain ⟨s, hs⟩ := Finsupp.ne_iff.1 hI
    have hmono : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial (0 : σ → Q) I = 0 := by
      rw [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial, Finsupp.prod]
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hs) (by simp [zero_pow hs])
    rw [hmono, mul_zero]

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : ChartDatum p η t (j + 1) hj .flat} {W : FlowDatum Y} {Z : InitialData W}
  {T : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReductionSetting p (Z.E.i.comp η) n 1 (j + 1)} (hT : Z.CompatibleSetting T)
  {ψ : subalgebra T →+* PowerSeries Z.E.Q} {τ : Fin n → PowerSeries Z.E.Q}
  (hψ0 : ∀ y, PowerSeries.constantCoeff (ψ y) = y)
  (hτ : ∀ m, PowerSeries.constantCoeff (τ m) = 0)
include hψ0 hτ

lemma norm_arc_le [Fact p.Prime] {c₂ : ℝ} (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ ≤ 1)
    (hτbd : ∀ m d, ‖PowerSeries.coeff d (τ m)‖ ≤ c₂) (l : Fin (j + 1)) (d : ℕ) :
    ‖PowerSeries.coeff d (arcAlgebra (Y := Y) (Z := Z) τ l)‖ ≤ c₂ := by
  have hZ : zeroSet (Sum.elim τ (Fin.elim0 : Fin 0 → PowerSeries Z.E.Q)) := by
    rintro (m | m); exacts [hτ m, m.elim0]
  have hG : ∀ s, bound 1 ((Sum.elim τ (Fin.elim0 : Fin 0 → PowerSeries Z.E.Q)) s) c₂ := by
    rintro (m | m)
    · intro e; rw [one_pow, mul_one]; exact hτbd m e
    · exact m.elim0
  have hg := bound_subst zero_lt_one hc₂0 hc₂0 hZ hG (G := map (Z.E.i : P →+* Z.E.Q) (Y.T.st l)) (fun I => by
    rw [coeff_map, show ‖(Z.E.i : P →+* Z.E.Q) (coeff I (Y.T.st l))‖ = ‖coeff I (Y.T.st l)‖ from Z.E.iso _]
    by_cases hI : I = 0
    · subst hI; rw [coeff_zero_eq_constantCoeff_apply, specialization_const, norm_zero, zero_mul]; exact hc₂0
    · have h1 : 1 ≤ I.degree := Nat.one_le_iff_ne_zero.2 fun h => hI ((Finsupp.degree_eq_zero_iff I).1 h)
      calc ‖coeff I (Y.T.st l)‖ * c₂ ^ I.degree ≤ 1 * c₂ ^ 1 :=
            mul_le_mul (specialization_hasIntegralCoeffs l I) (pow_le_pow_of_le_one hc₂0 hc₂1 h1) (by positivity) zero_le_one
        _ = c₂ := by ring)
  simpa [arcAlgebra] using hg d

lemma exponentialArc_apply_zero : zeroSet (arcEval hT ψ τ) := fun l => by
  show constantCoeff (subst _ _) = 0
  rw [Desingularization.SemistableReduction.RegularModels.UniversalSplitting.LinearSubstitution.constantCoeff_subst_of_constantCoeff_zero (originArc_apply_zero hT hψ0 hτ), constantCoeff_map,
    (W.flow.1 l).2, map_zero]

omit hψ0 hτ in
lemma hasIntegralCoeffs_of_norm_le_one {f : PowerSeries Z.E.Q} (hf : bound 1 f 1) : IntegralityCondition f := fun I => by
  rw [isUnit_coeff]; simpa using hf (I ())

lemma exponentialArc_hasIntegralCoeffs (hfbI : IntegralityCondition (fiberMap hT ψ)) (haI : ∀ l, IntegralityCondition (arcAlgebra (Y := Y) (Z := Z) τ l)) (l : Fin (j + 1)) :
    IntegralityCondition (arcEval hT ψ τ l) := by
  have hO : ∀ o, IntegralityCondition (arcOrder hT ψ τ o) := by
    rintro (_ | l')
    · intro I; show ‖coeff I (-fiberMap hT ψ)‖ ≤ 1; rw [map_neg, norm_neg]; exact hfbI I
    · exact haI l'
  refine hasIntegralCoeffs_of_norm_le_one (bound_subst zero_lt_one zero_le_one zero_le_one (originArc_apply_zero hT hψ0 hτ)
    (gaussNorm_eq_one_of_isIntegral hO) (G := map (Z.E.i : P →+* Z.E.Q) (W.φ l)) fun I => ?_)
  rw [one_pow, mul_one, coeff_map,
    show ‖(Z.E.i : P →+* Z.E.Q) (coeff I (W.φ l))‖ = ‖coeff I (W.φ l)‖ from Z.E.iso _]
  exact (W.flow.1 l).1 I

theorem norm_fiber_le [Fact p.Prime] [CompleteSpace Z.E.Q] {χ : Fin (j + 1) → GlobalFrames.series (j + 1) Z.E.Q}
    (hχ : autIdentityComponent χ)
    (he : ∀ m, ψ (residueAlgebraMap hT (Y.T.u m)) - PowerSeries.C (Z.κ (Y.T.u m)) = subst (arcEval hT ψ τ) (χ m))
    {c₁ c₂ r' : ℝ} (hc₁0 : 0 ≤ c₁) (hc₁ : c₁ < 1) (hc₂0 : 0 ≤ c₂) (hc₂ : c₂ < 1)
    (hebd : ∀ m d, ‖PowerSeries.coeff d (ψ (residueAlgebraMap hT (Y.T.u m)) - PowerSeries.C (Z.κ (Y.T.u m)))‖ ≤ c₁)
    (hτbd : ∀ m d, ‖PowerSeries.coeff d (τ m)‖ ≤ c₂) (hfbI : IntegralityCondition (fiberMap hT ψ))
    (h2pt : ∀ (A B : Fin (j + 1) → Z.E.Q) (F : Z.E.Q), (∀ m, ‖A m‖ ≤ max c₁ c₂) →
      (∀ m, ‖B m‖ ≤ max c₁ c₂) → ‖F‖ < 1 → (∀ m, evalAt B (map (Z.E.i : P →+* Z.E.Q) (Y.β' m)) =
        evalAt A (map (Z.E.i : P →+* Z.E.Q) (Y.β' m)) -
          if m = Fin.last j then Z.E.i (W.lam : P) * F else 0) → ‖F‖ ≤ r') :
    ∀ d, ‖PowerSeries.coeff d (fiberMap hT ψ)‖ ≤ r' := by
  have haI : ∀ l, IntegralityCondition (arcAlgebra (Y := Y) (Z := Z) τ l) := fun l I => by
    rw [isUnit_coeff]; exact (norm_arc_le hψ0 hτ hc₂0 hc₂.le hτbd l _).trans hc₂.le
  have hfb0 : PowerSeries.constantCoeff (fiberMap hT ψ) = 0 := leadingTerm_apply_zero hT hψ0 hτ (.inr 0)
  have heZ := exponentialArc_apply_zero hT hψ0 hτ
  have heI := exponentialArc_hasIntegralCoeffs hT hψ0 hτ hfbI haI
  have haZ := arc_apply_zero (Y := Y) (Z := Z) hψ0 hτ
  obtain ⟨σ', hσA, hσ1, -⟩ := isAutomorphism_inv hχ.1
  have hσ0 : ∀ m, constantCoeff (σ' m) = 0 := fun m => by
    have h := congrArg constantCoeff (hσ1 m)
    rwa [comp_eq_subst hχ.2, Desingularization.SemistableReduction.RegularModels.UniversalSplitting.LinearSubstitution.constantCoeff_subst_of_constantCoeff_zero hχ.2, constantCoeff_X] at h
  have hpt : ∀ T₀ : Z.E.Q, ‖T₀‖ < 1 → ‖eval T₀ (fiberMap hT ψ)‖ ≤ r' := by
    intro T₀ hT₀
    have hT1 : ∀ _ : Unit, ‖T₀‖ < 1 := fun _ => hT₀
    have hTp : ∀ n : ℕ, ‖T₀‖ ^ n ≤ 1 := fun n => pow_le_one₀ (norm_nonneg _) hT₀.le
    set A : Fin (j + 1) → Z.E.Q := fun l => eval T₀ (arcAlgebra (Y := Y) (Z := Z) τ l) with hAdef
    set B : Fin (j + 1) → Z.E.Q := fun l => eval T₀ (arcEval hT ψ τ l) with hBdef
    have hA : ∀ m, ‖A m‖ ≤ max c₁ c₂ := fun m =>
      (norm_eval_le hc₂0 fun n => (mul_le_mul (norm_arc_le hψ0 hτ hc₂0 hc₂.le hτbd m n) (hTp n)
        (by positivity) hc₂0).trans (by rw [mul_one])).trans (le_max_right _ _)
    have hBint : ∀ m, ‖B m‖ ≤ ‖T₀‖ := fun m => norm_eval_le_of_isIntegral hT₀.le (heI m) (heZ m)
    have hzB : ∀ m, evalAt B (χ m) =
        eval T₀ (ψ (residueAlgebraMap hT (Y.T.u m)) - PowerSeries.C (Z.κ (Y.T.u m))) := fun m => by
      rw [he m]; exact (eval_subst hT₀ heZ heI ⟨1, (hχ.1.1 m).1⟩).symm
    have hz : ∀ m, ‖evalAt B (χ m)‖ ≤ c₁ := fun m => by
      rw [hzB m]
      exact norm_eval_le hc₁0 fun n => (mul_le_mul (hebd m n) (hTp n) (by positivity) hc₁0).trans
        (by rw [mul_one])
    have hB : ∀ m, ‖B m‖ ≤ max c₁ c₂ := by
      intro m
      have hadm : IsAdmissible ‖T₀‖ χ := fun l => ⟨(hχ.1.1 l).1, by rw [hχ.2 l, norm_zero]; exact norm_nonneg _⟩
      have e1 := evalAt_comp hadm (norm_nonneg _) hT₀ hBint (f := σ' m) ⟨1, (hσA.1 m).1⟩
      rw [hσ1 m, eval_X] at e1
      rw [e1]
      have hzD : GlobalFrames.IsInDomain (fun l => evalAt B (χ l)) := fun l => (hz l).trans_lt hc₁
      have h0D : GlobalFrames.IsInDomain (0 : Fin (j + 1) → Z.E.Q) := fun l => by simp
      have key := norm_evalAt_sub_evalAt_le (hσA.1 m).1 hzD h0D hc₁0 (fun l => by simpa using hz l)
      rw [evalAt_zero_eq_constantCoeff, hσ0, sub_zero] at key
      exact key.trans (le_max_left _ _)
    have hrel : ∀ m, evalAt B (map (Z.E.i : P →+* Z.E.Q) (Y.β' m)) =
        evalAt A (map (Z.E.i : P →+* Z.E.Q) (Y.β' m)) -
          if m = Fin.last j then Z.E.i (W.lam : P) * eval T₀ (fiberMap hT ψ) else 0 := by
      intro m
      have hG : IsBounded (map (Z.E.i : P →+* Z.E.Q) (Y.β' m)) :=
        Desingularization.SemistableReduction.RegularModels.UniversalSplitting.LinearSubstitution.hasBoundedCoeffs_map _ Z.E.iso (Y.st.fac m).1
      have e := congrArg (eval T₀) (exponentialArc_add hT hψ0 hτ m)
      rw [eval_subst hT₀ heZ heI hG] at e
      rw [e]
      have hsB := hasBoundedCoeffs_subst_of_isIntegral haZ haI hG
      split_ifs with hm
      · have hfbB : IsBounded (fiberMap hT ψ) := ⟨1, hfbI⟩
        have hCB : IsBounded (PowerSeries.C (Z.E.i (W.lam : P)) : PowerSeries Z.E.Q) := hasBoundedCoeffs_C _
        have hCe : evalAt (fun _ : Unit => T₀) (PowerSeries.C (Z.E.i (W.lam : P)) : PowerSeries Z.E.Q) =
            Z.E.i (W.lam : P) := eval_C _ _
        have hs := eval_sub hT1 hsB (hasBoundedCoeffs_mul hCB hfbB)
        have hm' := eval_mul hT1 hCB hfbB
        rw [eval, hs, hm', hCe, ← eval, eval_subst hT₀ haZ haI hG]
        rfl
      · rw [sub_zero, sub_zero, eval_subst hT₀ haZ haI hG]
    have hF1 : ‖eval T₀ (fiberMap hT ψ)‖ < 1 := (norm_eval_le_of_isIntegral hT₀.le hfbI hfb0).trans_lt hT₀
    exact h2pt A B _ hA hB hF1 hrel
  intro d
  refine le_of_pow_le_pow (n := d) fun r hr0 hr1 => ?_
  obtain ⟨T₀, hT₀r, hge⟩ := exists_genericPoint Z.E.big hfbI hr0 hr1 d
  exact hge.trans (hpt T₀ (hT₀r.trans_lt hr1))

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.Rescaling

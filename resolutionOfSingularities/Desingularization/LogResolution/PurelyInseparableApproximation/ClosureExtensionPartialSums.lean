import Desingularization.LogResolution.PurelyInseparableApproximation.ClosureExtension
open MvPolynomial IntermediateField Filter Topology Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction

universe u
namespace Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}
  {P : Subfield H} {w : Fin m → H}

noncomputable def partialSum (S : Finset (Fin m →₀ ℕ)) (c : MvPowerSeries (Fin m) P) :
    MvPolynomial (Fin m) P :=
  ∑ I ∈ S, monomial I (MvPowerSeries.coeff I c)

omit [CompleteSpace H] in
lemma aeval_partialSum (S : Finset (Fin m →₀ ℕ)) (c : MvPowerSeries (Fin m) P) :
    aeval w (partialSum S c) = ∑ I ∈ S, ((MvPowerSeries.coeff I c : P) : H) * monomialValue w I := by
  simp [partialSum, map_sum, aeval_monomial, monomialValue]
  rfl

omit [IsUltrametricDist H] [CompleteSpace H] in
lemma partialSum_map (g : P ≃+* P) (S : Finset (Fin m →₀ ℕ)) (c : MvPowerSeries (Fin m) P) :
    (partialSum S c).map (g : P →+* P) = partialSum S (MvPowerSeries.map (g : P →+* P) c) := by
  simp [partialSum, map_sum, map_monomial, MvPowerSeries.coeff_map]

omit [CompleteSpace H] in
lemma isRestricted_map_subtype (c : MvPowerSeries (Fin m) P) (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (MvPowerSeries.map P.subtype c) := by
  intro δ hδ
  simpa [MvPowerSeries.coeff_map] using hc δ hδ

omit [CompleteSpace H] in
lemma isRestricted_map_of_isometric (g : P ≃+* P) (hg : ∀ c : P, ‖((g c : P) : H)‖ = ‖(c : H)‖)
    (c : MvPowerSeries (Fin m) P) (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (MvPowerSeries.map (g : P →+* P) c) := by
  intro δ hδ
  convert hc δ hδ using 3 with I
  rw [MvPowerSeries.coeff_map]
  rw [show ‖((g : P →+* P) (MvPowerSeries.coeff I c))‖ = ‖MvPowerSeries.coeff I c‖ from hg _]

lemma tendsto_aeval_partialSum (hw : ∀ j, ‖w j‖ ≤ 1) (c : MvPowerSeries (Fin m) P) (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c) :
    Tendsto (fun S => aeval w (partialSum S c)) atTop
      (𝓝 (Desingularization.NonarchimedeanAnalysis.evalTsum w (MvPowerSeries.map P.subtype c))) := by
  have hs := (summable_coeff_mul_monomialValue hw (isRestricted_map_subtype c hc)).hasSum
  have e : (fun S => aeval w (partialSum S c)) = fun S : Finset (Fin m →₀ ℕ) =>
      ∑ I ∈ S, MvPowerSeries.coeff I (MvPowerSeries.map P.subtype c) * monomialValue w I := by
    funext S; rw [aeval_partialSum]; simp [MvPowerSeries.coeff_map]
  rw [e]
  exact hs

variable (hG : DeckTransformations.IsGaussVariables P w) (Pc : Subfield H) (hPc : (Pc : Set H) = closure (DeckTransformations.adjoinVariables P w : Set H))

include hG hPc in
lemma evalTsum_map_subtype_mem (c : MvPowerSeries (Fin m) P) (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c) :
    Desingularization.NonarchimedeanAnalysis.evalTsum w (MvPowerSeries.map P.subtype c) ∈ Pc := by
  have hcl : IsClosed (Pc : Set H) := by rw [hPc]; exact isClosed_closure
  refine hcl.mem_of_tendsto (tendsto_aeval_partialSum hG.1 c hc) (Eventually.of_forall fun S => ?_)
  rw [← coe_aevalEquivField_algebraMap hG]
  exact coe_adjoinRange_mem Pc hPc _

lemma tendsto_toClosure_partialSum (c : MvPowerSeries (Fin m) P) (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c) :
    Tendsto (fun S => toClosure Pc hPc ((algebraicIndependent_of_isGaussVariables P w hG).aevalEquivField
      (algebraMap _ (FractionRing _) (partialSum S c)))) atTop
      (𝓝 ⟨_, evalTsum_map_subtype_mem hG Pc hPc c hc⟩) := by
  rw [tendsto_subtype_rng]
  have := tendsto_aeval_partialSum hG.1 c hc
  simpa [toClosure, coe_aevalEquivField_algebraMap hG] using this

lemma closureExtension_evalTsum (g : P ≃+* P) (hg : ∀ c : P, ‖((g c : P) : H)‖ = ‖(c : H)‖)
    (c : MvPowerSeries (Fin m) P) (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c) :
    closureExtension hG Pc hPc g ⟨_, evalTsum_map_subtype_mem hG Pc hPc c hc⟩ =
      ⟨_, evalTsum_map_subtype_mem hG Pc hPc _ (isRestricted_map_of_isometric g hg c hc)⟩ := by
  have h1 := tendsto_toClosure_partialSum hG Pc hPc c hc
  have h2 := ((continuous_closureExtension hG Pc hPc g hg).tendsto _).comp h1
  have h3 := tendsto_toClosure_partialSum hG Pc hPc _ (isRestricted_map_of_isometric g hg c hc)
  have h4 : (closureExtension hG Pc hPc g ∘ fun S => toClosure Pc hPc ((algebraicIndependent_of_isGaussVariables P w hG).aevalEquivField
      (algebraMap _ (FractionRing _) (partialSum S c)))) = fun S => toClosure Pc hPc
        ((algebraicIndependent_of_isGaussVariables P w hG).aevalEquivField (algebraMap _ (FractionRing _)
          (partialSum S (MvPowerSeries.map (g : P →+* P) c)))) := by
    funext S
    rw [Function.comp_apply, closureExtension_toClosure hG Pc hPc g hg, coeffAutOnAdjoin_aevalEquivField, partialSum_map]
  rw [h4] at h2
  exact tendsto_nhds_unique h2 h3

end
end Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation

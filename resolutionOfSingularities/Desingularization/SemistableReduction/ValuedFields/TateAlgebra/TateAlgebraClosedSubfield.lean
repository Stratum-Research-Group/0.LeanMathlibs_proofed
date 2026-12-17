import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.CompletionMap
open MvPolynomial IntermediateField Filter Topology Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ClosedSubfields

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}
  {P : Subfield H} {w : Fin m → H}

noncomputable def groupSet (S : Finset (Fin m →₀ ℕ)) (c : MvPowerSeries (Fin m) P) :
    MvPolynomial (Fin m) P :=
  ∑ I ∈ S, MvPolynomial.monomial I (MvPowerSeries.coeff I c)

omit [CompleteSpace H] in
lemma aeval_partialSum (S : Finset (Fin m →₀ ℕ)) (c : MvPowerSeries (Fin m) P) :
    aeval w (groupSet S c) = ∑ I ∈ S, ((MvPowerSeries.coeff I c : P) : H) * weightIdeal w I := by
  simp [groupSet, map_sum, aeval_monomial, weightIdeal]
  rfl

omit [IsUltrametricDist H] [CompleteSpace H] in
lemma partialSum_map (g : P ≃+* P) (S : Finset (Fin m →₀ ℕ)) (c : MvPowerSeries (Fin m) P) :
    (groupSet S c).map (g : P →+* P) = groupSet S (MvPowerSeries.map (g : P →+* P) c) := by
  simp [groupSet, map_sum, map_monomial, MvPowerSeries.coeff_map]

omit [CompleteSpace H] in
lemma isRestricted_subtype (c : MvPowerSeries (Fin m) P) (hc : IsRestricted c) :
    IsRestricted (MvPowerSeries.map P.subtype c) := by
  intro δ hδ
  simpa [MvPowerSeries.coeff_map] using hc δ hδ

omit [CompleteSpace H] in
lemma isRestricted_twist (g : P ≃+* P) (hg : ∀ c : P, ‖((g c : P) : H)‖ = ‖(c : H)‖)
    (c : MvPowerSeries (Fin m) P) (hc : IsRestricted c) :
    IsRestricted (MvPowerSeries.map (g : P →+* P) c) := by
  intro δ hδ
  convert hc δ hδ using 3 with I
  rw [MvPowerSeries.coeff_map]
  rw [show ‖((g : P →+* P) (MvPowerSeries.coeff I c))‖ = ‖MvPowerSeries.coeff I c‖ from hg _]

lemma tendsto_partialSum (hw : ∀ j, ‖w j‖ ≤ 1) (c : MvPowerSeries (Fin m) P) (hc : IsRestricted c) :
    Tendsto (fun S => aeval w (groupSet S c)) atTop
      (𝓝 (evalAt w (MvPowerSeries.map P.subtype c))) := by
  have hs := (summable_terms hw (isRestricted_subtype c hc)).hasSum
  have e : (fun S => aeval w (groupSet S c)) = fun S : Finset (Fin m →₀ ℕ) =>
      ∑ I ∈ S, MvPowerSeries.coeff I (MvPowerSeries.map P.subtype c) * weightIdeal w I := by
    funext S
    rw [aeval_partialSum]
    simp [MvPowerSeries.coeff_map]
  rw [e]
  exact hs

variable (hG : AffineSemistableModels.GaussLemma P w) (Pc : Subfield H) (hPc : (Pc : Set H) = closure (AffineSemistableModels.Rationality P w : Set H))

include hG hPc in
lemma tateAlgebra_mem_closedSubfield (c : MvPowerSeries (Fin m) P) (hc : IsRestricted c) :
    evalAt w (MvPowerSeries.map P.subtype c) ∈ Pc := by
  have hcl : IsClosed (Pc : Set H) := by
    rw [hPc]
    exact isClosed_closure
  refine hcl.mem_of_tendsto (tendsto_partialSum hG.1 c hc) (Eventually.of_forall fun S => ?_)
  rw [← coe_embedding_algebraMap hG]
  exact mem_closedSubfield_of_limit Pc hPc _

lemma tendsto_embedding (c : MvPowerSeries (Fin m) P) (hc : IsRestricted c) :
    Tendsto (fun S => iota Pc hPc ((algebraicIndependent P w hG).aevalEquivField
      (algebraMap _ (FractionRing _) (groupSet S c)))) atTop
      (𝓝 ⟨_, tateAlgebra_mem_closedSubfield hG Pc hPc c hc⟩) := by
  rw [tendsto_subtype_rng]
  have := tendsto_partialSum hG.1 c hc
  simpa [iota, coe_embedding_algebraMap hG] using this

lemma completionMap_tateAlgebra (g : P ≃+* P) (hg : ∀ c : P, ‖((g c : P) : H)‖ = ‖(c : H)‖)
    (c : MvPowerSeries (Fin m) P) (hc : IsRestricted c) :
    hat hG Pc hPc g ⟨_, tateAlgebra_mem_closedSubfield hG Pc hPc c hc⟩ =
      ⟨_, tateAlgebra_mem_closedSubfield hG Pc hPc _ (isRestricted_twist g hg c hc)⟩ := by
  have h1 := tendsto_embedding hG Pc hPc c hc
  have h2 := ((continuous_completionMap hG Pc hPc g hg).tendsto _).comp h1
  have h3 := tendsto_embedding hG Pc hPc _ (isRestricted_twist g hg c hc)
  have h4 : (hat hG Pc hPc g ∘ fun S => iota Pc hPc ((algebraicIndependent P w hG).aevalEquivField
      (algebraMap _ (FractionRing _) (groupSet S c)))) = fun S => iota Pc hPc
        ((algebraicIndependent P w hG).aevalEquivField (algebraMap _ (FractionRing _)
          (groupSet S (MvPowerSeries.map (g : P →+* P) c)))) := by
    funext S
    rw [Function.comp_apply, completionMap_coe hG Pc hPc g hg, conjMap_algebraMap, partialSum_map]
  rw [h4] at h2
  exact tendsto_nhds_unique h2 h3

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ClosedSubfields

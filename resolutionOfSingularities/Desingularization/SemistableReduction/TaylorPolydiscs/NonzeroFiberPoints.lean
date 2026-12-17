import Desingularization.SemistableReduction.TaylorPolydiscs.TaylorIntegrality
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.RecenteredComposition
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {p : ℕ} [Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

theorem exists_evalAt_map_eq_of_isAlgClosed (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) {l : P} (hl0 : l ≠ 0) (hl1 : ‖l‖ < 1)
    {H : Type u} [NormedField H] [IsUltrametricDist H] (T₁ : G.E →+* H) (hS : ∀ x, ‖T₁ x‖ = ‖x‖)
    {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [IsAlgClosed Q] (ξ : G.E →+* Q)
    (hξ : ∀ x, ‖ξ x‖ = ‖x‖) (e : Fin j → H) (hint : ∀ m, @IsIntegral G.E H _ _ T₁.toAlgebra (e m)) :
    ∃ e' : Fin j → Q, (∀ m, ‖e' m‖ = ‖e m‖) ∧ ∀ (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E) (c : G.E),
      HasSum (fun I => T₁ (coeff I f) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval e I) (T₁ c) → Desingularization.NonarchimedeanAnalysis.evalTsum e' (map ξ f) = ξ c := by
  letI : NontriviallyNormedField G.E :=
    { (inferInstance : NormedField G.E) with
      non_trivial := ⟨(G.ψ (algebraMap P G.O l))⁻¹, by
        rw [norm_inv, norm_psi_algebraMap]; exact (one_lt_inv₀ (norm_pos_iff.2 hl0)).2 hl1⟩ }
  exact exists_evalAt_map_eq_of_isIntegral T₁ hS ξ hξ e hint

end

section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {j : ℕ} {P : Type u}
  [NormedField P] [IsUltrametricDist P] [Algebra k P]

theorem exists_ne_zero_mem_fiber_of_ne_of_hasInverse (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) (hinv : OriginFixingAutomorphismHasInverse.{u}) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (β : Fin j → G.O)
    (hH : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousPolydisc k p G β) (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
    (T₁ T₂ : G.E →+* H) (d : ℝ) (hd : d < 1) (hPt : Desingularization.NonarchimedeanAnalysis.Polydisc.AgreeWithinDistance G β d T₁ T₂) (hne : T₁ ≠ T₂) :
    ∃ a ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), a ≠ 0 ∧ ‖a‖ ≤ d := by
  haveI := charP_of_algebra k P p
  haveI := hH.big.ac
  haveI := completeSpace_of_big hH.big
  have hS : ∀ x, ‖T₁ x‖ = ‖x‖ := fun x => (hPt.1.1 x).1
  have hd0 : 0 ≤ d := by have := hPt.2 1; simpa using this
  obtain ⟨e, he_ne, he_le, hzero⟩ := exists_ne_zero_zero_of_taylor_of_ne G β T₁ T₂ d hd hPt hne
  obtain ⟨l, hl0, hdl, hl1⟩ := exists_ne_zero_le_norm_lt_one hH.big hd
  have hint := isIntegral_of_zero_of_taylor hFZ G β hH.jc T₁ hS hl0 hdl hl1 e he_le hzero
  have hlt : ∀ m, ‖e m‖ < 1 := fun m => (he_le m).trans_lt hd
  have hHS : ∀ x, HasSum (fun I => T₁ (coeff I (G.taylor (G.ψ (β x)))) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval e I)
      (T₁ (G.ψ (β x))) := fun x => by
    have hs := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hlt (isBounded_map T₁ hS (isBounded_taylor G (G.ψ (β x))))).hasSum
    rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, hzero x] at hs
    simpa [coeff_map] using hs
  obtain ⟨Q, _, _, _, ξ, g, τ, hQ, hξ, hτ0, hC⟩ := hH.gen
  haveI := hQ.ac
  haveI : CompleteSpace Q := completeSpace_of_sphericallyComplete hQ.sph
  obtain ⟨e', he'n, he'⟩ := exists_evalAt_map_eq_of_isAlgClosed G hl0 hl1 T₁ hS ξ hξ e hint
  have hB' : ∀ x, Desingularization.NonarchimedeanAnalysis.evalTsum e' (map ξ (G.taylor (G.ψ (β x)))) = ξ (G.ψ (β x)) := fun x =>
    he' _ _ (hHS x)
  have hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ := hC.2.1
  obtain ⟨σ, hσ, hσ0, hτσ, -⟩ := hinv j Q τ hτ hτ0
  have hd' : ∀ m, ‖e' m‖ ≤ d := fun m => by rw [he'n]; exact he_le m
  have hAσ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst d σ := admissible_of_isAutomorphism hσ hσ0 hd0
  have hAτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst d τ := admissible_of_isAutomorphism hτ hτ0 hd0
  obtain ⟨b, hbdef⟩ : ∃ b : Fin j → Q, b = fun m => Desingularization.NonarchimedeanAnalysis.evalTsum e' (σ m) := ⟨_, rfl⟩
  have hb : ∀ m, ‖b m‖ ≤ d := fun m => by rw [hbdef]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_apply_le hAσ hd0 hd.le hd' m
  have hτb : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum b (τ m) = e' m := fun m => by
    have h := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hAσ hd0 hd hd' (hAτ.hasBoundedCoeffs m)
    rw [hτσ m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X] at h
    rw [hbdef]; exact h.symm
  have hb0 : b ≠ 0 := by
    intro h0
    apply he_ne
    funext m
    have h1 := hτb m
    rw [h0, evalAt_zero, hτ0 m] at h1
    have h2 := he'n m
    rw [← h1, norm_zero] at h2
    exact norm_eq_zero.1 h2.symm
  let ι : P →+* Q := (ξ.comp G.ψ).comp (algebraMap P G.O)
  let ι' : P →+* Q := (g : Q →+* Q).comp ι
  have hι' : ∀ c, ‖ι' c‖ = ‖c‖ := fun c => by
    show ‖g (ξ (G.ψ (algebraMap P G.O c)))‖ = ‖c‖
    rw [hC.1, hξ, norm_psi_algebraMap]
  have hbdB : ∀ x, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map ξ (G.taylor (G.ψ (β x)))) := fun x => isBounded_map ξ hξ (isBounded_taylor G _)
  have hbF : b ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin (fun m => map ι' (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := by
    refine ⟨fun m => (hb m).trans_lt hd, fun x => ?_⟩
    have h1 : map ι' (β x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = map (g : Q →+* Q) (map ι (β x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := by
      ext I; simp [coeff_map, ι']
    have h3 : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (map ξ (G.taylor (G.ψ (β x)))) = map (g : Q →+* Q) (map ι (β x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :=
      hC.2.2.1 x
    show Desingularization.NonarchimedeanAnalysis.evalTsum b (map ι' (β x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = constantCoeff (map ι' (β x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    rw [h1, ← h3, constantCoeff_comp_of_isAutomorphism hτ hτ0 (hbdB x), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hAτ hd0 hd hb (hbdB x)]
    have h2 : (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum b (τ m)) = e' := funext hτb
    rw [h2, hB' x, constantCoeff_map, G.constantCoeff_taylor]
  have hbd : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun m => (G.O_eq _).mp (β m).2
  rw [fiberThroughOrigin_map_eq_image hFZ hH.big hbd hH.jc Q ι' hι'] at hbF
  obtain ⟨a, haF, hab⟩ := hbF
  refine ⟨a, haF, fun h => hb0 ?_, ?_⟩
  · rw [← hab, h]; funext m; simp
  · refine (pi_norm_le_iff_of_nonneg hd0).2 fun m => ?_
    rw [← hι' (a m)]
    have := congrFun hab m
    simp only at this
    rw [this]; exact hb m

end

end Desingularization.SemistableReduction.UniversalPolydiscs.RecenteredComposition

import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.IntegralPartner
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {p : ℕ} [Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

theorem mem_fiber_transport_of_isometry (G : GlobalFrame p j P) {l : P} (hl0 : l ≠ 0) (hl1 : ‖l‖ < 1)
    {H : Type u} [NormedField H] [IsUltrametricDist H] (T₁ : G.E →+* H) (hS : ∀ x, ‖T₁ x‖ = ‖x‖)
    {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [IsAlgClosed Q] (ξ : G.E →+* Q)
    (hξ : ∀ x, ‖ξ x‖ = ‖x‖) (e : Fin j → H) (hint : ∀ m, @_root_.IsIntegral G.E H _ _ T₁.toAlgebra (e m)) :
    ∃ e' : Fin j → Q, (∀ m, ‖e' m‖ = ‖e m‖) ∧ ∀ (f : series j G.E) (c : G.E),
      HasSum (fun I => T₁ (coeff I f) * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial e I) (T₁ c) → evalAt e' (map ξ f) = ξ c := by
  letI : NontriviallyNormedField G.E :=
    { (inferInstance : NormedField G.E) with
      non_trivial := ⟨(G.ψ (algebraMap P G.O l))⁻¹, by
        rw [norm_inv, norm_psi_C]; exact (one_lt_inv₀ (norm_pos_iff.2 hl0)).2 hl1⟩ }
  exact mem_fiber_transport T₁ hS ξ hξ e hint

end

section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {j : ℕ} {P : Type u}
  [NormedField P] [IsUltrametricDist P] [Algebra k P]

theorem fiber_eq_image (hFZ : FiniteZeros.{u}) (hinv : IsAutomorphismInvariant.{u}) (G : GlobalFrame p j P) (β : Fin j → G.O)
    (hH : PropertyDatum k p G β) (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
    (T₁ T₂ : G.E →+* H) (d : ℝ) (hd : d < 1) (hPt : partner G β d T₁ T₂) (hne : T₁ ≠ T₂) :
    ∃ a ∈ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.fiber fun m => (β m : series j P), a ≠ 0 ∧ ‖a‖ ≤ d := by
  haveI := charP_of_charP k P p
  haveI := hH.big.ac
  haveI := completeSpace_of_le hH.big
  have hS : ∀ x, ‖T₁ x‖ = ‖x‖ := fun x => (hPt.1.1 x).1
  have hd0 : 0 ≤ d := by have := hPt.2 1; simpa using this
  obtain ⟨e, he_ne, he_le, hzero⟩ := exists_partner_eq G β T₁ T₂ d hd hPt hne
  obtain ⟨l, hl0, hdl, hl1⟩ := exists_norm_eq hH.big hd
  have hint := partner_isIntegral hFZ G β hH.jc T₁ hS hl0 hdl hl1 e he_le hzero
  have hlt : ∀ m, ‖e m‖ < 1 := fun m => (he_le m).trans_lt hd
  have hHS : ∀ x, HasSum (fun I => T₁ (coeff I (G.taylor (G.ψ (β x)))) * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial e I)
      (T₁ (G.ψ (β x))) := fun x => by
    have hs := (summable_eval hlt (isBounded_map T₁ hS (isBounded_taylor G (G.ψ (β x))))).hasSum
    rw [← eval_eq_tsum, hzero x] at hs
    simpa [coeff_map] using hs
  obtain ⟨Q, _, _, _, ξ, g, τ, hQ, hξ, hτ0, hC⟩ := hH.gen
  haveI := hQ.ac
  haveI : CompleteSpace Q := completeSpace_of_sphericallyComplete hQ.sph
  obtain ⟨e', he'n, he'⟩ := mem_fiber_transport_of_isometry G hl0 hl1 T₁ hS ξ hξ e hint
  have hB' : ∀ x, evalAt e' (map ξ (G.taylor (G.ψ (β x)))) = ξ (G.ψ (β x)) := fun x =>
    he' _ _ (hHS x)
  have hτ : IsAutomorphism τ := hC.2.1
  obtain ⟨σ, hσ, hσ0, hτσ, -⟩ := hinv j Q τ hτ hτ0
  have hd' : ∀ m, ‖e' m‖ ≤ d := fun m => by rw [he'n]; exact he_le m
  have hAσ : IsAdmissible d σ := isAdmissible_of_isAutomorphism hσ hσ0 hd0
  have hAτ : IsAdmissible d τ := isAdmissible_of_isAutomorphism hτ hτ0 hd0
  obtain ⟨b, hbdef⟩ : ∃ b : Fin j → Q, b = fun m => evalAt e' (σ m) := ⟨_, rfl⟩
  have hb : ∀ m, ‖b m‖ ≤ d := fun m => by rw [hbdef]; exact norm_evalAt_le hAσ hd0 hd.le hd' m
  have hτb : ∀ m, evalAt b (τ m) = e' m := fun m => by
    have h := evalAt_comp hAσ hd0 hd hd' (hAτ.isBounded m)
    rw [hτσ m, eval_X] at h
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
    rw [hC.1, hξ, norm_psi_C]
  have hbdB : ∀ x, IsBounded (map ξ (G.taylor (G.ψ (β x)))) := fun x => isBounded_map ξ hξ (isBounded_taylor G _)
  have hbF : b ∈ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.fiber (fun m => map ι' (β m : series j P)) := by
    refine ⟨fun m => (hb m).trans_lt hd, fun x => ?_⟩
    have h1 : map ι' (β x : series j P) = map (g : Q →+* Q) (map ι (β x : series j P)) := by
      ext I; simp [coeff_map, ι']
    have h3 : comparison τ (map ξ (G.taylor (G.ψ (β x)))) = map (g : Q →+* Q) (map ι (β x : series j P)) :=
      hC.2.2.1 x
    show evalAt b (map ι' (β x : series j P)) = constantCoeff (map ι' (β x : series j P))
    rw [h1, ← h3, constantCoeff_comp_of_constantCoeff_eq_zero hτ hτ0 (hbdB x), evalAt_comp hAτ hd0 hd hb (hbdB x)]
    have h2 : (fun m => evalAt b (τ m)) = e' := funext hτb
    rw [h2, hB' x, constantCoeff_map, G.taylor_coeff]
  have hbd : ∀ m, IsBounded (β m : series j P) := fun m => (G.O_eq _).mp (β m).2
  rw [fiber_map hFZ hH.big hbd hH.jc Q ι' hι'] at hbF
  obtain ⟨a, haF, hab⟩ := hbF
  refine ⟨a, haF, fun h => hb0 ?_, ?_⟩
  · rw [← hab, h]; funext m; simp
  · refine (pi_norm_le_iff_of_nonneg hd0).2 fun m => ?_
    rw [← hι' (a m)]
    have := congrFun hab m
    simp only at this
    rw [this]; exact hb m

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension

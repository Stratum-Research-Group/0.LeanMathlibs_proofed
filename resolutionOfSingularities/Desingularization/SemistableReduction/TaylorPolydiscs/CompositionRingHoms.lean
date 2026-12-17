import Desingularization.SemistableReduction.TaylorPolydiscs.SupNormEstimates
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.RecenteredComposition
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {j p : ℕ} [Fact p.Prime] {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CharP P p] [PerfectRing P p]

lemma supN_pow_component_le_supN {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (K : Fin j → Fin p) :
    Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.frobeniusRootComponent f K ^ p) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f := by
  have hp := (Fact.out : p.Prime)
  have hb := Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.hasBoundedCoeffs_frobeniusRootComponent hf K
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pow hb]
  have hr0 : 0 ≤ Desingularization.NonarchimedeanAnalysis.supNorm f ^ ((p : ℝ)⁻¹) := Real.rpow_nonneg (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) _
  have hr : (Desingularization.NonarchimedeanAnalysis.supNorm f ^ ((p : ℝ)⁻¹)) ^ p = Desingularization.NonarchimedeanAnalysis.supNorm f :=
    Real.rpow_inv_natCast_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) hp.ne_zero
  have hle : Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.frobeniusRootComponent f K) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f ^ ((p : ℝ)⁻¹) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hr0 fun J => by
    refine le_of_pow_le_pow_left₀ hp.ne_zero hr0 ?_
    rw [hr, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.coeff_frobeniusRootComponent, ← norm_pow]
    have : ((frobeniusEquiv P p).symm (coeff (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.toExponent K + p • J) f)) ^ p
        = coeff (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.toExponent K + p • J) f := by
      have := (frobeniusEquiv P p).apply_symm_apply (coeff (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.toExponent K + p • J) f)
      rwa [frobeniusEquiv_apply, frobenius_def] at this
    rw [this]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf _
  exact (pow_le_pow_left₀ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) hle p).trans hr.le

end

section
variable {p : ℕ} [Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CompleteSpace P] [CharP P p] [PerfectRing P p] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

noncomputable def taylorDisplacement (δ : Fin j → G.O) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E :=
  fun m => G.taylor (G.ψ (δ m)) - C (G.ψ (G.u m))

lemma taylor_isBounded (x : G.E) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G.taylor x) := ⟨‖x‖, G.norm_coeff_taylor_le x⟩

lemma supN_taylor_le_norm (x : G.E) : Desingularization.NonarchimedeanAnalysis.supNorm (G.taylor x) ≤ ‖x‖ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg x) (G.norm_coeff_taylor_le x)

lemma norm_psi_sub_psi_coordinate_eq_supNorm (δ : Fin j → G.O) (m : Fin j) :
    ‖G.ψ (δ m) - G.ψ (G.u m)‖ = Desingularization.NonarchimedeanAnalysis.supNorm ((δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - X m) := by
  rw [← map_sub, G.iso, ← G.u_eq m]; rfl

lemma admissible_taylorDisplacement (δ : Fin j → G.O) {ρ : ℝ} (hρ1 : ρ ≤ 1) (hδ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm ((δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - X m) ≤ ρ) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (taylorDisplacement G δ) := fun m => by
  have hc : ‖constantCoeff (taylorDisplacement G δ m)‖ ≤ ρ := by
    rw [taylorDisplacement, map_sub, G.constantCoeff_taylor, constantCoeff_C, norm_psi_sub_psi_coordinate_eq_supNorm]; exact hd m
  refine ⟨fun I => ?_, hc⟩
  by_cases hI : I = 0
  · subst hI; rw [coeff_zero_eq_constantCoeff_apply]; exact hc.trans hρ1
  · rw [taylorDisplacement, map_sub, coeff_C, if_neg hI, sub_zero]
    exact (G.norm_coeff_taylor_le _ I).trans (by rw [G.iso]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hδ m))

noncomputable def compTaylorRingHom (T : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E) {ρ : ℝ} (hT : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ T) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    G.O →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E where
  toFun f := Desingularization.NonarchimedeanAnalysis.Polydisc.comp T (G.taylor (G.ψ f))
  map_one' := by simp only [map_one]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_one T
  map_mul' f g := by
    simp only [map_mul]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_mul hT hρ0 hρ1 (taylor_isBounded G _) (taylor_isBounded G _)
  map_zero' := by simp only [map_zero]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero T
  map_add' f g := by
    simp only [map_add]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hT hρ0 hρ1 (taylor_isBounded G _) (taylor_isBounded G _)

noncomputable def compBoundedRingHom (δ : Fin j → G.O) {ρ : ℝ} (hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (fun m => (δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)))
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) : G.O →+* G.O where
  toFun f := ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => (δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) f,
    (G.O_eq _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA hρ0 hρ1.le ((G.O_eq _).1 f.2))⟩
  map_one' := Subtype.ext (show Desingularization.NonarchimedeanAnalysis.Polydisc.comp _ (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 1 from Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_one _)
  map_mul' f g := Subtype.ext (show Desingularization.NonarchimedeanAnalysis.Polydisc.comp _ ((f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp _ (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * Desingularization.NonarchimedeanAnalysis.Polydisc.comp _ (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    from Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_mul hA hρ0 hρ1 ((G.O_eq _).1 f.2) ((G.O_eq _).1 g.2))
  map_zero' := Subtype.ext (show Desingularization.NonarchimedeanAnalysis.Polydisc.comp _ (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 from Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero _)
  map_add' f g := Subtype.ext (show Desingularization.NonarchimedeanAnalysis.Polydisc.comp _ ((f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) + (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp _ (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) + Desingularization.NonarchimedeanAnalysis.Polydisc.comp _ (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    from Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hA hρ0 hρ1 ((G.O_eq _).1 f.2) ((G.O_eq _).1 g.2))

lemma compBoundedRingHom_coordinate (δ : Fin j → G.O) {ρ : ℝ} (hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (fun m => (δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)))
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (m : Fin j) : compBoundedRingHom G δ hA hρ0 hρ1 (G.u m) = δ m :=
  Subtype.ext (by
    show Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => (δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ((G.u m : G.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = (δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    rw [G.u_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X])

end

end Desingularization.SemistableReduction.UniversalPolydiscs.RecenteredComposition

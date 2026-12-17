import Desingularization.SemistableReduction.TaylorPolydiscs.TaylorComposition
import Desingularization.SemistableReduction.TaylorPolydiscs.TupleConjugation
import Desingularization.SemistableReduction.TaylorPolydiscs.TaylorShift
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.RecenteredComposition
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {p : ℕ} [Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def taylorDeck (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (δ : Fin j → G.O) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E :=
  fun m => G.taylor (G.ψ (δ m)) - C (G.ψ (G.u m))

lemma taylorDeck_sub_X (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (δ : Fin j → G.O) (m : Fin j) :
    taylorDeck G δ m - X m = G.taylor (G.ψ (δ m - G.u m)) := by
  rw [taylorDeck, map_sub, map_sub, G.taylor_coordinate]; ring

lemma norm_psi_sub_eq_supN_sub_X (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (δ : Fin j → G.O) (m : Fin j) :
    ‖G.ψ (δ m - G.u m)‖ = Desingularization.NonarchimedeanAnalysis.supNorm ((δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - X m) := by
  rw [G.iso]
  congr 1
  rw [Subalgebra.coe_sub, G.u_eq]

lemma isBdd_and_supN_taylorDeck_sub_X_le (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (δ : Fin j → G.O) {ρ : ℝ}
    (hdisp : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm ((δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - X m) ≤ ρ) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (taylorDeck G δ m - X m) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (taylorDeck G δ m - X m) ≤ ρ := by
  rw [taylorDeck_sub_X]
  have h := norm_psi_sub_eq_supN_sub_X G δ m
  refine ⟨isBounded_taylor G _, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _).trans (hdisp m)) fun I => ?_⟩
  exact (G.norm_coeff_taylor_le _ I).trans (h ▸ hdisp m)

lemma cmp_taylorDeck_taylor_eq [CompleteSpace P] [CharP P p] [PerfectRing P p] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (δ : Fin j → G.O)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hint : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (hdisp : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm ((δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - X m) ≤ ρ) (f : G.O)
    (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => (δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = f) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (taylorDeck G δ) (G.taylor (G.ψ f)) = G.taylor (G.ψ f) :=
  taylor_comp G δ hρ0 hρ1 hint hdisp f f hf.symm

variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma map_taylorDeck (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (δ : Fin j → G.O) (ξ : G.E →+* Q) (m : Fin j) :
    map ξ (taylorDeck G δ m) = map ξ (G.taylor (G.ψ (δ m))) - C (ξ (G.ψ (G.u m))) := by
  rw [taylorDeck, map_sub, map_C]

lemma isBdd_and_supN_map_taylorDeck_sub_X_le (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (δ : Fin j → G.O) (ξ : G.E →+* Q) (hξ : ∀ x, ‖ξ x‖ = ‖x‖)
    {ρ : ℝ} (hdisp : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm ((δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - X m) ≤ ρ) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map ξ (taylorDeck G δ m) - X m) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (map ξ (taylorDeck G δ m) - X m) ≤ ρ := by
  have e : map ξ (taylorDeck G δ m) - X m = map ξ (taylorDeck G δ m - X m) := by rw [map_sub, map_X]
  rw [e, supNorm_map ξ hξ]
  exact ⟨isBounded_map ξ hξ (isBdd_and_supN_taylorDeck_sub_X_le G δ hdisp m).1, (isBdd_and_supN_taylorDeck_sub_X_le G δ hdisp m).2⟩

lemma cmp_map_taylorDeck_map_taylor_eq [CompleteSpace P] [CharP P p] [PerfectRing P p] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)
    (δ : Fin j → G.O) (ξ : G.E →+* Q) (hξ : ∀ x, ‖ξ x‖ = ‖x‖) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hint : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (hdisp : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm ((δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - X m) ≤ ρ) (f : G.O)
    (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => (δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = f) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => map ξ (taylorDeck G δ m)) (map ξ (G.taylor (G.ψ f))) = map ξ (G.taylor (G.ψ f)) := by
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (taylorDeck G δ) :=
    (isAutomorphism_of_supNorm_sub_X_lt_one hρ1 (fun m => (isBdd_and_supN_taylorDeck_sub_X_le G δ hdisp m).1) fun m => (isBdd_and_supN_taylorDeck_sub_X_le G δ hdisp m).2).2
  rw [← map_comp ξ hξ hA hρ0 hρ1 (isBounded_taylor G _), cmp_taylorDeck_taylor_eq G δ hρ0 hρ1 hint hdisp f hf]

lemma eq_of_psi_eq (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) {a b : G.O} (h : G.ψ a = G.ψ b) : a = b := by
  have h1 : ‖G.ψ (a - b)‖ = 0 := by rw [map_sub, h, sub_self, norm_zero]
  rw [G.iso] at h1
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs ((a - b : G.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := (G.O_eq _).mp (a - b).2
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero hb h1
  exact sub_eq_zero.1 (Subtype.ext (by simpa using this))

lemma eq_of_map_taylorDeck_eq (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (ξ : G.E →+* Q) {δ δ' : Fin j → G.O}
    (h : ∀ m, map ξ (taylorDeck G δ m) = map ξ (taylorDeck G δ' m)) : δ = δ' := by
  funext m
  have h1 := congrArg constantCoeff (h m)
  simp only [constantCoeff_map, taylorDeck, map_sub, G.constantCoeff_taylor, constantCoeff_C, sub_left_inj] at h1
  exact eq_of_psi_eq G (ξ.injective h1)

end

end Desingularization.SemistableReduction.UniversalPolydiscs.RecenteredComposition

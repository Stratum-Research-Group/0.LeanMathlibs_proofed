import Desingularization.LogResolution.IsometricExtensions.TaylorSubstCommutation
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

universe u
namespace Desingularization.LogResolution.FiberSystems.DeckSetTranslation
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {p : ℕ} [Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CompleteSpace P] [CharP P p] [PerfectRing P p] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)
  {δ : Fin j → G.O} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
  (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm ((δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - X m) ≤ ρ)
include hρ0 hρ1 hδ hd

lemma isCoeffBoundedPow_supNorm_taylorThenSubstDeck_sub (N : ℕ) : ∀ f : G.O,
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ (Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (p ^ N) (taylorThenSubstDeck G hρ0 hρ1 hδ hd f - substThenTaylor G hρ0 hρ1 hδ hd f) := by
  have hp := (Fact.out : p.Prime)
  haveI := Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.charP_field G
  haveI : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E) p := charP_of_injective_ringHom (f := (C : G.E →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E))
    (fun a b h => by simpa using congrArg (constantCoeff (σ := Fin j) (R := G.E)) h) p
  induction N with
  | zero => intro f; simpa using isCoeffBoundedPow_taylorThenSubstDeck_sub_substThenTaylor G hρ0 hρ1 hδ hd f
  | succ N ih =>
    intro f
    have hfb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := (G.O_eq _).1 f.2
    have e : taylorThenSubstDeck G hρ0 hρ1 hδ hd f - substThenTaylor G hρ0 hρ1 hδ hd f =
        ∑ K : Fin j → Fin p, substThenTaylor G hρ0 hρ1 hδ hd (∏ m, G.u m ^ (K m : ℕ)) *
          (taylorThenSubstDeck G hρ0 hρ1 hδ hd ⟨Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.frobeniusRootComponent (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) K, (G.O_eq _).mpr (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.hasBoundedCoeffs_frobeniusRootComponent hfb K)⟩ -
            substThenTaylor G hρ0 hρ1 hδ hd ⟨Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.frobeniusRootComponent (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) K, (G.O_eq _).mpr (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.hasBoundedCoeffs_frobeniusRootComponent hfb K)⟩) ^ p := by
      conv_lhs => rw [Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.eq_sum_prod_coordinate_pow_mul_pow G f]
      rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun K _ => ?_
      rw [map_mul, map_mul, map_pow, map_pow, taylorThenSubstDeck_prod_coordinate_pow_eq G hρ0 hρ1 hδ hd, ← mul_sub, sub_pow_char]
    rw [e]
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow.sum (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) hρ0 _ _ fun K _ => ?_
    have hgb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.frobeniusRootComponent (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) K) := Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.hasBoundedCoeffs_frobeniusRootComponent hfb K
    have h1 := isCoeffBoundedPow_substThenTaylor_prod_coordinate_pow G hρ0 hρ1 hδ hd K
    have h2 := (ih ⟨Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.frobeniusRootComponent (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) K, (G.O_eq _).mpr hgb⟩).pow hρ0 hρ1.le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) p
    have h3 := h1.mul h2 hρ0 hρ1.le zero_le_one (pow_nonneg (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) p)
    rw [one_mul, zero_add, ← pow_succ] at h3
    refine h3.mono_const hρ0 ?_
    show Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.frobeniusRootComponent (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) K) ^ p ≤ _
    rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pow hgb p]; exact supNorm_frobeniusRootComponent_pow_le hfb K

lemma taylorThenSubstDeck_eq_substThenTaylor (f : G.O) : taylorThenSubstDeck G hρ0 hρ1 hδ hd f = substThenTaylor G hρ0 hρ1 hδ hd f := by
  have hp := (Fact.out : p.Prime)
  rw [← sub_eq_zero]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_forall_isCoeffBoundedPow (C := Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (fun N => ?_) hρ0 hρ1
  exact (isCoeffBoundedPow_supNorm_taylorThenSubstDeck_sub G hρ0 hρ1 hδ hd N f).antitone_exponent hρ0 hρ1.le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
    (Nat.lt_pow_self hp.one_lt).le

end

end Desingularization.LogResolution.FiberSystems.DeckSetTranslation

import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.ClosedBallPoints
open MvPowerSeries

universe u

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FrobeniusPowerSeries
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DerivationExpansions

variable {n p : ℕ} [hp : Fact p.Prime] {P : Type u} [NormedField P] [IsUltrametricDist P] [CharP P p]
  [IsAlgClosed P] {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CharP Q p] [PerfectRing Q p]
  {c : Fin n → series n P} {O : Subalgebra P (series n P)}
  (hO : ∀ f, f ∈ O ↔ IsBounded f) (hc : UniversalSplitting.ComparisonInjective c) (e : ℕ)
  (hroot : ∀ f : series n P, IsBounded f → ∃ g : series n P, IsBounded g ∧ f ^ p ^ e = subst c g) (ξ : O →+* Q)

noncomputable def galoisOrbit {d : ℕ} (bas : Fin d → O) (J : Fin n → Fin p) (i : Fin d) : O :=
  (∏ m, stalk hO m ^ (J m : ℕ)) * bas i ^ p

include hc in
lemma eval_point_eq {d : ℕ} (bas : Fin d → O) (J : Fin n → Fin p) (i : Fin d) :
    comparisonMapLift hO hc e hroot ξ (galoisOrbit hO bas J i) =
      DerivationExpansions.monomial (fun m => comparisonMapLift hO hc e hroot ξ (stalk hO m)) J * comparisonMapLift hO hc e hroot ξ (bas i) ^ p := by
  simp only [galoisOrbit, map_mul, map_prod, map_pow, DerivationExpansions.monomial]

include hc in
lemma norm_point_le (hξ : ∀ f : O, ‖ξ f‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : series n P)) (m : Fin n) :
    ‖comparisonMapLift hO hc e hroot ξ (stalk hO m)‖ = 1 := by
  rw [linearMap_bijective hO hc e hroot ξ hξ]
  exact supNorm_X m

include hc e hroot in
lemma supNorm_subst_le (hξ : ∀ f : O, ‖ξ f‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : series n P)) {d : ℕ} (bas : Fin d → O)
    (hint : ∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (bas i : series n P) ≤ 1) (J : Fin n → Fin p) (i : Fin d) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (galoisOrbit hO bas J i : series n P) ≤ 1 := by
  rw [← linearMap_bijective hO hc e hroot ξ hξ, eval_point_eq hO hc e hroot ξ, norm_mul, norm_pow]
  have h1 := norm_monotone (z := fun m => comparisonMapLift hO hc e hroot ξ (stalk hO m))
    (fun m => (norm_point_le hO hc e hroot ξ hξ m).le) J
  have h2 : ‖comparisonMapLift hO hc e hroot ξ (bas i)‖ ≤ 1 := by
    rw [linearMap_bijective hO hc e hroot ξ hξ]
    exact hint i
  exact mul_le_one₀ h1 (by positivity) (pow_le_one₀ (norm_nonneg _) h2)

include hc in
theorem exists_radius (hξ : ∀ f : O, ‖ξ f‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : series n P)) {d : ℕ} (bas : Fin d → O)
    (hint : ∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (bas i : series n P) ≤ 1)
    (hdec : ∀ f : series n P, IsBounded f → ∃ a : Fin d → series n P, (∀ i, IsBounded (a i)) ∧
      f = ∑ i, subst c (a i) * (bas i : series n P))
    (hort : ∀ a : Fin d → series n P, (∀ i, IsBounded (a i)) →
      ∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (a i) ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ i', subst c (a i') * (bas i' : series n P))) :
    ∃ ρ : (Fin n → Fin p) → Fin d → Fin d → (Fin n → Fin p) → Q,
      (∀ J i i' I, ρ J i i' I ∈ ξ.range) ∧ (∀ J i i' I, ‖ρ J i i' I‖ ≤ 1) ∧
      ∀ J i, DerivationExpansions.monomial (fun m => comparisonMapLift hO hc e hroot ξ (stalk hO m)) J * comparisonMapLift hO hc e hroot ξ (bas i) ^ p =
        ∑ i', (∑ I, DerivationExpansions.monomial (fun m => ξ (stalk hO m)) I * ρ J i i' I ^ p) *
          comparisonMapLift hO hc e hroot ξ (bas i') := by
  have key : ∀ (J : Fin n → Fin p) (i : Fin d), ∃ ρ' : Fin d → (Fin n → Fin p) → O,
      (∀ i' I, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (ρ' i' I : series n P) ≤ 1) ∧
      DerivationExpansions.monomial (fun m => comparisonMapLift hO hc e hroot ξ (stalk hO m)) J * comparisonMapLift hO hc e hroot ξ (bas i) ^ p =
        ∑ i', (∑ I, DerivationExpansions.monomial (fun m => ξ (stalk hO m)) I * ξ (ρ' i' I) ^ p) *
          comparisonMapLift hO hc e hroot ξ (bas i') := by
    intro J i
    have hg1 := supNorm_subst_le hO hc e hroot ξ hξ bas hint J i
    obtain ⟨α, hα, hgα⟩ := hdec (galoisOrbit hO bas J i) ((hO _).1 (galoisOrbit hO bas J i).2)
    have hαb : ∀ i', Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (α i') ≤ 1 := fun i' =>
      (hort α hα i').trans (by rw [← hgα]; exact hg1)
    let αO : Fin d → O := fun i' => ⟨α i', (hO _).2 (hα i')⟩
    choose r hr hre using fun i' => exists_splitting_map hO ξ (αO i')
    refine ⟨r, fun i' I => ?_, ?_⟩
    · have h := (hr i' I).trans (hαb i')
      exact (pow_le_one_iff_of_nonneg (supNorm_nonneg _) hp.out.ne_zero).1 h
    · rw [← eval_point_eq hO hc e hroot ξ bas J i]
      have hsum : galoisOrbit hO bas J i = ∑ i', subringOfStalk hO hc (αO i') * bas i' := by
        apply Subtype.ext
        rw [hgα, AddSubmonoidClass.coe_finsetSum]
        rfl
      rw [hsum, map_sum]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [map_mul, linearMap_C hO hc e hroot ξ (αO i') (subringOfStalk hO hc (αO i')) rfl, hre]
  choose ρ' hρ1 hρe using key
  refine ⟨fun J i i' I => ξ (ρ' J i i' I), fun J i i' I => ⟨_, rfl⟩, fun J i i' I => ?_, hρe⟩
  rw [hξ]
  exact hρ1 J i i' I

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FrobeniusPowerSeries

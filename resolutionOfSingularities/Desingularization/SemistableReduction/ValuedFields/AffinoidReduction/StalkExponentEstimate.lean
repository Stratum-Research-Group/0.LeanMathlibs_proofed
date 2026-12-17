import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.BoundedDecomposition
open MvPowerSeries

universe u

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FrobeniusPowerSeries
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DerivationExpansions

variable {n p : ℕ} [hp : Fact p.Prime] {P : Type u} [NormedField P] [IsUltrametricDist P] [CharP P p]
  {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CharP Q p] [PerfectRing Q p]
  {c : Fin n → series n P} {O : Subalgebra P (series n P)}
  (hO : ∀ f, f ∈ O ↔ IsBounded f) (hc : UniversalSplitting.ComparisonInjective c) (e : ℕ)
  (hroot : ∀ f : series n P, IsBounded f → ∃ g : series n P, IsBounded g ∧ f ^ p ^ e = subst c g) (ξ : O →+* Q)

noncomputable def subringOfStalk (a : O) : O := ⟨subst c (a : series n P), (hO _).2 (hasBoundedCoeffs_subst hc ((hO a).1 a.2))⟩

include hO hc in
theorem first_estimate {d : ℕ} (bas : Fin d → O)
    (hdec : ∀ f : series n P, IsBounded f → ∃ a : Fin d → series n P, (∀ i, IsBounded (a i)) ∧
      f = ∑ i, subst c (a i) * (bas i : series n P)) (f : O) :
    ∃ a : Fin d → O, comparisonMapLift hO hc e hroot ξ f = ∑ i, ξ (a i) * comparisonMapLift hO hc e hroot ξ (bas i) := by
  obtain ⟨a, ha, hf⟩ := hdec f ((hO f).1 f.2)
  let a' : Fin d → O := fun i => ⟨a i, (hO _).2 (ha i)⟩
  refine ⟨a', ?_⟩
  have : f = ∑ i, subringOfStalk hO hc (a' i) * bas i := by
    apply Subtype.ext
    rw [hf, AddSubmonoidClass.coe_finsetSum]
    rfl
  rw [this, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, linearMap_C hO hc e hroot ξ (a' i) (subringOfStalk hO hc (a' i)) rfl]

noncomputable def stalk (m : Fin n) : O := ⟨X m, (hO _).2 (hasBoundedCoeffs_X m)⟩

omit [IsUltrametricDist Q] [PerfectRing Q p] in
include hO in
lemma map_series {q : ℕ} (h : (Fin n → Fin q) → O) (hF : FrobeniusPowerField q (fun K => (h K : series n P)) ∈ O) :
    ξ ⟨FrobeniusPowerField q (fun K => (h K : series n P)), hF⟩ = ∑ K, DerivationExpansions.monomial (fun m => ξ (stalk hO m)) K * ξ (h K) ^ q := by
  have : (⟨FrobeniusPowerField q (fun K => (h K : series n P)), hF⟩ : O) = ∑ K, (∏ m, stalk hO m ^ (K m : ℕ)) * h K ^ q := by
    apply Subtype.ext
    simp [FrobeniusPowerField, mulXPow, stalk, AddSubmonoidClass.coe_finsetSum, SubmonoidClass.coe_finsetProd]
  rw [this, map_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  simp [DerivationExpansions.monomial, map_prod]

omit [IsUltrametricDist Q] [PerfectRing Q p] in
lemma exponent_bound (N : Subfield Q) (zN : Fin n → N) (hz : IsOrthogonalBasis p zN) (e : ℕ)
    (ℓ : (Fin n → Fin (p ^ e)) → Q) (hℓ : ∀ K, ℓ K ∈ N) (K : Fin n → Fin (p ^ e)) :
    ‖ℓ K‖ ^ p ^ e ≤ ‖∑ K', DerivationExpansions.monomial (fun m => (zN m : Q)) K' * ℓ K' ^ p ^ e‖ := by
  let ℓN : (Fin n → Fin (p ^ e)) → N := fun K => ⟨ℓ K, hℓ K⟩
  let xN : N := ∑ K, DerivationExpansions.monomial zN K * ℓN K ^ p ^ e
  have hx : (xN : Q) = ∑ K', DerivationExpansions.monomial (fun m => (zN m : Q)) K' * ℓ K' ^ p ^ e := by
    simp [xN, ℓN, DerivationExpansions.monomial]
  obtain ⟨b, hb, hbn⟩ := exists_expansion hz e xN
  have hbl := expansion_unique hz e b ℓN hb.symm
  rw [← hx]
  have h1 : ‖ℓ K‖ = ‖b K‖ := by rw [hbl]; rfl
  rw [h1]
  exact hbn K

omit [IsUltrametricDist Q] in
include hc in
theorem coeff_bound [IsAlgClosed P] (hξ : ∀ f : O, ‖ξ f‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : series n P)) {d : ℕ} (bas : Fin d → O)
    (hint : ∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (bas i : series n P) ≤ 1) :
    ∃ h : Fin d → (Fin n → Fin (p ^ e)) → O, (∀ i K, ‖ξ (h i K)‖ ≤ 1) ∧
      ∀ i, comparisonMapLift hO hc e hroot ξ (bas i) ^ p ^ e =
        ∑ K, DerivationExpansions.monomial (fun m => ξ (stalk hO m)) K * ξ (h i K) ^ p ^ e := by
  have hq : p ^ e ≠ 0 := (pow_pos hp.out.pos _).ne'
  have key : ∀ i, ∃ h' : (Fin n → Fin (p ^ e)) → series n P, (∀ K, IsBounded (h' K)) ∧
      (GaloisSubgroup hO e hroot (bas i) : series n P) = FrobeniusPowerField (p ^ e) h' := fun i =>
    exists_series e ((hO _).1 (GaloisSubgroup hO e hroot (bas i)).2)
  choose h' hb hF using key
  refine ⟨fun i K => ⟨h' i K, (hO _).2 (hb i K)⟩, fun i K => ?_, fun i => ?_⟩
  · rw [hξ]
    have h1 := supNorm_pow_le e (hb i) K
    rw [← hF i, ← supNorm_subst hc ((hO _).1 (GaloisSubgroup hO e hroot (bas i)).2), ← series_spec,
      supNorm_pow ((hO _).1 (bas i).2)] at h1
    have h2 : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (h' i K) ^ p ^ e ≤ 1 :=
      h1.trans (pow_le_one₀ (supNorm_nonneg _) (hint i))
    exact (pow_le_one_iff_of_nonneg (supNorm_nonneg _) hq).1 h2
  · rw [linearMap_apply, linearMap_pow]
    have hmem : FrobeniusPowerField (p ^ e) (fun K => ((⟨h' i K, (hO _).2 (hb i K)⟩ : O) : series n P)) ∈ O := by
      rw [← hF i]; exact (GaloisSubgroup hO e hroot (bas i)).2
    rw [← map_series hO ξ _ hmem]
    congr 1
    exact Subtype.ext (hF i)

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FrobeniusPowerSeries

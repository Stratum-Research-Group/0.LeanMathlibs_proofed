import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.SplittingSubfield
open MvPowerSeries

universe u

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FrobeniusPowerSeries
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DerivationExpansions

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

theorem exists_elimination (R : Subring Q) {ρ κ : Type} [Fintype ρ] [Fintype κ] (A : ρ → κ → Q)
    (hR : ∀ i K, A i K ∈ R) (h1 : ∀ i K, ‖A i K‖ ≤ 1)
    (hyp : ∀ c : ρ → Q, (∀ i, c i ∈ R) → ∀ i, ∃ K, ‖c i‖ ≤ ‖∑ i', c i' * A i' K‖)
    (c : ρ → Q) (i : ρ) : ∃ K, ‖c i‖ ≤ ‖∑ i', c i' * A i' K‖ := by
  let eq := (Fintype.equivFin ρ).symm
  have hs : ∀ (c : ρ → Q) K, ∑ i', c i' * A i' K = ∑ i', c (eq i') * A (eq i') K := fun c K =>
    (eq.sum_comp (fun i' => c i' * A i' K)).symm
  obtain ⟨K, hK⟩ := elim R _ (fun i K => A (eq i) K) (fun i K => hR _ K) (fun i K => h1 _ K)
    (fun c' hc' i => by
      obtain ⟨K, hK⟩ := hyp (fun j => c' (eq.symm j)) (fun j => hc' _) (eq i)
      refine ⟨K, ?_⟩
      rw [hs] at hK; simpa using hK) (fun j => c (eq j)) (eq.symm i)
  refine ⟨K, ?_⟩
  rw [hs]; simpa using hK

lemma exists_le_norm_sum {κ : Type} [Fintype κ] [Nonempty κ] (f : κ → Q) :
    ∃ K, ‖∑ K', f K'‖ ≤ ‖f K‖ := by
  obtain ⟨K, -, hK⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (Finset.univ_nonempty (α := κ)) f
  exact ⟨K, hK⟩

end

variable {n p : ℕ} [hp : Fact p.Prime] {Q : Type u} [NormedField Q] [CharP Q p]

lemma exists_norm_bound (N : Subfield Q) (zN : Fin n → N) (hz : IsOrthogonalBasis p zN)
    (ℓ : (Fin n → Fin p) → Q) (hℓ : ∀ K, ℓ K ∈ N) (K : Fin n → Fin p) :
    ‖ℓ K‖ ^ p ≤ ‖∑ K', DerivationExpansions.monomial (fun m => (zN m : Q)) K' * ℓ K' ^ p‖ := by
  have h := (hz.2 (fun K => ⟨ℓ K, hℓ K⟩) K).1
  have e : ((∑ I, (∏ m, zN m ^ (I m : ℕ)) * (⟨ℓ I, hℓ I⟩ : N) ^ p : N) : Q) =
      ∑ K', DerivationExpansions.monomial (fun m => (zN m : Q)) K' * ℓ K' ^ p := by
    simp [DerivationExpansions.monomial]
  rw [← e]; exact h

lemma exists_of_norm_bound (N : Subfield Q) (zN : Fin n → N) (hz : IsOrthogonalBasis p zN) (x : Q) (hx : x ∈ N) :
    ∃ a : (Fin n → Fin p) → Q, (∀ I, a I ∈ N) ∧
      x = ∑ I, DerivationExpansions.monomial (fun m => (zN m : Q)) I * a I ^ p := by
  obtain ⟨a, ha⟩ := hz.1 ⟨x, hx⟩
  refine ⟨fun I => a I, fun I => (a I).2, ?_⟩
  have := congrArg (fun y : N => (y : Q)) ha
  simpa [DerivationExpansions.monomial] using this

lemma norm_variable_le (N : Subfield Q) (zN : Fin n → N) (hz : IsOrthogonalBasis p zN) (m : Fin n) :
    ‖(zN m : Q)‖ ≤ 1 := (hz.2 0 (fun _ => ⟨0, hp.out.pos⟩)).2 m

lemma norm_monotone {z : Fin n → Q} (hz : ∀ m, ‖z m‖ ≤ 1) {q : ℕ} (K : Fin n → Fin q) :
    ‖DerivationExpansions.monomial z K‖ ≤ 1 := by
  unfold DerivationExpansions.monomial; rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun m _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hz m)

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CharP P p] [IsAlgClosed P]
  {O : Subalgebra P (series n P)} (hO : ∀ f, f ∈ O ↔ IsBounded f)

include hO in
theorem exists_splitting_map (φ : O →+* Q) (g : O) :
    ∃ r : (Fin n → Fin p) → O, (∀ J, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (r J : series n P) ^ p ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (g : series n P)) ∧
      φ g = ∑ J, DerivationExpansions.monomial (fun m => φ (stalk hO m)) J * φ (r J) ^ p := by
  obtain ⟨a, ha, hg⟩ := SeriesExpansion.exists_series (p := p) ((hO g).1 g.2)
  refine ⟨fun J => ⟨a J, (hO _).2 (ha J)⟩, fun J => ?_, ?_⟩
  · have := SeriesExpansion.sup_pow_le_series ha J
    rw [← hg] at this; exact this
  · have hmem : FrobeniusPowerField p (fun K => ((⟨a K, (hO _).2 (ha K)⟩ : O) : series n P)) ∈ O := by
      have : FrobeniusPowerField p (fun K => ((⟨a K, (hO _).2 (ha K)⟩ : O) : series n P)) = g := hg.symm
      rw [this]; exact g.2
    rw [← map_series hO φ _ hmem]
    congr 1
    exact Subtype.ext hg
end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FrobeniusPowerSeries

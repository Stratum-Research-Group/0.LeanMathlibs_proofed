import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.SeriesSumExpansion
open MvPowerSeries

universe u

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FrobeniusPowerSeries
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DerivationExpansions

variable {n p : ℕ} [hp : Fact p.Prime] {P : Type u} [NormedField P] [IsUltrametricDist P] [CharP P p]
  [IsAlgClosed P] {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CharP Q p] [PerfectRing Q p]
  {c : Fin n → series n P} {O : Subalgebra P (series n P)}
  (hO : ∀ f, f ∈ O ↔ IsBounded f) (hc : UniversalSplitting.ComparisonInjective c) (e : ℕ)
  (hroot : ∀ f : series n P, IsBounded f → ∃ g : series n P, IsBounded g ∧ f ^ p ^ e = subst c g) (ξ : O →+* Q)

include hc in
theorem bound_of_mem_ball (hξ : ∀ f : O, ‖ξ f‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : series n P)) (N : Subfield Q) (hξN : ∀ f, ξ f ∈ N)
    (zN : Fin n → N) (hz : IsOrthogonalBasis p zN) (hzX : ∀ m, (zN m : Q) = ξ (stalk hO m))
    {d : ℕ} (bas : Fin d → O) (hint : ∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (bas i : series n P) ≤ 1)
    (hdec : ∀ f : series n P, IsBounded f → ∃ a : Fin d → series n P, (∀ i, IsBounded (a i)) ∧
      f = ∑ i, subst c (a i) * (bas i : series n P))
    (hort : ∀ a : Fin d → series n P, (∀ i, IsBounded (a i)) →
      ∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (a i) ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ i', subst c (a i') * (bas i' : series n P)))
    (hT2 : ∀ cN : Fin d → Q, (∀ i, cN i ∈ N) →
      ∀ i, ‖cN i‖ ≤ ‖∑ i', cN i' * comparisonMapLift hO hc e hroot ξ (bas i')‖)
    (a : (Fin n → Fin p) → Q) (ha : ∀ J, a J ∈ splitting N (fun i => comparisonMapLift hO hc e hroot ξ (bas i)))
    (J0 : Fin n → Fin p) :
    ‖a J0‖ ^ p ≤ ‖∑ J, DerivationExpansions.monomial (fun m => comparisonMapLift hO hc e hroot ξ (stalk hO m)) J * a J ^ p‖ := by
  haveI : Nonempty (Fin n → Fin p) := ⟨fun _ => ⟨0, hp.out.pos⟩⟩
  have hp0 : p ≠ 0 := hp.out.ne_zero
  set bL : Fin d → Q := fun i => comparisonMapLift hO hc e hroot ξ (bas i) with hbL
  set mε : (Fin n → Fin p) → Q := DerivationExpansions.monomial (fun m => comparisonMapLift hO hc e hroot ξ (stalk hO m)) with hmε
  set mz : (Fin n → Fin p) → Q := DerivationExpansions.monomial (fun m => ξ (stalk hO m)) with hmz
  obtain ⟨ρ, hρR, hρ1, hρ⟩ := exists_radius hO hc e hroot ξ hξ bas hint hdec hort
  have hbL1 : ∀ i, ‖bL i‖ ≤ 1 := fun i => by
    rw [hbL]; simp only; rw [linearMap_bijective hO hc e hroot ξ hξ]; exact hint i
  have hz1 : ∀ m, ‖ξ (stalk hO m)‖ ≤ 1 := fun m => by rw [← hzX]; exact norm_variable_le N zN hz m
  let A : (Fin n → Fin p) × Fin d → Fin d × (Fin n → Fin p) → Q := fun r col => ρ r.1 r.2 col.1 col.2
  let ℓ : ((Fin n → Fin p) × Fin d → Q) → Fin d × (Fin n → Fin p) → Q :=
    fun cv col => ∑ r, cv r * A r col
  let Xc : ((Fin n → Fin p) × Fin d → Q) → Q := fun cv => ∑ r, cv r ^ p * (mε r.1 * bL r.2 ^ p)
  have hId : ∀ cv : (Fin n → Fin p) × Fin d → Q, Xc cv = ∑ i', (∑ I, mz I * ℓ cv (i', I) ^ p) * bL i' := fun cv =>
    subst_X_eq_id bL mε mz ρ hρ cv
  have hii : ∀ cv : (Fin n → Fin p) × Fin d → Q, (∀ r, cv r ∈ N) → ∀ col, ‖ℓ cv col‖ ^ p ≤ ‖Xc cv‖ := by
    intro cv hcv col
    have hℓN : ∀ col, ℓ cv col ∈ N := fun col => N.sum_mem fun r _ => N.mul_mem (hcv r) (by
      obtain ⟨f, hf⟩ := hρR r.1 r.2 col.1 col.2; simp only [A]; rw [← hf]; exact hξN f)
    have hzz : (fun m => (zN m : Q)) = fun m => ξ (stalk hO m) := funext hzX
    have hw : ∀ i', ∑ I, mz I * ℓ cv (i', I) ^ p ∈ N := fun i' => N.sum_mem fun I _ =>
      N.mul_mem (by rw [hmz, ← hzz]; exact N.prod_mem fun m _ => N.pow_mem (zN m).2 _)
        (N.pow_mem (hℓN _) _)
    have h1 := exists_norm_bound N zN hz (fun I => ℓ cv (col.1, I)) (fun I => hℓN _) col.2
    rw [hzz] at h1
    refine h1.trans ?_
    have h2 := hT2 (fun i' => ∑ I, mz I * ℓ cv (i', I) ^ p) hw col.1
    rw [hId]; exact h2
  have hiii : ∀ cv : (Fin n → Fin p) × Fin d → Q, (∀ r, cv r ∈ ξ.range) →
      ∀ r, ∃ col, ‖cv r‖ ≤ ‖∑ r', cv r' * A r' col‖ := by
    intro cv hcv r
    choose f hf using hcv
    let F : O := ∑ r, subringOfStalk hO hc (f r) ^ p * galoisOrbit hO bas r.1 r.2
    have hXF : comparisonMapLift hO hc e hroot ξ F = Xc cv := by
      simp only [F, Xc, map_sum, map_mul, map_pow, linearMap_C hO hc e hroot ξ (f _) (subringOfStalk hO hc (f _)) rfl,
        eval_point_eq hO hc e hroot ξ, hf]
      rfl
    have hG : ∀ J, IsBounded (∑ i, subst c (f (J, i) : series n P) * (bas i : series n P)) := fun J =>
      hasBoundedCoeffs_sum _ _ fun i _ => hasBoundedCoeffs_mul (hasBoundedCoeffs_subst hc ((hO _).1 (f _).2)) ((hO _).1 (bas i).2)
    have hlow : ‖cv r‖ ^ p ≤ ‖Xc cv‖ := by
      rw [← hf r, hξ, ← hXF, linearMap_bijective hO hc e hroot ξ hξ, series_eq_sum hO hc bas f]
      refine (pow_le_pow_left₀ (supNorm_nonneg _)
        (hort (fun i => (f (r.1, i) : series n P)) (fun i => (hO _).1 (f _).2) r.2) p).trans ?_
      exact SeriesExpansion.sup_pow_le_series hG r.1
    have : Nonempty (Fin d) := ⟨r.2⟩
    obtain ⟨i0, hi0⟩ := exists_le_norm_sum (fun i' => (∑ I, mz I * ℓ cv (i', I) ^ p) * bL i')
    obtain ⟨I0, hI0⟩ := exists_le_norm_sum (fun I => mz I * ℓ cv (i0, I) ^ p)
    refine ⟨(i0, I0), ?_⟩
    have hup : ‖Xc cv‖ ≤ ‖ℓ cv (i0, I0)‖ ^ p := by
      rw [hId]
      refine hi0.trans ?_
      rw [norm_mul]
      refine (mul_le_of_le_one_right (norm_nonneg _) (hbL1 i0)).trans (hI0.trans ?_)
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (by positivity) (norm_monotone hz1 I0)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) hp0).1 (hlow.trans hup)
  choose cc hcc hacc using ha
  let cv : (Fin n → Fin p) × Fin d → Q := fun r => cc r.1 r.2
  have hx : ∑ J, mε J * a J ^ p = Xc cv := by
    simp only [Xc, cv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [hacc J, sum_pow_char, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hx, ← norm_pow, hacc J0, sum_pow_char]
  refine norm_sum_le_of_le _ _ (norm_nonneg _) fun i _ => ?_
  obtain ⟨col, hcol⟩ := exists_elimination ξ.range A (fun r col => hρR _ _ _ _) (fun r col => hρ1 _ _ _ _) hiii cv
    (J0, i)
  rw [mul_pow, norm_mul, norm_pow, norm_pow]
  refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) (hbL1 i))).trans ?_
  exact (pow_le_pow_left₀ (norm_nonneg _) hcol p).trans (hii cv (fun r => hcc _ _) col)

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FrobeniusPowerSeries

import Desingularization.SemistableReduction.InitialFrames.MonomialBasisPowerSums
open MvPowerSeries

universe u

namespace Desingularization.SemistableReduction.AffinoidFrames.FrobeniusSubstitution
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

variable {n p : ℕ} [hp : Fact p.Prime] {P : Type u} [NormedField P] [IsUltrametricDist P] [CharP P p]
  [IsAlgClosed P] {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CharP Q p] [PerfectRing Q p]
  {c : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} {O : Subalgebra P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)}
  (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hc : ArtinSchreierDiscs.IsCoeffwiseInjectiveSubst c) (e : ℕ)
  (hroot : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ f ^ p ^ e = subst c g) (ξ : O →+* Q)

include hc in
theorem norm_pow_le_norm_sum_monomial_mul_pow_of_mem_spanSet (hξ : ∀ f : O, ‖ξ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) (N : Subfield Q) (hξN : ∀ f, ξ f ∈ N)
    (zN : Fin n → N) (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p zN) (hzX : ∀ m, (zN m : Q) = ξ (boundedX hO m))
    {d : ℕ} (bas : Fin d → O) (hint : ∀ i, Desingularization.NonarchimedeanAnalysis.supNorm (bas i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ≤ 1)
    (hdec : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ a : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a i)) ∧
      f = ∑ i, subst c (a i) * (bas i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P))
    (hort : ∀ a : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a i)) →
      ∀ i, Desingularization.NonarchimedeanAnalysis.supNorm (a i) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', subst c (a i') * (bas i' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)))
    (hT2 : ∀ cN : Fin d → Q, (∀ i, cN i ∈ N) →
      ∀ i, ‖cN i‖ ≤ ‖∑ i', cN i' * frobeniusRootRingHom hO hc e hroot ξ (bas i')‖)
    (a : (Fin n → Fin p) → Q) (ha : ∀ J, a J ∈ spanSet N (fun i => frobeniusRootRingHom hO hc e hroot ξ (bas i)))
    (J0 : Fin n → Fin p) :
    ‖a J0‖ ^ p ≤ ‖∑ J, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval (fun m => frobeniusRootRingHom hO hc e hroot ξ (boundedX hO m)) J * a J ^ p‖ := by
  haveI : Nonempty (Fin n → Fin p) := ⟨fun _ => ⟨0, hp.out.pos⟩⟩
  have hp0 : p ≠ 0 := hp.out.ne_zero
  set bL : Fin d → Q := fun i => frobeniusRootRingHom hO hc e hroot ξ (bas i) with hbL
  set mε : (Fin n → Fin p) → Q := Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval (fun m => frobeniusRootRingHom hO hc e hroot ξ (boundedX hO m)) with hmε
  set mz : (Fin n → Fin p) → Q := Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval (fun m => ξ (boundedX hO m)) with hmz
  obtain ⟨ρ, hρR, hρ1, hρ⟩ := exists_integral_coeffs_monomial_mul_basis_pow hO hc e hroot ξ hξ bas hint hdec hort
  have hbL1 : ∀ i, ‖bL i‖ ≤ 1 := fun i => by
    rw [hbL]; simp only; rw [norm_frobeniusRootRingHom hO hc e hroot ξ hξ]; exact hint i
  have hz1 : ∀ m, ‖ξ (boundedX hO m)‖ ≤ 1 := fun m => by rw [← hzX]; exact norm_pBasis_le_one N zN hz m
  let A : (Fin n → Fin p) × Fin d → Fin d × (Fin n → Fin p) → Q := fun r col => ρ r.1 r.2 col.1 col.2
  let ℓ : ((Fin n → Fin p) × Fin d → Q) → Fin d × (Fin n → Fin p) → Q :=
    fun cv col => ∑ r, cv r * A r col
  let Xc : ((Fin n → Fin p) × Fin d → Q) → Q := fun cv => ∑ r, cv r ^ p * (mε r.1 * bL r.2 ^ p)
  have hId : ∀ cv : (Fin n → Fin p) × Fin d → Q, Xc cv = ∑ i', (∑ I, mz I * ℓ cv (i', I) ^ p) * bL i' := fun cv =>
    sum_pow_mul_monomial_mul_basis_pow_eq bL mε mz ρ hρ cv
  have hii : ∀ cv : (Fin n → Fin p) × Fin d → Q, (∀ r, cv r ∈ N) → ∀ col, ‖ℓ cv col‖ ^ p ≤ ‖Xc cv‖ := by
    intro cv hcv col
    have hℓN : ∀ col, ℓ cv col ∈ N := fun col => N.sum_mem fun r _ => N.mul_mem (hcv r) (by
      obtain ⟨f, hf⟩ := hρR r.1 r.2 col.1 col.2; simp only [A]; rw [← hf]; exact hξN f)
    have hzz : (fun m => (zN m : Q)) = fun m => ξ (boundedX hO m) := funext hzX
    have hw : ∀ i', ∑ I, mz I * ℓ cv (i', I) ^ p ∈ N := fun i' => N.sum_mem fun I _ =>
      N.mul_mem (by rw [hmz, ← hzz]; exact N.prod_mem fun m _ => N.pow_mem (zN m).2 _)
        (N.pow_mem (hℓN _) _)
    have h1 := norm_pow_le_norm_sum_monomial_mul_pow_prime N zN hz (fun I => ℓ cv (col.1, I)) (fun I => hℓN _) col.2
    rw [hzz] at h1
    refine h1.trans ?_
    have h2 := hT2 (fun i' => ∑ I, mz I * ℓ cv (i', I) ^ p) hw col.1
    rw [hId]; exact h2
  have hiii : ∀ cv : (Fin n → Fin p) × Fin d → Q, (∀ r, cv r ∈ ξ.range) →
      ∀ r, ∃ col, ‖cv r‖ ≤ ‖∑ r', cv r' * A r' col‖ := by
    intro cv hcv r
    choose f hf using hcv
    let F : O := ∑ r, boundedSubst hO hc (f r) ^ p * monomialMulPow hO bas r.1 r.2
    have hXF : frobeniusRootRingHom hO hc e hroot ξ F = Xc cv := by
      simp only [F, Xc, map_sum, map_mul, map_pow, frobeniusRootRingHom_of_eq_subst hO hc e hroot ξ (f _) (boundedSubst hO hc (f _)) rfl,
        frobeniusRootRingHom_monomialMulPow hO hc e hroot ξ, hf]
      rfl
    have hG : ∀ J, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ i, subst c (f (J, i) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) * (bas i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) := fun J =>
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun i _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (isBdd_subst hc ((hO _).1 (f _).2)) ((hO _).1 (bas i).2)
    have hlow : ‖cv r‖ ^ p ≤ ‖Xc cv‖ := by
      rw [← hf r, hξ, ← hXF, norm_frobeniusRootRingHom hO hc e hroot ξ hξ, coe_sum_boundedSubst_pow_mul_monomialMulPow hO hc bas f]
      refine (pow_le_pow_left₀ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
        (hort (fun i => (f (r.1, i) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) (fun i => (hO _).1 (f _).2) r.2) p).trans ?_
      exact Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.supNorm_pow_le_seriesPBasisSum hG r.1
    have : Nonempty (Fin d) := ⟨r.2⟩
    obtain ⟨i0, hi0⟩ := exists_norm_sum_le_norm (fun i' => (∑ I, mz I * ℓ cv (i', I) ^ p) * bL i')
    obtain ⟨I0, hI0⟩ := exists_norm_sum_le_norm (fun I => mz I * ℓ cv (i0, I) ^ p)
    refine ⟨(i0, I0), ?_⟩
    have hup : ‖Xc cv‖ ≤ ‖ℓ cv (i0, I0)‖ ^ p := by
      rw [hId]
      refine hi0.trans ?_
      rw [norm_mul]
      refine (mul_le_of_le_one_right (norm_nonneg _) (hbL1 i0)).trans (hI0.trans ?_)
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (by positivity) (norm_monomial_le_one hz1 I0)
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
  refine norm_sum_le_of_forall_le _ _ (norm_nonneg _) fun i _ => ?_
  obtain ⟨col, hcol⟩ := exists_norm_le_norm_sum_mul_of_forall_subring ξ.range A (fun r col => hρR _ _ _ _) (fun r col => hρ1 _ _ _ _) hiii cv
    (J0, i)
  rw [mul_pow, norm_mul, norm_pow, norm_pow]
  refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) (hbL1 i))).trans ?_
  exact (pow_le_pow_left₀ (norm_nonneg _) hcol p).trans (hii cv (fun r => hcc _ _) col)

end Desingularization.SemistableReduction.AffinoidFrames.FrobeniusSubstitution

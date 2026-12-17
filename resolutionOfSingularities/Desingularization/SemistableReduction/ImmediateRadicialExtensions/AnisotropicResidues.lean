import Desingularization.SemistableReduction.ImmediateRadicialExtensions.RepresentsResidues
open scoped NNReal
open MvPolynomial

set_option synthInstance.maxHeartbeats 200000

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.GaussNormPoints

variable {M : Type u} [NormedField M] [IsUltrametricDist M] {K' : Subfield M} {e : ℕ} {s : Fin e → M}
variable {r : ℕ} {K1 : Subfield M} {β : Fin r → M}
variable {p : ℕ} [Fact p.Prime] [CharP M p]

lemma IsGaussNormPoint.representsResidues_sum_mul_pow_prime_pow (H : IsGaussNormPoint K' s) {N : ℕ} (q : ℕ) (α' : Fin N → M) (hα : ∀ l, ‖α' l‖ ≤ 1)
    (γ : Fin N → Fin r → Fin r → M) (hγ : ∀ l i' j, IsIntegralUnitDenominatorFraction K' s (γ l i' j))
    (hγa : ∀ l i', ‖α' l * β i' ^ p ^ q - ∑ j, β j * γ l i' j‖ < 1)
    (x : Fin N → M) (y : Fin N → Fin r → ResidueFunctionField K' e) (hx : ∀ l, RepresentsResidues K' s β (x l) (y l)) :
    RepresentsResidues K' s β (∑ l, α' l * x l ^ p ^ q)
      (fun j => ∑ l, ∑ i', reduceFraction K' s (γ l i' j) * y l i' ^ p ^ q) := by
  have hD : p ^ q ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have single : ∀ l, RepresentsResidues K' s β (α' l * x l ^ p ^ q)
      (fun j => ∑ i', reduceFraction K' s (γ l i' j) * y l i' ^ p ^ q) := by
    intro l
    obtain ⟨σ, hσ, hn⟩ := hx l
    have term : ∀ i', RepresentsResidues K' s β (α' l * β i' ^ p ^ q * σ i' ^ p ^ q)
        (fun j => reduceFraction K' s (γ l i' j) * y l i' ^ p ^ q) := by
      intro i'
      have hI : ∀ j, IsIntegralUnitDenominatorFraction K' s (γ l i' j * σ i' ^ p ^ q) ∧
          reduceFraction K' s (γ l i' j * σ i' ^ p ^ q) = reduceFraction K' s (γ l i' j) * y l i' ^ p ^ q := by
        intro j
        have h1 := H.reduceFraction_pow (hσ i').1 (p ^ q)
        have h2 := H.reduceFraction_mul (hγ l i' j) h1.1
        exact ⟨h2.1, by rw [h2.2, h1.2, (hσ i').2]⟩
      have base := representsResidues_sum_mul_reduceFraction (β := β) (fun j => (hI j).1)
      have hfun : (fun j => reduceFraction K' s (γ l i' j * σ i' ^ p ^ q)) =
          (fun j => reduceFraction K' s (γ l i' j) * y l i' ^ p ^ q) := funext fun j => (hI j).2
      rw [hfun] at base
      refine representsResidues_of_norm_sub_lt_one base ?_
      have : α' l * β i' ^ p ^ q * σ i' ^ p ^ q - ∑ j, β j * (γ l i' j * σ i' ^ p ^ q) =
          (α' l * β i' ^ p ^ q - ∑ j, β j * γ l i' j) * σ i' ^ p ^ q := by
        rw [sub_mul, Finset.sum_mul]; congr 1; apply Finset.sum_congr rfl; intro j _; ring
      rw [this, norm_mul, norm_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (H.norm_le_one_of_isIntegralUnitDenominatorFraction (hσ i').1))) (hγa l i')
    have hs := H.representsResidues_sum Finset.univ _ _ (fun i' _ => term i')
    have hfun : (∑ i', fun j => reduceFraction K' s (γ l i' j) * y l i' ^ p ^ q) =
        (fun j => ∑ i', reduceFraction K' s (γ l i' j) * y l i' ^ p ^ q) := by
      funext j; rw [Finset.sum_apply]
    rw [hfun] at hs
    refine representsResidues_of_norm_sub_lt_one hs ?_
    have hx' : x l ^ p ^ q = (x l - ∑ i, β i * σ i) ^ p ^ q + ∑ i, β i ^ p ^ q * σ i ^ p ^ q := by
      conv_lhs => rw [show x l = (x l - ∑ i, β i * σ i) + ∑ i, β i * σ i by ring]
      rw [add_pow_char_pow, sum_pow_char_pow]
      congr 1; apply Finset.sum_congr rfl; intro i _; rw [mul_pow]
    have : α' l * x l ^ p ^ q - ∑ i', α' l * β i' ^ p ^ q * σ i' ^ p ^ q =
        α' l * (x l - ∑ i, β i * σ i) ^ p ^ q := by
      rw [hx', mul_add, Finset.mul_sum]
      have : ∑ i, α' l * (β i ^ p ^ q * σ i ^ p ^ q) = ∑ i', α' l * β i' ^ p ^ q * σ i' ^ p ^ q := by
        apply Finset.sum_congr rfl; intro i _; ring
      rw [this]; ring
    rw [this, norm_mul, norm_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (hα l)) (pow_lt_one₀ (norm_nonneg _) hn hD)
  have hs := H.representsResidues_sum Finset.univ _ _ (fun l _ => single l)
  have hfun : (∑ l, fun j => ∑ i', reduceFraction K' s (γ l i' j) * y l i' ^ p ^ q) =
      (fun j => ∑ l, ∑ i', reduceFraction K' s (γ l i' j) * y l i' ^ p ^ q) := by
    funext j; rw [Finset.sum_apply]
  rwa [hfun] at hs

omit [IsUltrametricDist M] [CharP M p] in
lemma residueOrZero_basisMonomial_isPBasis [IsUltrametricDist M] {j : ℕ} (u : Fin j → K') (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) :
    (∀ x : residueField K', ∃ c : (Fin j → Fin p) → residueField K', x = ∑ I, basisMonomial (fun m => residueOrZero K' (u m)) I * c I ^ p) ∧
    (∀ c : (Fin j → Fin p) → residueField K', ∑ I, basisMonomial (fun m => residueOrZero K' (u m)) I * c I ^ p = 0 → c = 0) := by
  classical
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hpn : p ≠ 0 := hp0.ne'
  have hu1 : ∀ m, ‖((u m : K') : M)‖ ≤ 1 := fun m =>
    (hu.2 (fun _ => 0) (fun _ => ⟨0, hp0⟩)).2 m
  set uO : Fin j → valuationSubring K' := fun m => ⟨u m, (mem_valuationSubring_iff K' _).2 (hu1 m)⟩ with huO
  have hr : ∀ m, residueOrZero K' (u m) = IsLocalRing.residue _ (uO m) := fun m => residueOrZero_coe K' (uO m)
  have hsub : ∀ aO : (Fin j → Fin p) → valuationSubring K',
      (valuationSubring K').subtype (∑ I, (∏ m, uO m ^ (I m : ℕ)) * aO I ^ p) =
        ∑ I, (∏ m, u m ^ (I m : ℕ)) * ((aO I : valuationSubring K') : K') ^ p := by
    intro aO; rw [map_sum]; simp only [map_mul, map_prod, map_pow]; rfl
  have hres : ∀ aO : (Fin j → Fin p) → valuationSubring K',
      IsLocalRing.residue _ (∑ I, (∏ m, uO m ^ (I m : ℕ)) * aO I ^ p) =
        ∑ I, basisMonomial (fun m => residueOrZero K' (u m)) I * (IsLocalRing.residue _ (aO I)) ^ p := by
    intro aO; rw [map_sum]; simp only [map_mul, map_prod, map_pow, basisMonomial, hr]
  constructor
  · intro x
    obtain ⟨xO, rfl⟩ := IsLocalRing.residue_surjective x
    obtain ⟨a, ha⟩ := hu.1 (xO : K')
    have hxO : ‖((xO : K') : M)‖ ≤ 1 := (mem_valuationSubring_iff K' _).1 xO.2
    have haI : ∀ I, ‖((a I : K') : M)‖ ≤ 1 := by
      intro I
      have h1 : ‖a I‖ ^ p ≤ ‖(xO : K')‖ := by rw [ha]; exact (hu.2 a I).1
      exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hpn).1 (h1.trans hxO)
    set aO : (Fin j → Fin p) → valuationSubring K' := fun I => ⟨a I, (mem_valuationSubring_iff K' _).2 (haI I)⟩
    have key : xO = ∑ I, (∏ m, uO m ^ (I m : ℕ)) * aO I ^ p := by
      apply (valuationSubring K').subtype_injective
      rw [hsub]; exact ha
    exact ⟨fun I => IsLocalRing.residue _ (aO I), by rw [key, hres]⟩
  · intro c hc
    choose cO hcO using fun I => IsLocalRing.residue_surjective (c I)
    have h0 : IsLocalRing.residue _ (∑ I, (∏ m, uO m ^ (I m : ℕ)) * cO I ^ p) = 0 := by
      rw [hres]; simp only [hcO]; exact hc
    rw [residue_eq_zero_iff_norm_lt_one] at h0
    funext J
    have h1 := (hu.2 (fun I => ((cO I : valuationSubring K') : K')) J).1
    rw [← hsub] at h1
    have h2 : ‖((cO J : K') : M)‖ < 1 :=
      (pow_lt_one_iff_of_nonneg (norm_nonneg _) hpn).1 (lt_of_le_of_lt h1 h0)
    rw [← hcO J, Pi.zero_apply]; exact (residue_eq_zero_iff_norm_lt_one K' _).2 h2

lemma IsGaussNormPoint.eq_zero_of_anisotropic (H : IsGaussNormPoint K' s) (hβ : IsDenseOrthonormalFamily K' K1 s β) {N c d : ℕ} (α : Fin N → ℕ → Fin c → M)
    (hα : ∀ l i b, α l i b ∈ K1 ∧ ‖α l i b‖ ≤ 1)
    (hani : ∀ x : Fin N → M, ∀ l₀, ∃ b, ‖x l₀‖ ^ p ^ d ≤ ‖∑ l, α l d b * x l ^ p ^ d‖)
    (γ : Fin c → Fin N → Fin r → Fin r → M) (hγ : ∀ b l i' j, IsIntegralUnitDenominatorFraction K' s (γ b l i' j))
    (hγa : ∀ b l i', ‖α l d b * β i' ^ p ^ d - ∑ j, β j * γ b l i' j‖ < 1)
    (y : Fin N → Fin r → ResidueFunctionField K' e)
    (hy : ∀ b j, ∑ l, ∑ i', reduceFraction K' s (γ b l i' j) * y l i' ^ p ^ d = 0) : y = 0 := by
  have hD : p ^ d ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  choose σ hσ using fun l i' => H.exists_reduceFraction_eq (y l i')
  set x : Fin N → M := fun l => ∑ i', β i' * σ l i'
  have hx : ∀ l, RepresentsResidues K' s β (x l) (y l) := by
    intro l
    have := representsResidues_sum_mul_reduceFraction (β := β) (fun i' => (hσ l i').1)
    have hf : (fun i' => reduceFraction K' s (σ l i')) = y l := funext fun i' => (hσ l i').2
    rwa [hf] at this
  have hT : ∀ b, ‖∑ l, α l d b * x l ^ p ^ d‖ < 1 := by
    intro b
    have := H.representsResidues_sum_mul_pow_prime_pow d (fun l => α l d b) (fun l => (hα l d b).2) (γ b) (hγ b) (hγa b) x y hx
    have hz : (fun j => ∑ l, ∑ i', reduceFraction K' s (γ b l i' j) * y l i' ^ p ^ d) = 0 :=
      funext fun j => hy b j
    rw [hz] at this
    exact (H.representsResidues_zero_iff hβ).1 this
  funext l₀
  obtain ⟨b, hb⟩ := hani x l₀
  have h1 : ‖x l₀‖ < 1 := (pow_lt_one_iff_of_nonneg (norm_nonneg _) hD).1 (lt_of_le_of_lt hb (hT b))
  exact H.representsResidues_unique hβ (hx l₀) ((H.representsResidues_zero_iff hβ).2 h1)

end Desingularization.SemistableReduction.AlgClosedValuedFields.GaussNormPoints

import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ResidueRepresentative
open scoped NNReal
open MvPolynomial

set_option synthInstance.maxHeartbeats 200000

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NearFibers

variable {M : Type u} [NormedField M] [IsUltrametricDist M] {K' : Subfield M} {e : ℕ} {s : Fin e → M}
variable {r : ℕ} {K1 : Subfield M} {β : Fin r → M}
variable {p : ℕ} [Fact p.Prime] [CharP M p]

lemma GeneratorSystem.isRepresentative_top (H : GeneratorSystem K' s) {N : ℕ} (q : ℕ) (α' : Fin N → M) (hα : ∀ l, ‖α' l‖ ≤ 1)
    (γ : Fin N → Fin r → Fin r → M) (hγ : ∀ l i' j, MemScalars K' s (γ l i' j))
    (hγa : ∀ l i', ‖α' l * β i' ^ p ^ q - ∑ j, β j * γ l i' j‖ < 1)
    (x : Fin N → M) (y : Fin N → Fin r → FunctionField K' e) (hx : ∀ l, representative K' s β (x l) (y l)) :
    representative K' s β (∑ l, α' l * x l ^ p ^ q)
      (fun j => ∑ l, ∑ i', radius K' s (γ l i' j) * y l i' ^ p ^ q) := by
  have hD : p ^ q ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have single : ∀ l, representative K' s β (α' l * x l ^ p ^ q)
      (fun j => ∑ i', radius K' s (γ l i' j) * y l i' ^ p ^ q) := by
    intro l
    obtain ⟨σ, hσ, hn⟩ := hx l
    have term : ∀ i', representative K' s β (α' l * β i' ^ p ^ q * σ i' ^ p ^ q)
        (fun j => radius K' s (γ l i' j) * y l i' ^ p ^ q) := by
      intro i'
      have hI : ∀ j, MemScalars K' s (γ l i' j * σ i' ^ p ^ q) ∧
          radius K' s (γ l i' j * σ i' ^ p ^ q) = radius K' s (γ l i' j) * y l i' ^ p ^ q := by
        intro j
        have h1 := H.mem_unitBall_pow (hσ i').1 (p ^ q)
        have h2 := H.mem_unitBall_mul (hγ l i' j) h1.1
        exact ⟨h2.1, by rw [h2.2, h1.2, (hσ i').2]⟩
      have base := isRepresentative_exact (β := β) (fun j => (hI j).1)
      have hfun : (fun j => radius K' s (γ l i' j * σ i' ^ p ^ q)) =
          (fun j => radius K' s (γ l i' j) * y l i' ^ p ^ q) := funext fun j => (hI j).2
      rw [hfun] at base
      refine isRepresentative_of_isClose base ?_
      have : α' l * β i' ^ p ^ q * σ i' ^ p ^ q - ∑ j, β j * (γ l i' j * σ i' ^ p ^ q) =
          (α' l * β i' ^ p ^ q - ∑ j, β j * γ l i' j) * σ i' ^ p ^ q := by
        rw [sub_mul, Finset.sum_mul]; congr 1; apply Finset.sum_congr rfl; intro j _; ring
      rw [this, norm_mul, norm_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (H.norm_le_one_of_mem_unitBall (hσ i').1))) (hγa l i')
    have hs := H.isRepresentative_sum Finset.univ _ _ (fun i' _ => term i')
    have hfun : (∑ i', fun j => radius K' s (γ l i' j) * y l i' ^ p ^ q) =
        (fun j => ∑ i', radius K' s (γ l i' j) * y l i' ^ p ^ q) := by
      funext j; rw [Finset.sum_apply]
    rw [hfun] at hs
    refine isRepresentative_of_isClose hs ?_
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
  have hs := H.isRepresentative_sum Finset.univ _ _ (fun l _ => single l)
  have hfun : (∑ l, fun j => ∑ i', radius K' s (γ l i' j) * y l i' ^ p ^ q) =
      (fun j => ∑ l, ∑ i', radius K' s (γ l i' j) * y l i' ^ p ^ q) := by
    funext j; rw [Finset.sum_apply]
  rwa [hfun] at hs

omit [IsUltrametricDist M] [CharP M p] in
lemma residue_isPBasis [IsUltrametricDist M] {j : ℕ} (u : Fin j → K') (hu : IsOrthogonalBasis p u) :
    (∀ x : localField K', ∃ c : (Fin j → Fin p) → localField K', x = ∑ I, monomial (fun m => initialRadius K' (u m)) I * c I ^ p) ∧
    (∀ c : (Fin j → Fin p) → localField K', ∑ I, monomial (fun m => initialRadius K' (u m)) I * c I ^ p = 0 → c = 0) := by
  classical
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hpn : p ≠ 0 := hp0.ne'
  have hu1 : ∀ m, ‖((u m : K') : M)‖ ≤ 1 := fun m =>
    (hu.2 (fun _ => 0) (fun _ => ⟨0, hp0⟩)).2 m
  set uO : Fin j → valuationRing K' := fun m => ⟨u m, (mem_integers K' _).2 (hu1 m)⟩ with huO
  have hr : ∀ m, initialRadius K' (u m) = IsLocalRing.residue _ (uO m) := fun m => residueMap_coe K' (uO m)
  have hsub : ∀ aO : (Fin j → Fin p) → valuationRing K',
      (valuationRing K').subtype (∑ I, (∏ m, uO m ^ (I m : ℕ)) * aO I ^ p) =
        ∑ I, (∏ m, u m ^ (I m : ℕ)) * ((aO I : valuationRing K') : K') ^ p := by
    intro aO; rw [map_sum]; simp only [map_mul, map_prod, map_pow]; rfl
  have hres : ∀ aO : (Fin j → Fin p) → valuationRing K',
      IsLocalRing.residue _ (∑ I, (∏ m, uO m ^ (I m : ℕ)) * aO I ^ p) =
        ∑ I, monomial (fun m => initialRadius K' (u m)) I * (IsLocalRing.residue _ (aO I)) ^ p := by
    intro aO; rw [map_sum]; simp only [map_mul, map_prod, map_pow, monomial, hr]
  constructor
  · intro x
    obtain ⟨xO, rfl⟩ := IsLocalRing.residue_surjective x
    obtain ⟨a, ha⟩ := hu.1 (xO : K')
    have hxO : ‖((xO : K') : M)‖ ≤ 1 := (mem_integers K' _).1 xO.2
    have haI : ∀ I, ‖((a I : K') : M)‖ ≤ 1 := by
      intro I
      have h1 : ‖a I‖ ^ p ≤ ‖(xO : K')‖ := by rw [ha]; exact (hu.2 a I).1
      exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hpn).1 (h1.trans hxO)
    set aO : (Fin j → Fin p) → valuationRing K' := fun I => ⟨a I, (mem_integers K' _).2 (haI I)⟩
    have key : xO = ∑ I, (∏ m, uO m ^ (I m : ℕ)) * aO I ^ p := by
      apply (valuationRing K').subtype_injective
      rw [hsub]; exact ha
    exact ⟨fun I => IsLocalRing.residue _ (aO I), by rw [key, hres]⟩
  · intro c hc
    choose cO hcO using fun I => IsLocalRing.residue_surjective (c I)
    have h0 : IsLocalRing.residue _ (∑ I, (∏ m, uO m ^ (I m : ℕ)) * cO I ^ p) = 0 := by
      rw [hres]; simp only [hcO]; exact hc
    rw [residue_eq_zero_iff] at h0
    funext J
    have h1 := (hu.2 (fun I => ((cO I : valuationRing K') : K')) J).1
    rw [← hsub] at h1
    have h2 : ‖((cO J : K') : M)‖ < 1 :=
      (pow_lt_one_iff_of_nonneg (norm_nonneg _) hpn).1 (lt_of_le_of_lt h1 h0)
    rw [← hcO J, Pi.zero_apply]; exact (residue_eq_zero_iff K' _).2 h2

lemma GeneratorSystem.anisotropic (H : GeneratorSystem K' s) (hβ : BasisData K' K1 s β) {N c d : ℕ} (α : Fin N → ℕ → Fin c → M)
    (hα : ∀ l i b, α l i b ∈ K1 ∧ ‖α l i b‖ ≤ 1)
    (hani : ∀ x : Fin N → M, ∀ l₀, ∃ b, ‖x l₀‖ ^ p ^ d ≤ ‖∑ l, α l d b * x l ^ p ^ d‖)
    (γ : Fin c → Fin N → Fin r → Fin r → M) (hγ : ∀ b l i' j, MemScalars K' s (γ b l i' j))
    (hγa : ∀ b l i', ‖α l d b * β i' ^ p ^ d - ∑ j, β j * γ b l i' j‖ < 1)
    (y : Fin N → Fin r → FunctionField K' e)
    (hy : ∀ b j, ∑ l, ∑ i', radius K' s (γ b l i' j) * y l i' ^ p ^ d = 0) : y = 0 := by
  have hD : p ^ d ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  choose σ hσ using fun l i' => H.residueProj_surjective (y l i')
  set x : Fin N → M := fun l => ∑ i', β i' * σ l i'
  have hx : ∀ l, representative K' s β (x l) (y l) := by
    intro l
    have := isRepresentative_exact (β := β) (fun i' => (hσ l i').1)
    have hf : (fun i' => radius K' s (σ l i')) = y l := funext fun i' => (hσ l i').2
    rwa [hf] at this
  have hT : ∀ b, ‖∑ l, α l d b * x l ^ p ^ d‖ < 1 := by
    intro b
    have := H.isRepresentative_top d (fun l => α l d b) (fun l => (hα l d b).2) (γ b) (hγ b) (hγa b) x y hx
    have hz : (fun j => ∑ l, ∑ i', radius K' s (γ b l i' j) * y l i' ^ p ^ d) = 0 :=
      funext fun j => hy b j
    rw [hz] at this
    exact (H.isRepresentative_zero_iff hβ).1 this
  funext l₀
  obtain ⟨b, hb⟩ := hani x l₀
  have h1 : ‖x l₀‖ < 1 := (pow_lt_one_iff_of_nonneg (norm_nonneg _) hD).1 (lt_of_le_of_lt hb (hT b))
  exact H.isRepresentative_unique hβ (hx l₀) ((H.isRepresentative_zero_iff hβ).2 h1)

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NearFibers

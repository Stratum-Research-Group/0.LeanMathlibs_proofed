import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.MonomialDecomposition
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GradedFiniteGeneration

variable {κ : Type u} [Field κ] {p : ℕ} [Fact p.Prime]

lemma field_decompose {e : ℕ} {F : Type*} [Field F] [Algebra (MvPolynomial (Fin e) κ) F]
    [IsFractionRing (MvPolynomial (Fin e) κ) F] {J : Type} [Fintype J]
    (b : J → MvPolynomial (Fin e) κ) (D : ℕ) (hD : 0 < D)
    (hb : ∀ r, ∃ c : J → MvPolynomial (Fin e) κ, r = ∑ x, b x * c x ^ D) (x : F) :
    ∃ c : J → F, x = ∑ j, algebraMap _ F (b j) * c j ^ D := by
  obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin e) κ) x
  obtain ⟨c, hc⟩ := hb (r * s ^ (D - 1))
  have hsF : algebraMap _ F s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
  refine ⟨fun j => algebraMap _ F (c j) / algebraMap _ F s, ?_⟩
  have hpow : algebraMap _ F s ^ D = algebraMap _ F s ^ (D - 1) * algebraMap _ F s := by
    rw [← pow_succ, Nat.sub_add_cancel hD]
  have h1 : algebraMap _ F r / algebraMap _ F s =
      algebraMap _ F (r * s ^ (D - 1)) / algebraMap _ F s ^ D := by
    rw [hpow, map_mul, map_pow, mul_comm (algebraMap _ F r),
      mul_div_mul_left _ _ (pow_ne_zero _ hsF)]
  rw [h1, hc, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, div_pow, mul_div_assoc]

theorem denominator_bound {e : ℕ} {F : Type*} [Field F] [Algebra (MvPolynomial (Fin e) κ) F]
    [IsFractionRing (MvPolynomial (Fin e) κ) F] [CharP F p] {J : Type} [Fintype J]
    (b : J → MvPolynomial (Fin e) κ) (d : ℕ)
    (hb : ∀ r : MvPolynomial (Fin e) κ, ∃ c : J → MvPolynomial (Fin e) κ,
      r = ∑ x, b x * c x ^ p ^ d ∧ ∀ x, (c x).totalDegree ≤ r.totalDegree / p ^ d)
    {N M : ℕ} (A : Fin N → Fin M → F)
    (hinj : ∀ y : Fin N → F, (∀ b', ∑ a, A a b' * y a ^ p ^ d = 0) → y = 0) :
    ∃ (Δ : MvPolynomial (Fin e) κ) (C : ℕ), Δ ≠ 0 ∧
      ∀ (m : ℕ) (y : Fin N → F) (z : Fin M → MvPolynomial (Fin e) κ),
      (∀ b', ∑ a, A a b' * y a ^ p ^ d = algebraMap _ F (z b')) →
      (∀ b', (z b').totalDegree ≤ p ^ d * m) →
      ∀ a, ∃ q : MvPolynomial (Fin e) κ, algebraMap _ F q = algebraMap _ F Δ * y a ∧
        q.totalDegree ≤ m + C := by
  classical
  have hp := (Fact.out : p.Prime)
  have hD : 0 < p ^ d := pow_pos hp.pos d
  set Al := algebraMap (MvPolynomial (Fin e) κ) F with hAl
  have hA : ∀ a b', ∃ c : J → F, A a b' = ∑ j, Al (b j) * c j ^ p ^ d := fun a b' =>
    field_decompose b (p ^ d) hD (fun r => (hb r).imp fun c h => h.1) (A a b')
  choose AA hAA using hA
  let L : (Fin N → F) →ₗ[F] (Fin M × J → F) :=
    { toFun := fun y x => ∑ a, AA a x.1 x.2 * y a
      map_add' := fun y y' => by funext x; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c y => by funext x; simp [Finset.mul_sum, mul_left_comm] }
  have hL : ∀ y b', ∑ a, A a b' * y a ^ p ^ d = ∑ j, Al (b j) * (L y (b', j)) ^ p ^ d := by
    intro y b'
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    simp_rw [sum_pow_char_pow, mul_pow, hAA, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
  let K : Submodule F (Fin M × J → F) :=
    { carrier := {c | ∀ b', ∑ j, Al (b j) * c (b', j) ^ p ^ d = 0}
      add_mem' := fun {c c'} hc hc' b' => by
        simp only [Set.mem_ofPred_eq, Pi.add_apply, add_pow_char_pow, mul_add,
          Finset.sum_add_distrib] at hc hc' ⊢
        rw [hc b', hc' b', add_zero]
      zero_mem' := fun b' => by simp [zero_pow (pow_ne_zero d hp.ne_zero)]
      smul_mem' := fun f c hc b' => by
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_pow] at hc ⊢
        simp_rw [mul_left_comm (Al _) (f ^ p ^ d), ← Finset.mul_sum]
        rw [hc b', mul_zero] }
  have hker : LinearMap.ker (K.mkQ ∘ₗ L) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro y hy
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy
    apply hinj
    intro b'
    rw [hL]
    exact hy b'
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  let Gm : Fin N → (Fin M × J) → F := fun a x => g (K.mkQ (fun j => if x = j then 1 else 0)) a
  have hG : ∀ ζ : Fin M × J → F, ∀ a, g (K.mkQ ζ) a = ∑ x, ζ x * Gm a x := by
    intro ζ a
    conv_lhs => rw [pi_eq_sum_univ ζ]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Gm]
  obtain ⟨β, hβ⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors (MvPolynomial (Fin e) κ))
    (Finset.univ.image (fun ax : Fin N × (Fin M × J) => Gm ax.1 ax.2))
  have hH : ∀ a x, ∃ h : MvPolynomial (Fin e) κ, Al h = Al β * Gm a x := by
    intro a x
    obtain ⟨h, hh⟩ := hβ (Gm a x) (Finset.mem_image.mpr ⟨(a, x), Finset.mem_univ _, rfl⟩)
    exact ⟨h, by rw [hh, Algebra.smul_def]⟩
  choose H hH using hH
  refine ⟨β, Finset.univ.sup (fun ax : Fin N × (Fin M × J) => (H ax.1 ax.2).totalDegree),
    nonZeroDivisors.coe_ne_zero β, ?_⟩
  intro m y z hz hzd a
  choose ζ hζ hζd using fun b' => hb (z b')
  let ζF : Fin M × J → F := fun x => Al (ζ x.1 x.2)
  have hmem : L y - ζF ∈ K := by
    intro b'
    simp only [Pi.sub_apply, sub_pow_char_pow, mul_sub, Finset.sum_sub_distrib]
    rw [← hL, hz b', hζ b', map_sum]
    simp [ζF]
  have hy : y = g (K.mkQ ζF) := by
    have h1 : K.mkQ (L y) = K.mkQ ζF := (Submodule.Quotient.eq K).mpr hmem
    have h2 := LinearMap.congr_fun hg y
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h2
    rw [← h1, h2]
  refine ⟨∑ x, ζ x.1 x.2 * H a x, ?_, ?_⟩
  · rw [map_sum, hy, hG, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, hH]
    simp only [ζF]
    ring
  · apply totalDegree_finsetSum_le
    intro x _
    refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
    · exact (hζd x.1 x.2).trans (Nat.div_le_of_le_mul (hzd x.1))
    · exact Finset.le_sup (f := fun ax : Fin N × (Fin M × J) => (H ax.1 ax.2).totalDegree)
        (Finset.mem_univ (a, x))

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GradedFiniteGeneration

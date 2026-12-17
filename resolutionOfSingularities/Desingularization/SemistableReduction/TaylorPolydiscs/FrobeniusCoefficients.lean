import Desingularization.SemistableReduction.TaylorPolydiscs.TateExpansionHullDefs
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.SeparableStability
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.AlgebraicIndependenceOfJacobian

section
variable {P : Type u} [Field P] {p : ℕ} [Fact p.Prime] [CharP P p] {m : ℕ}

lemma pow_char_eq_sum_monomial (T : MvPolynomial (Fin m) P) :
    T ^ p = ∑ v ∈ T.support, MvPolynomial.monomial (p • v) (T.coeff v ^ p) := by
  conv_lhs => rw [T.as_sum]
  rw [sum_pow_char]
  simp [MvPolynomial.monomial_pow]

lemma coeff_pow_char_smul (T : MvPolynomial (Fin m) P) (J : Fin m →₀ ℕ) :
    (T ^ p).coeff (p • J) = T.coeff J ^ p := by
  classical
  rw [pow_char_eq_sum_monomial, MvPolynomial.coeff_sum]
  have hinj : ∀ v : Fin m →₀ ℕ, p • v = p • J ↔ v = J := fun v => by
    constructor
    · intro h
      ext i
      have := congrArg (· i) h
      simp only [Finsupp.smul_apply, smul_eq_mul] at this
      exact Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos this
    · rintro rfl
      rfl
  simp only [MvPolynomial.coeff_monomial, hinj]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, zero_pow (Fact.out : p.Prime).ne_zero]

lemma dvd_of_coeff_pow_char_ne_zero (S : MvPolynomial (Fin m) P) (b : Fin m →₀ ℕ) (hb : (S ^ p).coeff b ≠ 0) :
    ∀ i, p ∣ b i := by
  classical
  rw [pow_char_eq_sum_monomial, MvPolynomial.coeff_sum] at hb
  obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  rw [MvPolynomial.coeff_monomial] at hv
  split_ifs at hv with h
  · intro i
    rw [← h]
    simp
  · exact absurd rfl hv

lemma coeff_mul_pow_char_smul_eq_zero (G S : MvPolynomial (Fin m) P)
    (hG : ∀ v : Fin m →₀ ℕ, (∀ i, p ∣ v i) → G.coeff v = 0) (J : Fin m →₀ ℕ) :
    (G * S ^ p).coeff (p • J) = 0 := by
  classical
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun ab hab => ?_
  have hab := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  by_cases hb : (S ^ p).coeff ab.2 = 0
  · rw [hb, mul_zero]
  · have h2 := dvd_of_coeff_pow_char_ne_zero S ab.2 hb
    have h1 : ∀ i, p ∣ ab.1 i := fun i => by
      have e : ab.1 i + ab.2 i = p * J i := by
        have := congrArg (· i) hab
        simpa using this
      exact (Nat.dvd_add_left (h2 i)).mp (e ▸ dvd_mul_right p (J i))
    rw [hG _ h1, zero_mul]

lemma exists_eq_pow_char_add [IsAlgClosed P] (G : MvPolynomial (Fin m) P) : ∃ R G1 : MvPolynomial (Fin m) P,
    G = R ^ p + G1 ∧ ∀ v : Fin m →₀ ℕ, (∀ i, p ∣ v i) → G1.coeff v = 0 := by
  classical
  have hp := (Fact.out : p.Prime)
  let s := G.support.filter (fun v => ∀ i, p ∣ v i)
  let rt : P → P := fun c => Classical.choose (IsAlgClosed.exists_pow_nat_eq c hp.pos)
  have hrt : ∀ c, rt c ^ p = c := fun c =>
    Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq c hp.pos)
  let dv : (Fin m →₀ ℕ) → (Fin m →₀ ℕ) := fun v => Finsupp.mapRange (· / p) (Nat.zero_div p) v
  let R := ∑ v ∈ s, MvPolynomial.monomial (dv v) (rt (G.coeff v))
  have hR : R ^ p = ∑ v ∈ s, MvPolynomial.monomial v (G.coeff v) := by
    simp only [R]
    rw [sum_pow_char]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hdv : p • dv v = v := by
      ext i
      have := (Finset.mem_filter.mp hv).2 i
      simp [dv, Nat.mul_div_cancel' this]
    rw [MvPolynomial.monomial_pow, hrt, hdv]
  refine ⟨R, G - R ^ p, by ring, fun v hv => ?_⟩
  rw [MvPolynomial.coeff_sub, hR, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · ring
  · have : v ∉ G.support := fun hs => h (Finset.mem_filter.mpr ⟨hs, hv⟩)
    rw [MvPolynomial.notMem_support_iff.mp this]
    ring
end

section
variable {P E : Type u} [NormedField P] [NormedField E] [IsUltrametricDist E] [NormedAlgebra P E] {m : ℕ}

lemma norm_aeval_le (y : Fin m → E) (hy : ∀ a, ‖y a‖ ≤ 1) (G : MvPolynomial (Fin m) P) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ I, ‖G.coeff I‖ ≤ C) : ‖MvPolynomial.aeval y G‖ ≤ C := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun d _ => ?_
  rw [norm_mul, norm_algebraMap']
  have : ‖∏ i ∈ d.support, y i ^ d i‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hy i)
  calc ‖G.coeff d‖ * ‖∏ i ∈ d.support, y i ^ d i‖ ≤ C * 1 :=
        mul_le_mul (h d) this (norm_nonneg _) hC
    _ = C := mul_one C

lemma exists_norm_coeff_max (G : MvPolynomial (Fin m) P) : ∃ I, ∀ J, ‖G.coeff J‖ ≤ ‖G.coeff I‖ := by
  classical
  rcases G.support.eq_empty_or_nonempty with h | h
  · refine ⟨0, fun J => ?_⟩
    have : J ∉ G.support := by simp [h]
    rw [MvPolynomial.notMem_support_iff.mp this, norm_zero]
    exact norm_nonneg _
  · obtain ⟨I, -, hI⟩ := Finset.exists_max_image G.support (fun I => ‖G.coeff I‖) h
    refine ⟨I, fun J => ?_⟩
    by_cases hJ : J ∈ G.support
    · exact hI J hJ
    · rw [MvPolynomial.notMem_support_iff.mp hJ, norm_zero]
      exact norm_nonneg _

lemma exists_norm_aeval_le_norm_coeff (y : Fin m → E) (hy : ∀ a, ‖y a‖ ≤ 1) (G : MvPolynomial (Fin m) P) :
    ∃ I, ‖MvPolynomial.aeval y G‖ ≤ ‖G.coeff I‖ := by
  obtain ⟨I, hI⟩ := exists_norm_coeff_max G
  exact ⟨I, norm_aeval_le y hy G (norm_nonneg _) hI⟩
end

lemma sphericallyComplete_of_isometry_surjective {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (f : X → Y)
    (hf : ∀ a b, dist (f a) (f b) = dist a b) (hs : Function.Surjective f)
    (h : Desingularization.AbsorbingWords.SphericallyComplete X) : Desingularization.AbsorbingWords.SphericallyComplete Y := by
  intro S hne hpair
  let S' : Set (X × ℝ) := {q | (f q.1, q.2) ∈ S}
  have hne' : S'.Nonempty := by
    obtain ⟨⟨y0, r⟩, hy⟩ := hne
    obtain ⟨x0, rfl⟩ := hs y0
    exact ⟨(x0, r), hy⟩
  have hpair' : ∀ a ∈ S', ∀ b ∈ S',
      (Metric.closedBall a.1 a.2 ∩ Metric.closedBall b.1 b.2).Nonempty := by
    intro a ha b hb
    obtain ⟨w, hw1, hw2⟩ := hpair _ ha _ hb
    obtain ⟨x, rfl⟩ := hs w
    refine ⟨x, ?_, ?_⟩
    · rw [Metric.mem_closedBall] at hw1 ⊢
      rw [← hf]
      exact hw1
    · rw [Metric.mem_closedBall] at hw2 ⊢
      rw [← hf]
      exact hw2
  obtain ⟨x, hx⟩ := h S' hne' hpair'
  refine ⟨f x, ?_⟩
  simp only [Set.mem_iInter] at hx ⊢
  intro q hq
  obtain ⟨x1, hx1⟩ := hs q.1
  have hq' : (x1, q.2) ∈ S' := by
    show (f x1, q.2) ∈ S
    rw [hx1]
    exact hq
  have := hx _ hq'
  rw [Metric.mem_closedBall] at this ⊢
  rw [← hx1, hf]
  exact this

end Desingularization.SemistableReduction.UniversalPolydiscs.AlgebraicIndependenceOfJacobian

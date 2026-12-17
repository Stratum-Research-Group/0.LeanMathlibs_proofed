import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.PurelyInseparableApproximation.TateAlgebraPolynomialValues
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.DeckTransformations.TateFractionField
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k : Type*} [Field k] {m : ℕ}

lemma le_totalDegree_pow (π : MvPolynomial (Fin m) k) (hπ : π ≠ 0) (h1 : 1 ≤ π.totalDegree) :
    ∀ K : ℕ, K ≤ (π ^ K).totalDegree
  | 0 => Nat.zero_le _
  | K + 1 => by
    rw [pow_succ, MvPolynomial.totalDegree_mul_of_isDomain (pow_ne_zero _ hπ) hπ]
    have := le_totalDegree_pow π hπ h1 K
    omega

lemma one_le_totalDegree_of_not_isUnit {π : MvPolynomial (Fin m) k} (hπ : π ≠ 0) (hu : ¬ IsUnit π) :
    1 ≤ π.totalDegree := by
  by_contra h0
  push Not at h0
  have h := (MvPolynomial.totalDegree_eq_zero_iff_eq_C (p := π)).1 (by omega)
  apply hu
  rw [h]
  have : π.coeff 0 ≠ 0 := by
    intro hc; apply hπ; rw [h, hc, map_zero]
  exact (Ne.isUnit this).map MvPolynomial.C

lemma dvd_of_pow_dvd_mul_pow (c : MvPolynomial (Fin m) k) (hc : c ≠ 0) :
    ∀ (N : ℕ) (g f : MvPolynomial (Fin m) k), g.totalDegree ≤ N → g ≠ 0 →
      (∀ n : ℕ, g ^ n ∣ c * f ^ n) → g ∣ f := by
  intro N
  induction N with
  | zero =>
    intro g f hdeg hg _
    by_contra hnd
    have hu : ¬ IsUnit g := fun hu => hnd hu.dvd
    have := one_le_totalDegree_of_not_isUnit hg hu
    omega
  | succ N ih =>
    intro g f hdeg hg h
    by_cases hu : IsUnit g
    · exact hu.dvd
    obtain ⟨π, hπirr, hπg⟩ := WfDvdMonoid.exists_irreducible_factor hu hg
    have hπ : Prime π := hπirr.prime
    have hπ0 : π ≠ 0 := hπ.ne_zero
    have hπf : π ∣ f := by
      by_contra hnf
      have h1 : π ^ (c.totalDegree + 1) ∣ c :=
        hπ.pow_dvd_of_dvd_mul_right _ (fun h' => hnf (hπ.dvd_of_dvd_pow h'))
          ((pow_dvd_pow_of_dvd hπg _).trans (h _))
      have h2 := MvPolynomial.totalDegree_le_of_dvd_of_isDomain h1 hc
      have h3 := le_totalDegree_pow π hπ0 (one_le_totalDegree_of_not_isUnit hπ0 hπ.not_isUnit)
        (c.totalDegree + 1)
      omega
    obtain ⟨g1, rfl⟩ := hπg
    obtain ⟨f1, rfl⟩ := hπf
    have hg1 : g1 ≠ 0 := fun h0 => hg (by rw [h0, mul_zero])
    have hdeg1 : g1.totalDegree ≤ N := by
      rw [MvPolynomial.totalDegree_mul_of_isDomain hπ0 hg1] at hdeg
      have := one_le_totalDegree_of_not_isUnit hπ0 hπ.not_isUnit
      omega
    have h' : ∀ n : ℕ, g1 ^ n ∣ c * f1 ^ n := by
      intro n
      have := h n
      rw [mul_pow, mul_pow, mul_left_comm] at this
      exact (mul_dvd_mul_iff_left (pow_ne_zero n hπ0)).1 this
    exact mul_dvd_mul_left π (ih g1 f1 hdeg1 hg1 h')

end

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H]

lemma norm_pow_sub_pow_le_norm_sub {a b : H} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ∀ n : ℕ, ‖a ^ n - b ^ n‖ ≤ ‖a - b‖
  | 0 => by simp
  | n + 1 => by
    have e : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + (a - b) * b ^ n := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans (norm_pow_sub_pow_le_norm_sub ha hb n)
    · rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hb)

lemma norm_eq_of_norm_sub_lt {a b : H} (h : ‖a - b‖ < ‖a‖) : ‖b‖ = ‖a‖ := by
  have h1 : ‖a‖ ≤ max ‖b‖ ‖a - b‖ := by
    have := IsUltrametricDist.norm_add_le_max b (a - b); rwa [add_sub_cancel] at this
  have h2 : ‖b‖ ≤ max ‖a‖ ‖a - b‖ := by
    have := IsUltrametricDist.norm_add_le_max a (b - a)
    rwa [add_sub_cancel, norm_sub_rev] at this
  rcases le_total ‖b‖ ‖a - b‖ with h3 | h3
  · rw [max_eq_right h3] at h1; linarith
  · rw [max_eq_left h3] at h1
    rw [max_eq_left h.le] at h2; linarith

end

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] {m : ℕ} {P : Subfield H}
  {w : Fin m → H}

noncomputable def integersSubtype (P : Subfield H) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P →+* H := P.subtype.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P).subtype

noncomputable def evalIntegral (P : Subfield H) (w : Fin m → H) (G : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) : H :=
  MvPolynomial.eval₂ (integersSubtype P) w G

noncomputable def residueReduction (G : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) :
    MvPolynomial (Fin m) (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) :=
  MvPolynomial.map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) G

lemma evalIntegral_eq_eval₂_map (G : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) :
    evalIntegral P w G = MvPolynomial.eval₂ P.subtype w (MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P).subtype G) := by
  rw [evalIntegral, MvPolynomial.eval₂_map]; rfl

lemma norm_integersSubtype_le_one (a : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : ‖integersSubtype P a‖ ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 a.2

lemma norm_evalIntegral_lt_one_iff (hG : IsGaussVariables P w) (G : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) :
    ‖evalIntegral P w G‖ < 1 ↔ residueReduction G = 0 := by
  constructor
  · intro h
    ext I
    rw [residueReduction, MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply]
    by_contra hne
    have h1 := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one _).1 hne
    have h2 := norm_coeff_le_norm_eval₂_of_isGaussVariables hG (MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P).subtype G) I
    rw [← evalIntegral_eq_eval₂_map, MvPolynomial.coeff_map] at h2
    have h3 : ‖((((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P).subtype (G.coeff I)) : P) : H)‖ = 1 := h1
    linarith
  · intro h
    rw [evalIntegral, ← MvPolynomial.eval_map]
    refine norm_eval_lt_of_norm_coeff_lt hG.1 _ zero_lt_one fun I => ?_
    rw [MvPolynomial.coeff_map]
    have h0 : IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) (G.coeff I) = 0 := by
      have := congrArg (MvPolynomial.coeff I) h
      rwa [residueReduction, MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply] at this
    have h1 : ¬ ‖((G.coeff I : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P)‖ = 1 := fun h1 => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one _).2 h1 h0
    exact lt_of_le_of_ne (norm_integersSubtype_le_one _) h1

lemma exists_map_subtype_eq_of_norm_coeff_le_one (A : MvPolynomial (Fin m) P) (hA : ∀ I, ‖((A.coeff I : P) : H)‖ ≤ 1) :
    ∃ G : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P), MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P).subtype G = A := by
  have : A ∈ Set.range (MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P).subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨I, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hx
    exact ⟨⟨A.coeff I, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (hA I)⟩, rfl⟩
  exact this

lemma exists_evalIntegral_eq_of_mem_polynomialValues (hG : IsGaussVariables P w) {x : H} (hx : x ∈ polynomialValues P w) (h1 : ‖x‖ ≤ 1) :
    ∃ G : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P), evalIntegral P w G = x := by
  obtain ⟨A, rfl⟩ := hx
  obtain ⟨G, hG'⟩ := exists_map_subtype_eq_of_norm_coeff_le_one A fun I => (norm_coeff_le_norm_eval₂_of_isGaussVariables hG A I).trans h1
  exact ⟨G, by rw [evalIntegral_eq_eval₂_map, hG']; rfl⟩

lemma exists_norm_sub_evalIntegral_lt_one_of_mem_tateAlgebra (hG : IsGaussVariables P w) {x : H} (hx : x ∈ tateAlgebra P w) (h1 : ‖x‖ ≤ 1) :
    ∃ G : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P), ‖x - evalIntegral P w G‖ < 1 := by
  have hx' : x ∈ closure (polynomialValues P w : Set H) := hx
  obtain ⟨p, hp, hd⟩ := Metric.mem_closure_iff.1 hx' 1 zero_lt_one
  rw [dist_eq_norm] at hd
  have hp1 : ‖p‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max x (p - x)
    rw [add_sub_cancel, norm_sub_rev] at this
    exact this.trans (max_le h1 hd.le)
  obtain ⟨G, rfl⟩ := exists_evalIntegral_eq_of_mem_polynomialValues hG hp hp1
  exact ⟨G, hd⟩

end

end Desingularization.LogResolution.DeckTransformations.TateFractionField

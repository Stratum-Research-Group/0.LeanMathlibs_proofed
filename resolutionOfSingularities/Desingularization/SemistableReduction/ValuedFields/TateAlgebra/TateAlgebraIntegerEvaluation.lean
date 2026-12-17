import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.TateAlgebraPowerBounded
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {k : Type*} [Field k] {m : ℕ}

lemma le_totalDegree_pow (π : MvPolynomial (Fin m) k) (hπ : π ≠ 0) (h1 : 1 ≤ π.totalDegree) :
    ∀ K : ℕ, K ≤ (π ^ K).totalDegree
  | 0 => Nat.zero_le _
  | K + 1 => by
    rw [pow_succ, MvPolynomial.totalDegree_mul_of_isDomain (pow_ne_zero _ hπ) hπ]
    have := le_totalDegree_pow π hπ h1 K
    omega

lemma one_le_totalDegree {π : MvPolynomial (Fin m) k} (hπ : π ≠ 0) (hu : ¬ IsUnit π) :
    1 ≤ π.totalDegree := by
  by_contra h0
  push Not at h0
  have h := (MvPolynomial.totalDegree_eq_zero_iff_eq_C (p := π)).1 (by omega)
  apply hu
  rw [h]
  have : π.coeff 0 ≠ 0 := by
    intro hc; apply hπ; rw [h, hc, map_zero]
  exact (Ne.isUnit this).map MvPolynomial.C

lemma dvd_of_pow_dvd (c : MvPolynomial (Fin m) k) (hc : c ≠ 0) :
    ∀ (N : ℕ) (g f : MvPolynomial (Fin m) k), g.totalDegree ≤ N → g ≠ 0 →
      (∀ n : ℕ, g ^ n ∣ c * f ^ n) → g ∣ f := by
  intro N
  induction N with
  | zero =>
    intro g f hdeg hg _
    by_contra hnd
    have hu : ¬ IsUnit g := fun hu => hnd hu.dvd
    have := one_le_totalDegree hg hu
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
      have h3 := le_totalDegree_pow π hπ0 (one_le_totalDegree hπ0 hπ.not_isUnit) (c.totalDegree + 1)
      omega
    obtain ⟨g1, rfl⟩ := hπg
    obtain ⟨f1, rfl⟩ := hπf
    have hg1 : g1 ≠ 0 := fun h0 => hg (by rw [h0, mul_zero])
    have hdeg1 : g1.totalDegree ≤ N := by
      rw [MvPolynomial.totalDegree_mul_of_isDomain hπ0 hg1] at hdeg
      have := one_le_totalDegree hπ0 hπ.not_isUnit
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

lemma norm_pow_sub_pow_le {a b : H} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ∀ n : ℕ, ‖a ^ n - b ^ n‖ ≤ ‖a - b‖
  | 0 => by simp
  | n + 1 => by
    have e : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + (a - b) * b ^ n := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans (norm_pow_sub_pow_le ha hb n)
    · rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hb)

lemma norm_eq_of_norm_sub_lt {a b : H} (h : ‖a - b‖ < ‖a‖) : ‖b‖ = ‖a‖ := by
  have h1 : ‖a‖ ≤ max ‖b‖ ‖a - b‖ := by
    have := IsUltrametricDist.norm_add_le_max b (a - b); rwa [add_sub_cancel] at this
  have h2 : ‖b‖ ≤ max ‖a‖ ‖a - b‖ := by
    have := IsUltrametricDist.norm_add_le_max a (b - a); rwa [add_sub_cancel, norm_sub_rev] at this
  rcases le_total ‖b‖ ‖a - b‖ with h3 | h3
  · rw [max_eq_right h3] at h1; linarith
  · rw [max_eq_left h3] at h1
    rw [max_eq_left h.le] at h2; linarith

end

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] {m : ℕ} {P : Subfield H} {w : Fin m → H}

noncomputable def integersInclusion (P : Subfield H) : stalk P →+* H := P.subtype.comp (stalk P).subtype

noncomputable def evalIntegers (P : Subfield H) (w : Fin m → H) (G : MvPolynomial (Fin m) (stalk P)) : H :=
  MvPolynomial.eval₂ (integersInclusion P) w G

noncomputable def reduction (G : MvPolynomial (Fin m) (stalk P)) :
    MvPolynomial (Fin m) (IsLocalRing.ResidueField (stalk P)) :=
  MvPolynomial.map (IsLocalRing.residue (stalk P)) G

lemma evalInteger_eq (G : MvPolynomial (Fin m) (stalk P)) :
    evalIntegers P w G = MvPolynomial.eval₂ P.subtype w (MvPolynomial.map (stalk P).subtype G) := by
  rw [evalIntegers, MvPolynomial.eval₂_map]; rfl

lemma norm_algebraMap_integers_le (a : stalk P) : ‖integersInclusion P a‖ ≤ 1 := mem_integers.1 a.2

lemma evalInteger_lt_iff (hG : GaussLemma P w) (G : MvPolynomial (Fin m) (stalk P)) :
    ‖evalIntegers P w G‖ < 1 ↔ reduction G = 0 := by
  constructor
  · intro h
    ext I
    rw [reduction, MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply]
    by_contra hne
    have h1 := (residue_ne_zero_iff _).1 hne
    have h2 := gaussNorm_polynomial hG (MvPolynomial.map (stalk P).subtype G) I
    rw [← evalInteger_eq, MvPolynomial.coeff_map] at h2
    have h3 : ‖((((stalk P).subtype (G.coeff I)) : P) : H)‖ = 1 := h1
    linarith
  · intro h
    rw [evalIntegers, ← MvPolynomial.eval_map]
    refine norm_eval_lt hG.1 _ zero_lt_one fun I => ?_
    rw [MvPolynomial.coeff_map]
    have h0 : IsLocalRing.residue (stalk P) (G.coeff I) = 0 := by
      have := congrArg (MvPolynomial.coeff I) h
      rwa [reduction, MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply] at this
    have h1 : ¬ ‖((G.coeff I : stalk P) : P)‖ = 1 := fun h1 => (residue_ne_zero_iff _).2 h1 h0
    exact lt_of_le_of_ne (norm_algebraMap_integers_le _) h1

lemma exists_lift (A : MvPolynomial (Fin m) P) (hA : ∀ I, ‖((A.coeff I : P) : H)‖ ≤ 1) :
    ∃ G : MvPolynomial (Fin m) (stalk P), MvPolynomial.map (stalk P).subtype G = A := by
  have : A ∈ Set.range (MvPolynomial.map (stalk P).subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨I, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hx
    exact ⟨⟨A.coeff I, mem_integers.2 (hA I)⟩, rfl⟩
  exact this

lemma exists_evalInteger_of_mem_powerBounded (hG : GaussLemma P w) {x : H} (hx : x ∈ powerSeries P w) (h1 : ‖x‖ ≤ 1) :
    ∃ G : MvPolynomial (Fin m) (stalk P), evalIntegers P w G = x := by
  obtain ⟨A, rfl⟩ := hx
  obtain ⟨G, hG'⟩ := exists_lift A fun I => (gaussNorm_polynomial hG A I).trans h1
  exact ⟨G, by rw [evalInteger_eq, hG']; rfl⟩

lemma exists_evalInteger_of_mem_tateAlgebra (hG : GaussLemma P w) {x : H} (hx : x ∈ tateAlgebra P w) (h1 : ‖x‖ ≤ 1) :
    ∃ G : MvPolynomial (Fin m) (stalk P), ‖x - evalIntegers P w G‖ < 1 := by
  have hx' : x ∈ closure (powerSeries P w : Set H) := hx
  obtain ⟨p, hp, hd⟩ := Metric.mem_closure_iff.1 hx' 1 zero_lt_one
  rw [dist_eq_norm] at hd
  have hp1 : ‖p‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max x (p - x)
    rw [add_sub_cancel, norm_sub_rev] at this
    exact this.trans (max_le h1 hd.le)
  obtain ⟨G, rfl⟩ := exists_evalInteger_of_mem_powerBounded hG hp hp1
  exact ⟨G, hd⟩

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra

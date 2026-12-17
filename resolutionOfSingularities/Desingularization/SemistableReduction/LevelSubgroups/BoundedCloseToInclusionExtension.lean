import Desingularization.SemistableReduction.LevelSubgroups.IntegralElementsValuationSubring
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.AffinoidPresentation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_le_one_of_pow_add_sum_eq_zero {u : P} {d : ℕ} {c : ℕ → P} (hc : ∀ i, ‖c i‖ ≤ 1)
    (h : u ^ d + ∑ i ∈ Finset.range d, c i * u ^ i = 0) : ‖u‖ ≤ 1 := by
  by_contra h1
  push Not at h1
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp at h
  have hs : ‖∑ i ∈ Finset.range d, c i * u ^ i‖ ≤ ‖u‖ ^ (d - 1) :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => by
      rw [norm_mul, norm_pow]
      have hi' : i ≤ d - 1 := by have := Finset.mem_range.1 hi; omega
      calc ‖c i‖ * ‖u‖ ^ i ≤ 1 * ‖u‖ ^ i := mul_le_mul_of_nonneg_right (hc i) (by positivity)
        _ = ‖u‖ ^ i := one_mul _
        _ ≤ ‖u‖ ^ (d - 1) := pow_le_pow_right₀ h1.le hi'
  have heq : u ^ d = -∑ i ∈ Finset.range d, c i * u ^ i := eq_neg_of_add_eq_zero_left h
  have h2 : ‖u‖ ^ d ≤ ‖u‖ ^ (d - 1) := by rw [← norm_pow, heq, norm_neg]; exact hs
  have h3 : ‖u‖ ^ (d - 1) < ‖u‖ ^ d := pow_lt_pow_right₀ h1 (by omega)
  linarith

lemma pow_natDegree_add_sum_eq_zero_of_eval_eq_zero {f : Polynomial P} (hmon : f.Monic) {u : P} (hroot : f.eval u = 0) :
    u ^ f.natDegree + ∑ i ∈ Finset.range f.natDegree, f.coeff i * u ^ i = 0 := by
  rw [← hroot, Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hmon.coeff_natDegree, one_mul,
    add_comm]

section
variable [IsAlgClosed P] {K' : Subfield P} {AA CC : Subring P} (hle : CC ≤ AA)
  (ι : K' →+* P) (hιC : ∀ g, ι g ∈ CC) {cι : ℝ} (hcι : cι < 1) (hι : ∀ g : K', ‖ι g - g‖ ≤ cι * ‖g‖)
include hle hιC hcι hι

theorem exists_isBoundedCloseToInclusion_extension {M D : ℕ} (x : Fin M → P) (hxA : ∀ a, x a ∈ AA)
    (hint : ∀ a, ∃ f : Polynomial P, f.Monic ∧ (∀ i, f.coeff i ∈ CC ∧ ‖f.coeff i‖ ≤ 1) ∧
      f.eval (x a) = 0)
    (hdecA : ∀ z ∈ AA, ∃ t : Fin (D ^ M) → P, (∀ J, t J ∈ CC ∧ ‖t J‖ ≤ ‖z‖) ∧
      z = ∑ J, t J * monomialBasis D x J)
    (xg : CC →+* P) (hg : IsBoundedCloseToInclusion ι.fieldRange CC xg) :
    ∃ x' : AA →+* P, IsBoundedCloseToInclusion K' AA x' ∧ ∀ y : CC, x' ⟨y, hle y.2⟩ = xg y := by
  classical
  let φ : CC →+* AA := Subring.inclusion hle
  have hφinj : Function.Injective φ := Subring.inclusion_injective hle
  choose f hmon hcoef hroot using hint
  let xA : Fin M → AA := fun a => ⟨x a, hxA a⟩
  let cA : Fin M → ℕ → CC := fun a i => ⟨(f a).coeff i, (hcoef a i).1⟩
  have heqA : ∀ a, xA a ^ (f a).natDegree +
      ∑ i ∈ Finset.range (f a).natDegree, φ (cA a i) * xA a ^ i = 0 := fun a => by
    apply Subtype.ext
    have := pow_natDegree_add_sum_eq_zero_of_eval_eq_zero (hmon a) (hroot a)
    simpa [xA, cA, φ] using this
  have hdecA' : ∀ z : AA, ∃ t : Fin (D ^ M) → CC, (∀ J, ‖(t J : P)‖ ≤ ‖(z : P)‖) ∧
      z = ∑ J, φ (t J) * ∏ b, xA b ^ ((finFunctionFinEquiv.symm J) b : ℕ) := fun z => by
    obtain ⟨t, ht, hz⟩ := hdecA z z.2
    refine ⟨fun J => ⟨t J, (ht J).1⟩, fun J => (ht J).2, Subtype.ext ?_⟩
    simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd,
      SubmonoidClass.coe_pow]
    exact hz
  have hφint : φ.IsIntegral := by
    letI := φ.toAlgebra
    intro z
    obtain ⟨t, -, hz⟩ := hdecA' z
    have hxi : ∀ a, IsIntegral CC (xA a) := fun a => by
      refine ⟨Polynomial.X ^ (f a).natDegree +
        ∑ i ∈ Finset.range (f a).natDegree, Polynomial.C (cA a i) * Polynomial.X ^ i,
        Polynomial.monic_X_pow_add ?_, ?_⟩
      · rw [Polynomial.degree_lt_iff_coeff_zero]
        intro m hm
        simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
        exact Finset.sum_eq_zero fun i hi => if_neg (by have := Finset.mem_range.1 hi; omega)
      · simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
          Polynomial.eval₂_mul, Polynomial.eval₂_C]
        exact heqA a
    show IsIntegral CC z
    rw [hz]
    refine IsIntegral.sum _ fun J _ => IsIntegral.mul isIntegral_algebraMap ?_
    exact IsIntegral.prod _ fun b _ => (hxi b).pow _
  obtain ⟨g, hgφ⟩ := exists_ringHom_comp_eq_of_isIntegral φ hφinj hφint xg
  have hgC : ∀ y : CC, g ⟨y, hle y.2⟩ = xg y := fun y => RingHom.congr_fun hgφ y
  have hgC' : ∀ y : CC, g (φ y) = xg y := fun y => RingHom.congr_fun hgφ y
  have hgx : ∀ a, ‖g (xA a)‖ ≤ 1 := fun a => by
    refine norm_le_one_of_pow_add_sum_eq_zero (d := (f a).natDegree) (c := fun i => xg (cA a i))
      (fun i => (hg.1 _).trans (hcoef a i).2) ?_
    have := congrArg g (heqA a)
    simpa [map_add, map_sum, map_mul, map_pow, hgC'] using this
  have hbd : ∀ z : AA, ‖g z‖ ≤ ‖(z : P)‖ := fun z => by
    obtain ⟨t, ht, hz⟩ := hdecA' z
    nth_rw 1 [hz]
    rw [map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun J _ => ?_
    rw [map_mul, map_prod, norm_mul, norm_prod, hgC']
    have hp : ∏ b, ‖g (xA b ^ ((finFunctionFinEquiv.symm J) b : ℕ))‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun b _ => by
        rw [map_pow, norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hgx b)
    calc ‖xg (t J)‖ * ∏ b, ‖g (xA b ^ ((finFunctionFinEquiv.symm J) b : ℕ))‖ ≤ ‖xg (t J)‖ :=
          mul_le_of_le_one_right (norm_nonneg _) hp
      _ ≤ ‖((t J : CC) : P)‖ := hg.1 _
      _ ≤ ‖(z : P)‖ := ht J
  refine ⟨g, ⟨hbd, ?_⟩, hgC⟩
  obtain ⟨c, hc1, hcm⟩ := hg.2
  refine ⟨max cι c, max_lt hcι hc1, fun z hz => ?_⟩
  let gz : K' := ⟨z, hz⟩
  let iA : AA := ⟨ι gz, hle (hιC gz)⟩
  let iC : CC := ⟨ι gz, hιC gz⟩
  have hn : ‖ι gz‖ = ‖(z : P)‖ := norm_iota ι hcι hι gz
  have h1 : ‖(z : P) - ι gz‖ ≤ cι * ‖(z : P)‖ := by rw [norm_sub_rev]; exact hι gz
  have hsplit : g z - z = g (z - iA) + (xg iC - ι gz) + (ι gz - z) := by
    have : g iA = xg iC := hgC iC
    rw [map_sub, this]; simp only [iA, iC]; ring
  rw [hsplit]
  have hm : 0 ≤ ‖(z : P)‖ := norm_nonneg _
  refine (Desingularization.SemistableReduction.AnalyticFrames.ResidueAction.norm_add_le_max _ _).trans
    (max_le ((Desingularization.SemistableReduction.AnalyticFrames.ResidueAction.norm_add_le_max _ _).trans (max_le ?_ ?_)) ?_)
  · refine (hbd _).trans ?_
    show ‖(z : P) - ι gz‖ ≤ _
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hm)
  · have := hcm iC ⟨gz, rfl⟩
    simp only [iC] at this
    rw [hn] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hm)
  · rw [norm_sub_rev]; exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hm)

theorem isBoundedCloseToInclusion_comp_inclusion (hKA : K'.toSubring ≤ AA) (x' : AA →+* P) (hx' : IsBoundedCloseToInclusion K' AA x') :
    IsBoundedCloseToInclusion ι.fieldRange CC (x'.comp (Subring.inclusion hle)) := by
  refine ⟨fun y => hx'.1 _, ?_⟩
  obtain ⟨c, hc1, hcm⟩ := hx'.2
  refine ⟨max cι c, max_lt hcι hc1, fun y hy => ?_⟩
  obtain ⟨g, hg⟩ := hy
  let gA : AA := ⟨g, hKA g.2⟩
  have hn : ‖ι g‖ = ‖(g : P)‖ := norm_iota ι hcι hι g
  have hyP : (y : P) = ι g := hg.symm
  have hsplit : (x'.comp (Subring.inclusion hle)) y - y =
      x' (Subring.inclusion hle y - gA) + (x' gA - g) + ((g : P) - y) := by
    simp only [RingHom.coe_comp, Function.comp_apply, map_sub]
    simp only [gA]; ring
  rw [hsplit]
  have hm : 0 ≤ ‖(y : P)‖ := norm_nonneg _
  have h1 : ‖(y : P) - g‖ ≤ cι * ‖(y : P)‖ := by rw [hyP, hn]; exact hι g
  refine (Desingularization.SemistableReduction.AnalyticFrames.ResidueAction.norm_add_le_max _ _).trans
    (max_le ((Desingularization.SemistableReduction.AnalyticFrames.ResidueAction.norm_add_le_max _ _).trans (max_le ?_ ?_)) ?_)
  · refine (hx'.1 _).trans ?_
    show ‖(y : P) - g‖ ≤ _
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hm)
  · have := hcm gA g.2
    simp only [gA] at this
    rw [hyP, hn]
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · rw [norm_sub_rev]; exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hm)

end

end Desingularization.SemistableReduction.AnalyticFrames.AffinoidPresentation

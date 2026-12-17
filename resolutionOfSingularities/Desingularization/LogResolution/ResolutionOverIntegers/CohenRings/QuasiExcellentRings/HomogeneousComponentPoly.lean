import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.GradedCompletionProperties
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.HomogeneousExpansion

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

attribute [local instance] MvPolynomial.gradedAlgebra

variable {A : Type u} [CommRing A] {N : ℕ}

noncomputable def homogeneousComponentPoly (n : ℕ) (f : MvPowerSeries (Fin N) A) : MvPolynomial (Fin N) A :=
  ∑ d ∈ Finset.finsuppAntidiag Finset.univ n, MvPolynomial.monomial d (MvPowerSeries.coeff d f)

theorem mem_finsuppAntidiag_univ_iff_degree_eq {d : Fin N →₀ ℕ} {n : ℕ} :
    d ∈ Finset.finsuppAntidiag Finset.univ n ↔ d.degree = n := by
  rw [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  simp

theorem coeff_homogeneousComponentPoly (n : ℕ) (f : MvPowerSeries (Fin N) A) (e : Fin N →₀ ℕ) :
    MvPolynomial.coeff e (homogeneousComponentPoly n f) = if e.degree = n then MvPowerSeries.coeff e f else 0 := by
  classical
  simp only [homogeneousComponentPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp only [mem_finsuppAntidiag_univ_iff_degree_eq]

theorem homogeneousComponentPoly_add (n : ℕ) (f g : MvPowerSeries (Fin N) A) :
    homogeneousComponentPoly n (f + g) = homogeneousComponentPoly n f + homogeneousComponentPoly n g := by
  ext e
  simp only [coeff_homogeneousComponentPoly, MvPolynomial.coeff_add_apply, map_add]
  split_ifs <;> simp

theorem homogeneousComponentPoly_zero (n : ℕ) : homogeneousComponentPoly n (0 : MvPowerSeries (Fin N) A) = 0 := by
  ext e
  simp [coeff_homogeneousComponentPoly]

theorem homogeneousComponentPoly_coe (n : ℕ) (q : MvPolynomial (Fin N) A) :
    homogeneousComponentPoly n (q : MvPowerSeries (Fin N) A) = MvPolynomial.homogeneousComponent n q := by
  ext e
  rw [coeff_homogeneousComponentPoly, MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_coe]

theorem homogeneousComponentPoly_mul (n : ℕ) (f g : MvPowerSeries (Fin N) A) :
    homogeneousComponentPoly n (f * g) = ∑ k ∈ Finset.range (n + 1), homogeneousComponentPoly k f * homogeneousComponentPoly (n - k) g := by
  classical
  ext e
  rw [coeff_homogeneousComponentPoly, MvPolynomial.coeff_sum, MvPowerSeries.coeff_mul]
  simp only [MvPolynomial.coeff_mul, coeff_homogeneousComponentPoly]
  rw [Finset.sum_comm]
  have key : ∀ y ∈ Finset.HasAntidiagonal.antidiagonal e, (∑ k ∈ Finset.range (n + 1),
      (if y.1.degree = k then MvPowerSeries.coeff y.1 f else 0) *
        (if y.2.degree = n - k then MvPowerSeries.coeff y.2 g else 0)) =
      if e.degree = n then MvPowerSeries.coeff y.1 f * MvPowerSeries.coeff y.2 g else 0 := by
    intro y hy
    have hd : y.1.degree + y.2.degree = e.degree := by
      rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hy]
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_range]
    split_ifs <;> first | rfl | (exfalso; omega) | simp
  rw [Finset.sum_congr rfl key]
  split_ifs <;> simp

variable (I : Ideal (MvPolynomial (Fin N) A))

theorem homogeneousComponent_mem_of_isHomogeneous (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin N) A))
    {q : MvPolynomial (Fin N) A} (hq : q ∈ I) (n : ℕ) : MvPolynomial.homogeneousComponent n q ∈ I := by
  have h := hI n hq
  have e : (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin N) A) q n : MvPolynomial (Fin N) A) =
      MvPolynomial.homogeneousComponent n q := MvPolynomial.decomposition.decompose'_apply q n
  rwa [e] at h

theorem homogeneousComponentPoly_mem_of_mem_map (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin N) A))
    {f : MvPowerSeries (Fin N) A}
    (hf : f ∈ I.map (MvPolynomial.coeToMvPowerSeries.ringHom :
      MvPolynomial (Fin N) A →+* MvPowerSeries (Fin N) A)) (n : ℕ) : homogeneousComponentPoly n f ∈ I := by
  revert n
  rw [Ideal.map] at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, hq, rfl⟩ := hx
    intro n
    rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, homogeneousComponentPoly_coe]
    exact homogeneousComponent_mem_of_isHomogeneous I hI hq n
  | zero => intro n; rw [homogeneousComponentPoly_zero]; exact I.zero_mem
  | add x y _ _ hx hy => intro n; rw [homogeneousComponentPoly_add]; exact I.add_mem (hx n) (hy n)
  | smul a x _ hx =>
    intro n
    rw [smul_eq_mul, homogeneousComponentPoly_mul]
    exact I.sum_mem fun k _ => I.mul_mem_left _ (hx _)

theorem exists_finset_isHomogeneous_span [IsNoetherianRing A]
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin N) A)) :
    ∃ G : Finset (MvPolynomial (Fin N) A), (∀ g ∈ G, g ∈ I) ∧ (∀ g ∈ G, ∃ e, g.IsHomogeneous e) ∧
      I ≤ Ideal.span (G : Set (MvPolynomial (Fin N) A)) := by
  classical
  obtain ⟨t, ht⟩ := (IsNoetherian.noetherian I : I.FG)
  let H : Set (MvPolynomial (Fin N) A) := {x | x ∈ I ∧ ∃ e, x.IsHomogeneous e}
  have hH : I ≤ Ideal.span H := by
    intro x hx
    rw [← DirectSum.sum_support_decompose (MvPolynomial.homogeneousSubmodule (Fin N) A) x]
    refine Ideal.sum_mem _ fun j _ => Ideal.subset_span ⟨hI j hx, j, ?_⟩
    exact (MvPolynomial.mem_homogeneousSubmodule _ _).1 (SetLike.coe_mem _)
  have hT : ∀ x ∈ t, ∃ T : Finset (MvPolynomial (Fin N) A), ↑T ⊆ H ∧ x ∈ Ideal.span (T : Set _) :=
    fun x hx => Submodule.mem_span_finite_of_mem_span (hH (ht ▸ Submodule.subset_span hx))
  choose! T hTH hxT using hT
  refine ⟨t.biUnion T, fun g hg => ?_, fun g hg => ?_, ?_⟩
  · obtain ⟨x, hx, hgx⟩ := Finset.mem_biUnion.1 hg
    exact (hTH x hx hgx).1
  · obtain ⟨x, hx, hgx⟩ := Finset.mem_biUnion.1 hg
    exact (hTH x hx hgx).2
  · rw [← ht]
    refine Submodule.span_le.2 fun x hx => ?_
    refine Ideal.span_mono ?_ (hxT x hx)
    intro y hy
    exact Finset.mem_biUnion.2 ⟨x, hx, hy⟩

theorem mem_map_coe_of_homogeneousComponentPoly_mem [IsNoetherianRing A]
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin N) A)) {f : MvPowerSeries (Fin N) A}
    (hf : ∀ n, homogeneousComponentPoly n f ∈ I) :
    f ∈ I.map (MvPolynomial.coeToMvPowerSeries.ringHom :
      MvPolynomial (Fin N) A →+* MvPowerSeries (Fin N) A) := by
  classical
  obtain ⟨G, hGI, hGh, hGs⟩ := exists_finset_isHomogeneous_span I hI
  have hc : ∀ n, ∃ c : MvPolynomial (Fin N) A → MvPolynomial (Fin N) A,
      c.support ⊆ G ∧ ∑ g ∈ G, c g • g = homogeneousComponentPoly n f :=
    fun n => Submodule.mem_span_finset.1 (hGs (hf n))
  choose c _ hcs using hc
  choose! e he using hGh
  let h : MvPolynomial (Fin N) A → MvPowerSeries (Fin N) A :=
    fun g d => MvPolynomial.coeff d (c (d.degree + e g) g)
  have hterm : ∀ g ∈ G, ∀ d : Fin N →₀ ℕ, MvPowerSeries.coeff d (h g * (g : MvPowerSeries (Fin N) A)) =
      MvPolynomial.coeff d (c d.degree g * g) := by
    intro g hg d
    rw [MvPowerSeries.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [MvPolynomial.coeff_coe]
    by_cases h0 : MvPolynomial.coeff x.2 g = 0
    · rw [h0, mul_zero, mul_zero]
    · have hdeg : x.2.degree = e g := by
        have := he g hg h0
        rwa [Finsupp.degree_eq_weight_one]
      have hd : x.1.degree + x.2.degree = d.degree := by
        rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
      have : x.1.degree + e g = d.degree := by omega
      change MvPolynomial.coeff x.1 (c (x.1.degree + e g) g) * _ = _
      rw [this]
  have hfeq : f = ∑ g ∈ G, h g * (g : MvPowerSeries (Fin N) A) := by
    ext d
    rw [map_sum, Finset.sum_congr rfl fun g hg => hterm g hg d, ← MvPolynomial.coeff_sum]
    have : ∑ g ∈ G, c d.degree g * g = homogeneousComponentPoly d.degree f := by
      rw [← hcs d.degree]; rfl
    rw [this, coeff_homogeneousComponentPoly, if_pos rfl]
  rw [hfeq]
  exact Ideal.sum_mem _ fun g hg => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hGI g hg))

theorem gradedCompletionIsDomain : GradedCompletionIsDomain.{u} := by
  intro A _ _ N I hP hI
  rw [Ideal.Quotient.isDomain_iff_prime]
  refine ⟨fun htop => ?_, fun {f g} hfg => ?_⟩
  · have h1 : (1 : MvPowerSeries (Fin N) A) ∈ I.map (MvPolynomial.coeToMvPowerSeries.ringHom :
        MvPolynomial (Fin N) A →+* MvPowerSeries (Fin N) A) := by rw [htop]; trivial
    have h2 := homogeneousComponentPoly_mem_of_mem_map I hI h1 0
    rw [show (1 : MvPowerSeries (Fin N) A) = ((1 : MvPolynomial (Fin N) A) : MvPowerSeries (Fin N) A) from
      MvPolynomial.coe_one.symm, homogeneousComponentPoly_coe, MvPolynomial.homogeneousComponent_zero] at h2
    simp only [MvPolynomial.coeff_zero_one, map_one] at h2
    exact hP.ne_top ((Ideal.eq_top_iff_one I).2 h2)
  · by_contra hcon
    push Not at hcon
    have hf : ∃ n, homogeneousComponentPoly n f ∉ I := by
      by_contra h; push Not at h; exact hcon.1 (mem_map_coe_of_homogeneousComponentPoly_mem I hI h)
    have hg : ∃ n, homogeneousComponentPoly n g ∉ I := by
      by_contra h; push Not at h; exact hcon.2 (mem_map_coe_of_homogeneousComponentPoly_mem I hI h)
    classical
    set a := Nat.find hf with ha
    set b := Nat.find hg with hb
    have key := homogeneousComponentPoly_mem_of_mem_map I hI hfg (a + b)
    rw [homogeneousComponentPoly_mul] at key
    have hrest : ∀ k ∈ (Finset.range (a + b + 1)).erase a, homogeneousComponentPoly k f * homogeneousComponentPoly (a + b - k) g ∈ I := by
      intro k hk
      have hka := Finset.ne_of_mem_erase hk
      have hkr := Finset.mem_range.1 (Finset.mem_of_mem_erase hk)
      rcases lt_or_gt_of_ne hka with h | h
      · exact I.mul_mem_right _ (not_not.1 (Nat.find_min hf h))
      · exact I.mul_mem_left _ (not_not.1 (Nat.find_min hg (show a + b - k < b by omega)))
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 (by omega : a < a + b + 1))] at key
    have hab := (I.add_mem_iff_left (I.sum_mem hrest)).1 key
    rw [Nat.add_sub_cancel_left] at hab
    rcases hP.mem_or_mem hab with h | h
    · exact Nat.find_spec hf h
    · exact Nat.find_spec hg h

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.HomogeneousExpansion

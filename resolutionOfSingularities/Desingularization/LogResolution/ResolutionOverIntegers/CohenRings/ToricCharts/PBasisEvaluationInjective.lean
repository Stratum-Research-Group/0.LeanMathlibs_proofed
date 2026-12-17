import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricPBasisChart
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.FieldTheory.Finite.Basic
universe u v

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace AugmentationIdealFlatness
open IsLocalRing MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime]

theorem eval₂Hom_injective_of_isPBasis {K : Type u} [Field K] [CharP K p] {e : ℕ} (s : Fin e → K) (hs : IsPBasis p s) :
    Function.Injective (eval₂Hom (ZMod.castHom (dvd_refl p) K) s) := by
  classical
  set φ := ZMod.castHom (dvd_refl p) K with hφ
  have hp1 : 1 < p := hp.out.one_lt
  have hφinj : Function.Injective φ := φ.injective
  rw [injective_iff_map_eq_zero]
  intro f hf
  induction hn : f.totalDegree using Nat.strong_induction_on generalizing f with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0, totalDegree_eq_zero_iff_eq_C] at hn
    rw [hn] at hf ⊢
    rw [eval₂Hom_C] at hf
    rw [hφinj (hf.trans (map_zero φ).symm), map_zero]
  let qm : (Fin e →₀ ℕ) → (Fin e →₀ ℕ) := fun m => Finsupp.mapRange (· / p) (Nat.zero_div p) m
  let rm : (Fin e →₀ ℕ) → (Fin e → Fin p) := fun m i => ⟨m i % p, Nat.mod_lt _ hp.out.pos⟩
  let g : (Fin e → Fin p) → MvPolynomial (Fin e) (ZMod p) := fun a =>
    ∑ m ∈ f.support.filter (fun m => rm m = a), monomial (qm m) (coeff m f)
  have hqm : ∀ m i, qm m i = m i / p := fun m i => Finsupp.mapRange_apply (hf := Nat.zero_div p)
  have hmon : ∀ (d : Fin e →₀ ℕ) (c : ZMod p),
      eval₂Hom φ s (monomial d c) = φ c * ∏ i, s i ^ d i := by
    intro d c
    rw [eval₂Hom_monomial, Finsupp.prod_pow]
  have hsplit : ∀ m : Fin e →₀ ℕ, ∏ i, s i ^ m i = (∏ i, s i ^ ((rm m i : Fin p) : ℕ)) * (∏ i, s i ^ qm m i) ^ p := by
    intro m
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [hqm, ← pow_mul, ← pow_add]
    congr 1
    simp only [rm]
    rw [mul_comm, Nat.mod_add_div]
  have hfrob : ∀ c : ZMod p, φ c ^ p = φ c := fun c => by rw [← map_pow, ZMod.pow_card]
  have heval : eval₂Hom φ s f =
      ∑ a, (∏ i, s i ^ ((a i : Fin p) : ℕ)) * (eval₂Hom φ s (g a)) ^ p := by
    have h1 : ∀ a, (∏ i, s i ^ ((a i : Fin p) : ℕ)) * (eval₂Hom φ s (g a)) ^ p =
        ∑ m ∈ f.support.filter (fun m => rm m = a), φ (coeff m f) * ∏ i, s i ^ m i := by
      intro a
      simp only [g, map_sum, hmon]
      rw [sum_pow_char, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m hm => ?_)
      rw [(Finset.mem_filter.mp hm).2.symm, hsplit m, mul_pow, hfrob]
      ring
    simp only [h1]
    rw [Finset.sum_fiberwise f.support rm (fun m => φ (coeff m f) * ∏ i, s i ^ m i)]
    change eval₂ φ s f = _
    rw [eval₂_eq']
  have hga : ∀ a, eval₂Hom φ s (g a) = 0 := by
    have hli := Fintype.linearIndependent_iff.mp hs.1
      (fun a => (⟨(eval₂Hom φ s (g a)) ^ p, ⟨eval₂Hom φ s (g a), rfl⟩⟩ : (frobenius K p).fieldRange))
      (by rw [← hf, heval]; refine Finset.sum_congr rfl (fun a _ => ?_); rw [mul_comm]; rfl)
    intro a
    have := congrArg Subtype.val (hli a)
    exact pow_eq_zero_iff hp.out.ne_zero |>.mp this
  have hdeg : ∀ a, (g a).totalDegree < n := by
    intro a
    refine lt_of_le_of_lt (totalDegree_finsetSum _ _) ?_
    rw [Finset.sup_lt_iff (by simpa using hpos)]
    intro m hm
    refine lt_of_le_of_lt (totalDegree_monomial_le _ _) ?_
    have hmS := (Finset.mem_filter.mp hm).1
    by_cases hm0 : m = 0
    · have : qm m = 0 := by ext i; rw [hqm, hm0]; simp
      rw [this]; simpa using hpos
    · refine lt_of_lt_of_le ?_ (hn ▸ le_totalDegree hmS)
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
      obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
        by_contra h; push Not at h; exact hm0 (Finsupp.ext h)
      refine Finset.sum_lt_sum (fun j _ => by rw [hqm]; exact Nat.div_le_self _ _) ⟨i, Finset.mem_univ _, ?_⟩
      rw [hqm]; exact Nat.div_lt_self (Nat.pos_of_ne_zero hi) hp1
  have hg0 : ∀ a, g a = 0 := fun a => ih _ (hn ▸ hdeg a) (g a) (hga a) rfl
  ext m
  rw [MvPolynomial.coeff_zero_apply]
  by_contra hc
  have hmS : m ∈ f.support := mem_support_iff.mpr hc
  have hco : coeff (qm m) (g (rm m)) = coeff m f := by
    simp only [g, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single m]
    · simp
    · intro m' hm' hne
      rw [if_neg]
      intro hq
      apply hne
      ext i
      have h1 : m' i % p = m i % p := congrArg Fin.val (congrFun (Finset.mem_filter.mp hm').2 i)
      have h2 : m' i / p = m i / p := by rw [← hqm m' i, ← hqm m i, hq]
      rw [← Nat.mod_add_div (m' i) p, ← Nat.mod_add_div (m i) p, h1, h2]
    · intro h
      exfalso
      apply h
      simp only [Finset.mem_filter]
      exact ⟨hmS, by trivial⟩
  rw [hg0, MvPolynomial.coeff_zero_apply] at hco
  exact hc hco.symm

theorem ringKrullDim_le_of_map_maximalIdeal {B : Type u} {C : Type v} [CommRing B] [CommRing C] [IsLocalRing B]
    [IsLocalRing C] [IsNoetherianRing B] [IsNoetherianRing C] (f : B →+* C)
    (hmap : (maximalIdeal B).map f = maximalIdeal C) : ringKrullDim C ≤ ringKrullDim B := by
  classical
  obtain ⟨s, hs, hcard⟩ := Ideal.exists_finset_card_eq_height_of_isNoetherianRing (maximalIdeal B)
  have hsle : Ideal.span (s : Set B) ≤ maximalIdeal B := hs.1.2
  have hrad : (Ideal.span (s : Set B)).radical = maximalIdeal B := by
    apply le_antisymm
    · exact (Ideal.radical_mono hsle).trans (Ideal.IsPrime.radical (maximalIdeal.isMaximal B).isPrime).le
    · rw [Ideal.radical_eq_sInf]
      refine le_sInf (fun J hJ => ?_)
      exact hs.2 ⟨hJ.2, hJ.1⟩ (IsLocalRing.le_maximalIdeal hJ.2.ne_top)
  obtain ⟨N, hN⟩ := Ideal.exists_radical_pow_le_of_fg (Ideal.span (s : Set B)) (IsNoetherian.noetherian _)
  rw [hrad] at hN
  set t := s.image f
  have hspan : Ideal.span (t : Set C) = (Ideal.span (s : Set B)).map f := by
    rw [Ideal.map_span, Finset.coe_image]
  have hmin : maximalIdeal C ∈ (Ideal.span (t : Set C)).minimalPrimes := by
    refine ⟨⟨(maximalIdeal.isMaximal C).isPrime, ?_⟩, fun J hJ hJle => ?_⟩
    · rw [hspan, ← hmap]; exact Ideal.map_mono hsle
    · refine hJ.1.le_of_pow_le (n := N) ?_
      rw [← hmap, ← Ideal.map_pow]
      exact (Ideal.map_mono hN).trans (hspan ▸ hJ.2)
  have h1 := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
  have h2 : ((maximalIdeal C).height : WithBot ℕ∞) ≤ ((maximalIdeal B).height : WithBot ℕ∞) := by
    refine WithBot.coe_le_coe.mpr (h1.trans ?_)
    rw [← hcard]
    exact_mod_cast Finset.card_image_le
  rwa [IsLocalRing.maximalIdeal_height_eq_ringKrullDim, IsLocalRing.maximalIdeal_height_eq_ringKrullDim] at h2

end AugmentationIdealFlatness
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts

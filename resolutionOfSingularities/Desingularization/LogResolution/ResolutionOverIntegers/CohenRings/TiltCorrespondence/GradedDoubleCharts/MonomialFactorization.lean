import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.PrimeElementsIn
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ClosedUnitBall
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R : Subalgebra k K}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm.dividesIn_trans {a b c : K} (h1 : DividesIn R a b) (h2 : DividesIn R b c) : DividesIn R a c := by
  obtain ⟨d, hd, rfl⟩ := h1
  obtain ⟨e, he, rfl⟩ := h2
  exact ⟨e * d, mul_mem he hd, by ring⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm.dividesIn_mul_left {a b : K} (c : K) (hc : c ∈ R) (h : DividesIn R a b) : DividesIn R a (c * b) := by
  obtain ⟨d, hd, rfl⟩ := h
  exact ⟨c * d, mul_mem hc hd, by ring⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm.dividesIn_self_pow {a : K} {e : ℕ} (ha : a ∈ R) (he : e ≠ 0) : DividesIn R a (a ^ e) :=
  ⟨a ^ (e - 1), pow_mem ha _, by rw [← pow_succ]; congr 1; omega⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm.exists_equiv_of_prod_pow_eq_unit_mul_prod_pow {n r : ℕ} (x : Fin n → K) (α₁ : Fin n → ℕ) (xs : Finset (Fin n)) (hα0 : ∀ l ∉ xs, α₁ l = 0)
    (hα1 : ∀ l ∈ xs, α₁ l ≠ 0) (xc : Fin r → K) (α : Fin r → ℕ) (hx : ∀ l, x l ∈ R) (hxc : ∀ i, xc i ∈ R)
    (I : Finset (Fin r)) (hIP : ∀ i ∈ I, IsPrimeElementIn R (xc i) ∧ ¬ IsUnitIn R (xc i)) (hIU : ∀ i ∉ I, IsUnitIn R (xc i))
    (hsame : ∀ i ∈ I, ∀ i' ∈ I, (∃ v, IsUnitIn R v ∧ xc i = v * xc i') → i = i')
    (hprime : ∀ l ∈ xs, IsUnitIn R (x l) ∨ IsPrimeElementIn R (x l))
    (hna : ∀ l ∈ xs, ∀ l' ∈ xs, l ≠ l' → ¬ IsUnitIn R (x l) → ¬ IsUnitIn R (x l') → ¬ ∃ w ∈ R, x l = w * x l')
    (hαpos : ∀ i, 1 ≤ α i) (w₀ : K) (hw₀ : IsUnitIn R w₀) (hw : ∏ l, x l ^ α₁ l = w₀ * ∏ i, xc i ^ α i) :
    ∃ (J : Finset (Fin n)) (μ : {i // i ∈ I} ≃ {l // l ∈ J}),
      J ⊆ xs ∧ (∀ l ∈ xs, l ∉ J → IsUnitIn R (x l)) ∧ (∀ i (hi : i ∈ I), α₁ (μ ⟨i, hi⟩).1 = α i) ∧
      (∀ i (hi : i ∈ I), ∃ u, IsUnitIn R u ∧ x (μ ⟨i, hi⟩).1 = u * xc i) := by
  classical
  set J := xs.filter (fun l => ¬ IsUnitIn R (x l)) with hJ
  have hJxs : J ⊆ xs := Finset.filter_subset _ _
  have hJP : ∀ l ∈ J, IsPrimeElementIn R (x l) ∧ ¬ IsUnitIn R (x l) := fun l hl => by
    obtain ⟨hlx, hnu⟩ := Finset.mem_filter.1 hl
    exact ⟨(hprime l hlx).resolve_left hnu, hnu⟩
  have hxU : ∀ l ∈ xs, l ∉ J → IsUnitIn R (x l) := fun l hl hlJ => by
    by_contra h; exact hlJ (Finset.mem_filter.2 ⟨hl, h⟩)
  have hxc_eq : ∏ i, xc i ^ α i = w₀⁻¹ * ∏ l, x l ^ α₁ l := by
    rw [hw, ← mul_assoc, inv_mul_cancel₀ hw₀.2.1, one_mul]
  have hmatch : ∀ l : {l // l ∈ J}, ∃ i, i ∈ I ∧ ∃ v, IsUnitIn R v ∧ x l.1 = v * xc i := by
    intro ⟨l, hl⟩
    obtain ⟨hP, hnu⟩ := hJP l hl
    have hd : DividesIn R (x l) (∏ i ∈ Finset.univ, xc i ^ α i) := by
      rw [hxc_eq]
      refine dividesIn_mul_left _ hw₀.2.2 (dividesIn_trans (dividesIn_self_pow (hx l) (hα1 l (hJxs hl))) ?_)
      have := pow_dividesIn_mul_prod_pow x hx Finset.univ (one_mem R) α₁ (Finset.mem_univ l)
      rwa [one_mul] at this
    obtain ⟨i, -, -, hdi⟩ := exists_dividesIn_of_dividesIn_prod_pow hP hnu xc α hxc Finset.univ hd
    by_cases hi : i ∈ I
    · obtain ⟨v, hv, he⟩ := exists_isUnitIn_eq_mul_of_dividesIn (hx l) hnu (hIP i hi).1 hdi
      refine ⟨i, hi, v⁻¹, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts.isUnitIn_inv hv, ?_⟩
      rw [he, ← mul_assoc, inv_mul_cancel₀ hv.2.1, one_mul]
    · exact absurd (isUnitIn_of_dividesIn_one (hx l) (dividesIn_one_of_dividesIn_isUnitIn (hIU i hi) hdi)) hnu
  choose f hfI hfv using hmatch
  let ν : {l // l ∈ J} → {i // i ∈ I} := fun l => ⟨f l, hfI l⟩
  have hinj : Function.Injective ν := by
    intro l l' hll
    have hf : f l = f l' := congrArg Subtype.val hll
    by_contra hne
    obtain ⟨v, hv, he⟩ := hfv l
    obtain ⟨v', hv', he'⟩ := hfv l'
    apply hna l.1 (hJxs l.2) l'.1 (hJxs l'.2) (fun h => hne (Subtype.ext h)) (hJP l.1 l.2).2 (hJP l'.1 l'.2).2
    refine ⟨v * v'⁻¹, mul_mem hv.1 hv'.2.2, ?_⟩
    rw [he, he', hf, mul_assoc, ← mul_assoc v'⁻¹, inv_mul_cancel₀ hv'.2.1, one_mul]
  have hsurj : Function.Surjective ν := by
    intro ⟨i, hi⟩
    obtain ⟨hP, hnu⟩ := hIP i hi
    have hd : DividesIn R (xc i) (∏ l ∈ Finset.univ, x l ^ α₁ l) := by
      rw [hw]
      refine dividesIn_mul_left _ hw₀.1 (dividesIn_trans (dividesIn_self_pow (e := α i) (hxc i) (by have := hαpos i; omega)) ?_)
      · have := pow_dividesIn_mul_prod_pow xc hxc Finset.univ (one_mem R) α (Finset.mem_univ i)
        rwa [one_mul] at this
    obtain ⟨l, -, hαl, hdl⟩ := exists_dividesIn_of_dividesIn_prod_pow hP hnu x α₁ hx Finset.univ hd
    have hlxs : l ∈ xs := by by_contra h; exact hαl (hα0 l h)
    have hlJ : l ∈ J := by
      refine Finset.mem_filter.2 ⟨hlxs, fun hu => hnu ?_⟩
      exact isUnitIn_of_dividesIn_one (hxc i) (dividesIn_one_of_dividesIn_isUnitIn hu hdl)
    refine ⟨⟨l, hlJ⟩, Subtype.ext ?_⟩
    obtain ⟨v, hv, he⟩ := hfv ⟨l, hlJ⟩
    obtain ⟨v'', hv'', he''⟩ := exists_isUnitIn_eq_mul_of_dividesIn (hxc i) hnu (hJP l hlJ).1 hdl
    refine hsame _ (hfI ⟨l, hlJ⟩) i hi ⟨v⁻¹ * v'', ExistsZariskiChartOnPolynomialExtension.isUnitIn_mul (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts.isUnitIn_inv hv) hv'', ?_⟩
    rw [mul_assoc, ← he'', he, ← mul_assoc, inv_mul_cancel₀ hv.2.1, one_mul]
  let μ : {i // i ∈ I} ≃ {l // l ∈ J} := (Equiv.ofBijective ν ⟨hinj, hsurj⟩).symm
  have hνμ : ∀ i : {i // i ∈ I}, f (μ i) = i.1 := fun i =>
    congrArg Subtype.val ((Equiv.ofBijective ν ⟨hinj, hsurj⟩).apply_symm_apply i)
  have hunit' : ∀ i : {i // i ∈ I}, ∃ u, IsUnitIn R u ∧ x (μ i).1 = u * xc i.1 := fun i => by
    obtain ⟨v, hv, he⟩ := hfv (μ i)
    exact ⟨v, hv, by rw [he, hνμ]⟩
  choose V hV hVe using hunit'
  set e' : Fin r → ℕ := fun i => if hi : i ∈ I then α₁ (μ ⟨i, hi⟩).1 else 0 with he'
  have hL : ∏ l, x l ^ α₁ l =
      ((∏ i : {i // i ∈ I}, V i ^ α₁ (μ i).1) * ∏ l ∈ Jᶜ, x l ^ α₁ l) * ∏ i ∈ I, xc i ^ e' i := by
    rw [← Finset.prod_mul_prod_compl J (fun l => x l ^ α₁ l)]
    have h1 : ∏ l ∈ J, x l ^ α₁ l = ∏ i : {i // i ∈ I}, x (μ i).1 ^ α₁ (μ i).1 := by
      rw [← Finset.prod_coe_sort J, ← Equiv.prod_comp μ]
    have h2 : ∏ i ∈ I, xc i ^ e' i = ∏ i : {i // i ∈ I}, xc i.1 ^ α₁ (μ i).1 := by
      rw [← Finset.prod_coe_sort I]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [e', dif_pos i.2]
    have h3 : ∏ i : {i // i ∈ I}, x (μ i).1 ^ α₁ (μ i).1 =
        (∏ i : {i // i ∈ I}, V i ^ α₁ (μ i).1) * ∏ i : {i // i ∈ I}, xc i.1 ^ α₁ (μ i).1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by rw [hVe i, mul_pow]
    rw [h1, h2, h3]; ring
  have hRr : ∏ i, xc i ^ α i = (∏ i ∈ Iᶜ, xc i ^ α i) * ∏ i ∈ I, xc i ^ α i := by
    rw [mul_comm, Finset.prod_mul_prod_compl]
  have hU₁ : IsUnitIn R ((∏ i : {i // i ∈ I}, V i ^ α₁ (μ i).1) * ∏ l ∈ Jᶜ, x l ^ α₁ l) := by
    refine ExistsZariskiChartOnPolynomialExtension.isUnitIn_mul (isUnitIn_prod _ _ fun i _ => isUnitIn_pow (hV i) _) (isUnitIn_prod _ _ fun l hl => ?_)
    by_cases hlx : l ∈ xs
    · exact isUnitIn_pow (hxU l hlx (Finset.mem_compl.1 hl)) _
    · rw [hα0 l hlx, pow_zero]; exact ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩
  have hU₂ : IsUnitIn R (w₀ * ∏ i ∈ Iᶜ, xc i ^ α i) :=
    ExistsZariskiChartOnPolynomialExtension.isUnitIn_mul hw₀ (isUnitIn_prod _ _ fun i hi => isUnitIn_pow (hIU i (Finset.mem_compl.1 hi)) _)
  have heq : ((∏ i : {i // i ∈ I}, V i ^ α₁ (μ i).1) * ∏ l ∈ Jᶜ, x l ^ α₁ l) * ∏ i ∈ I, xc i ^ e' i =
      (w₀ * ∏ i ∈ Iᶜ, xc i ^ α i) * ∏ i ∈ I, xc i ^ α i := by
    rw [← hL, hw, hRr]; ring
  have hpair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ DividesIn R (xc i) (xc j) := fun i hi j hj hne hd => by
    obtain ⟨v, hv, he⟩ := exists_isUnitIn_eq_mul_of_dividesIn (hxc i) (hIP i hi).2 (hIP j hj).1 hd
    exact hne (hsame j hj i hi ⟨v, hv, he⟩).symm
  have hexp := exponent_eq_of_unit_mul_prod_pow_eq xc hxc I (fun i hi => (hIP i hi).1) (fun i hi => (hIP i hi).2) hpair hU₁ hU₂ e' α heq
  refine ⟨J, μ, hJxs, hxU, fun i hi => ?_, fun i hi => ⟨V ⟨i, hi⟩, hV _, hVe _⟩⟩
  have := hexp i hi
  simp only [e', dif_pos hi] at this
  exact this

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm

import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
import Desingularization.LogResolution.FFiniteResolution.PBasis.RegularLocalFormCoefficients
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
open IsLocalRing MvPowerSeries
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.ChartPrimeIdeals
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

theorem mem_of_forall_exists_sub_mem_maximalIdeal_pow {S : Type u} [CommRing S] [IsNoetherianRing S] [IsLocalRing S] (I : Ideal S) (g : S)
    (h : ∀ N, ∃ a ∈ I, g - a ∈ maximalIdeal S ^ N) : g ∈ I := by
  have hb := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := S ⧸ I) (maximalIdeal S) Ideal.IsPrime.ne_top'
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Submodule.mem_bot S, ← hb, Submodule.mem_iInf]
  intro N
  obtain ⟨a, ha, hg⟩ := h N
  have e : Ideal.Quotient.mk I g = (g - a) • (1 : S ⧸ I) := by
    rw [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq, map_sub, Ideal.Quotient.eq_zero_iff_mem.2 ha, sub_zero]
  rw [e]
  exact Submodule.smul_mem_smul hg Submodule.mem_top

theorem coeff_mul_monomial_of_degree_eq {κ ι : Type*} [CommRing κ] [DecidableEq ι] (f : MvPowerSeries ι κ) (a b : ι →₀ ℕ)
    (hd : b.degree = a.degree) : coeff a (f * monomial b 1) = if b = a then constantCoeff f else 0 := by
  rw [coeff_mul_monomial]
  by_cases hab : b = a
  · subst hab; simp
  · rw [if_neg hab]
    split_ifs with hle
    · exfalso
      apply hab
      have h1 : a = b + (a - b) := (add_tsub_cancel_of_le hle).symm
      have h2 : (a - b).degree = 0 := by
        have := congrArg Finsupp.degree h1
        rw [map_add] at this; omega
      rw [Finsupp.degree_eq_zero_iff] at h2
      rw [h1, h2, add_zero]
    · rfl

theorem isPrime_span_image_and_not_mem {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [CharP R p] [IsNoetherianRing R] [IsLocalRing R]
    {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → R) (ht : IsPBasis p t) {d : ℕ} (e : Fin d → ι)
    (he : Function.Injective e) (hm : Ideal.span (Set.range (t ∘ e)) = maximalIdeal R) (J : Fin d → Prop) :
    (Ideal.span ((t ∘ e) '' {j | J j})).IsPrime ∧ ∀ i, ¬ J i → t (e i) ∉ Ideal.span ((t ∘ e) '' {j | J j}) := by
  classical
  obtain ⟨T, ⟨hT, hT0⟩, -⟩ := PBasisComponents.existsUniqueTaylorMap (p := p) R t ht
  let a : ι → ResidueField R := fun i => if ∃ j, J j ∧ e j = i then 0 else 1
  let φ : R →+* MvPowerSeries ι (ResidueField R) :=
    (rescale a).comp ((MvPowerSeries.map (residue R)).comp T)
  have hφ0 : ∀ g, constantCoeff (φ g) = residue R g := fun g => by
    rw [← coeff_zero_eq_constantCoeff_apply]
    show coeff 0 (rescale a (MvPowerSeries.map (residue R) (T g))) = _
    rw [coeff_rescale, coeff_map, coeff_zero_eq_constantCoeff_apply, hT0]; simp
  have hum : ∀ j, t (e j) ∈ maximalIdeal R := fun j => hm ▸ Ideal.subset_span ⟨j, rfl⟩
  have hφu : ∀ j, φ (t (e j)) = if J j then 0 else X (e j) := fun j => by
    have h1 : MvPowerSeries.map (residue R) (T (t (e j))) = X (e j) := by
      rw [hT, map_add, map_X]
      have : MvPowerSeries.map (σ := ι) (residue R) (algebraMap R (MvPowerSeries ι R) (t (e j))) = 0 := by
        show MvPowerSeries.map (residue R) (C (t (e j))) = 0
        rw [map_C, (residue_eq_zero_iff _).2 (hum j), map_zero]
      rw [this, zero_add]
    show rescale a (MvPowerSeries.map (residue R) (T (t (e j)))) = _
    rw [h1]
    ext n
    rw [coeff_rescale, coeff_X]
    by_cases hn : n = Finsupp.single (e j) 1
    · subst hn
      by_cases hj : J j
      · have : a (e j) = 0 := if_pos ⟨j, hj, rfl⟩
        simp [hj, this]
      · have : a (e j) = 1 := if_neg (by rintro ⟨j', hj', h⟩; exact hj (he h ▸ hj'))
        simp [hj, this, coeff_X]
    · by_cases hj : J j <;> simp [hn, hj, coeff_X]
  set I := Ideal.span ((t ∘ e) '' {j | J j}) with hI
  have hIφ : ∀ f ∈ I, φ f = 0 := fun f hf => by
    have : I ≤ RingHom.ker φ := Ideal.span_le.2 (by
      rintro _ ⟨j, hj, rfl⟩
      show φ (t (e j)) = 0
      rw [hφu, if_pos (show J j from hj)])
    exact this hf
  have hker : ∀ f, φ f = 0 → f ∈ I := fun f hf => by
    refine mem_of_forall_exists_sub_mem_maximalIdeal_pow I f fun N => ?_
    induction N with
    | zero => exact ⟨0, I.zero_mem, by simp⟩
    | succ N ih =>
      obtain ⟨b, hb, hfb⟩ := ih
      rw [← hm] at hfb
      obtain ⟨G, hG, hev⟩ := PBasisComponents.exists_isHomogeneous_eval_eq_of_mem_span_pow (t ∘ e) N _ hfb
      have hdeg : ∀ α ∈ G.support, α.degree = N := fun α hα => by
        have := hG (MvPolynomial.mem_support_iff.1 hα)
        rw [← this, Finsupp.degree_eq_weight_one]; rfl
      let mo : (Fin d →₀ ℕ) → R := fun α => ∏ j, t (e j) ^ α j
      have hsum : f - b = ∑ α ∈ G.support, G.coeff α * mo α := by
        rw [← hev, MvPolynomial.eval_eq']; rfl
      let good : (Fin d →₀ ℕ) → Prop := fun α => ∀ j, J j → α j = 0
      have hmoI : ∀ α, ¬ good α → mo α ∈ I := fun α hα => by
        simp only [good, not_forall] at hα
        obtain ⟨j, hj, h0⟩ := hα
        show ∏ j, t (e j) ^ α j ∈ I
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
        exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (Ideal.subset_span (show t (e j) ∈ (t ∘ e) '' {j | J j} from ⟨j, hj, rfl⟩)) _ (Nat.pos_of_ne_zero h0))
      have hφmo : ∀ α, good α → φ (mo α) = monomial (α.mapDomain e) 1 := fun α hα => by
        have h1 : φ (mo α) = ∏ j, (monomial (Finsupp.single (e j) (α j)) 1 : MvPowerSeries ι (ResidueField R)) := by
          simp only [mo, map_prod, map_pow, hφu]
          refine Finset.prod_congr rfl fun j _ => ?_
          by_cases hj : J j
          · simp [hj, hα j hj]
          · rw [if_neg hj, X_pow_eq]
        have h2 : ∀ s : Finset (Fin d), ∏ j ∈ s, (monomial (Finsupp.single (e j) (α j)) 1 : MvPowerSeries ι (ResidueField R)) =
            monomial (∑ j ∈ s, Finsupp.single (e j) (α j)) 1 := fun s => by
          induction s using Finset.induction_on with
          | empty => simp
          | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, monomial_mul_monomial, one_mul]
        rw [h1, h2, Finsupp.mapDomain, Finsupp.sum_fintype _ _ (by simp)]
      have hdm : ∀ α : Fin d →₀ ℕ, (α.mapDomain e).degree = α.degree := fun α => by
        rw [Finsupp.mapDomain, Finsupp.sum, map_sum]
        simp only [Finsupp.degree_single]
        rfl
      have hcoef : ∀ α ∈ G.support, good α → G.coeff α ∈ maximalIdeal R := fun α hα hg => by
        have h0 : φ (f - b) = 0 := by rw [map_sub, hf, hIφ b hb, sub_zero]
        have h1 := congrArg (coeff (α.mapDomain e)) h0
        rw [hsum, map_sum, map_sum, map_zero, Finset.sum_eq_single α] at h1
        · rw [map_mul, hφmo α hg, coeff_mul_monomial_of_degree_eq _ _ _ rfl, if_pos rfl, hφ0] at h1
          exact (residue_eq_zero_iff _).1 h1
        · intro β hβ hne
          by_cases hgβ : good β
          · rw [map_mul, hφmo β hgβ, coeff_mul_monomial_of_degree_eq _ _ _ (by rw [hdm, hdm, hdeg β hβ, hdeg α hα]), if_neg]
            exact fun h => hne (Finsupp.mapDomain_injective he h)
          · rw [hIφ _ (I.mul_mem_left _ (hmoI β hgβ)), map_zero]
        · intro h; exact absurd hα h
      refine ⟨b + ∑ α ∈ G.support.filter (fun α => ¬ good α), G.coeff α * mo α,
        I.add_mem hb (I.sum_mem fun α hα => I.mul_mem_left _ (hmoI α (Finset.mem_filter.1 hα).2)), ?_⟩
      have hsplit : f - (b + ∑ α ∈ G.support.filter (fun α => ¬ good α), G.coeff α * mo α) =
          ∑ α ∈ G.support.filter good, G.coeff α * mo α := by
        rw [← sub_sub, hsum, ← Finset.sum_filter_add_sum_filter_not G.support good, add_sub_cancel_right]
      rw [hsplit, pow_succ']
      refine Ideal.sum_mem _ fun α hα => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hα
      refine Ideal.mul_mem_mul (hcoef α h1 h2) ?_
      rw [← hdeg α h1, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
      exact Ideal.prod_mem_prod fun j _ => Ideal.pow_mem_pow (hum j) _
  have : IsDomain (MvPowerSeries ι (ResidueField R)) := NoZeroDivisors.to_isDomain _
  have hIk : I = RingHom.ker φ := le_antisymm hIφ hker
  refine ⟨hIk ▸ RingHom.ker_isPrime φ, fun i hi h => ?_⟩
  have := hIφ _ h
  rw [hφu, if_neg hi] at this
  have h1 := congrArg (coeff (Finsupp.single (e i) 1)) this
  simp [coeff_X] at h1

end Desingularization.LogResolution.ThickLocalUniformization.ChartPrimeIdeals

import Mathlib
import Foliation.Compat.Regularity.RegularLocalRingIsDomain
import Foliation.CodimOne.PowerSeries.RegularityAndDerivations

universe u v w

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing

theorem isRegularLocalRing_quotient_of_independent_mod_sq : ∀ (n : ℕ) {B : Type u} [CommRing B] [IsRegularLocalRing B] (y : Fin n → B),
    (∀ i, y i ∈ maximalIdeal B) → (∀ b : Fin n → B, ∑ i, b i * y i ∈ maximalIdeal B ^ 2 → ∀ i, b i ∈ maximalIdeal B) →
    IsRegularLocalRing (B ⧸ Ideal.span (Set.range y)) := by
  intro n
  induction n with
  | zero =>
    intro B _ _ y _ _
    have e : Ideal.span (Set.range y) = ⊥ := by
      rw [Set.range_eq_empty, Ideal.span_empty]
    exact IsRegularLocalRing.of_ringEquiv ((RingEquiv.quotientBot B).symm.trans (Ideal.quotEquivOfEq e.symm))
  | succ n ih =>
    intro B _ _ y hy hind
    have hy0 : y 0 ∉ maximalIdeal B ^ 2 := by
      intro h
      have := hind (Pi.single 0 1) (by
        rw [Finset.sum_eq_single (0 : Fin (n + 1))]
        · simpa using h
        · intro b _ hb; simp [Pi.single_apply, hb]
        · simp)
      have h1 := this 0
      simp only [Pi.single_eq_same] at h1
      exact (maximalIdeal.isMaximal B).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    haveI hB1 : IsRegularLocalRing (B ⧸ Ideal.span ({y 0} : Set B)) :=
      Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isRegularLocalRing_quotient_span_singleton (hy 0) hy0
    set I := Ideal.span ({y 0} : Set B) with hI
    let mk := Ideal.Quotient.mk I
    have hmk : Function.Surjective mk := Ideal.Quotient.mk_surjective
    have hmax : (maximalIdeal B).map mk = maximalIdeal (B ⧸ I) := map_maximalIdeal_of_surjective mk hmk
    let y' : Fin n → B ⧸ I := fun i => mk (y i.succ)
    have hy' : ∀ i, y' i ∈ maximalIdeal (B ⧸ I) := fun i => by
      rw [← hmax]; exact Ideal.mem_map_of_mem _ (hy _)
    have hind' : ∀ b' : Fin n → B ⧸ I, ∑ i, b' i * y' i ∈ maximalIdeal (B ⧸ I) ^ 2 →
        ∀ i, b' i ∈ maximalIdeal (B ⧸ I) := by
      intro b' hb' i
      choose b hb using fun i => hmk (b' i)
      have h1 : mk (∑ i, b i * y i.succ) ∈ ((maximalIdeal B) ^ 2).map mk := by
        rw [Ideal.map_pow, hmax, map_sum]
        simpa [y', hb] using hb'
      obtain ⟨t, ht, hte⟩ := (Ideal.mem_map_iff_of_surjective mk hmk).mp h1
      have h2 : ∑ i, b i * y i.succ - t ∈ I := by
        rw [← Ideal.Quotient.eq]; exact hte.symm
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h2
      have h3 := hind (Fin.cons (-c) b) (by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have : -c * y 0 + ∑ i, b i * y i.succ = t := by rw [neg_mul, hc]; ring
        rw [this]; exact ht)
      have h4 := h3 i.succ
      simp only [Fin.cons_succ] at h4
      rw [← hb i, ← hmax]
      exact Ideal.mem_map_of_mem _ h4
    have hQ := ih y' hy' hind'
    have hspan : Ideal.span (Set.range y') = (Ideal.span (Set.range fun i : Fin n => y i.succ)).map mk := by
      rw [Ideal.map_span, ← Set.range_comp]; rfl
    have hsup : I ⊔ Ideal.span (Set.range fun i : Fin n => y i.succ) = Ideal.span (Set.range y) := by
      rw [hI, ← Ideal.span_union]
      congr 1
      ext x
      constructor
      · rintro (hx | ⟨i, rfl⟩)
        · rw [Set.mem_singleton_iff] at hx; exact ⟨0, hx.symm⟩
        · exact ⟨i.succ, rfl⟩
      · rintro ⟨i, rfl⟩
        cases i using Fin.cases with
        | zero => exact Or.inl rfl
        | succ i => exact Or.inr ⟨i, rfl⟩
    rw [hspan] at hQ
    exact IsRegularLocalRing.of_ringEquiv ((DoubleQuot.quotQuotEquivQuotSup I _).trans (Ideal.quotEquivOfEq hsup))

theorem isRegularLocalRing_fibre_of_dual_derivations {k : Type w} [CommRing k] {O : Type v} [CommRing O] [IsLocalRing O] {B : Type u} [CommRing B]
    [IsRegularLocalRing B] [Algebra k B] [Algebra O B] [IsLocalHom (algebraMap O B)] (n : ℕ) (y : Fin n → O)
    (hspan : Ideal.span (Set.range y) = maximalIdeal O) (d : Fin n → Derivation k B B)
    (hd : ∀ i j, d i (algebraMap O B (y j)) = if i = j then 1 else 0) :
    IsRegularLocalRing (B ⧸ (maximalIdeal O).map (algebraMap O B)) := by
  have hm : (maximalIdeal O).map (algebraMap O B) = Ideal.span (Set.range fun j => algebraMap O B (y j)) := by
    rw [← hspan, Ideal.map_span, ← Set.range_comp]; rfl
  rw [hm]
  have hyO : ∀ j, y j ∈ maximalIdeal O := fun j => hspan ▸ Ideal.subset_span ⟨j, rfl⟩
  have hyB : ∀ j, algebraMap O B (y j) ∈ maximalIdeal B := fun j =>
    map_nonunit (algebraMap O B) (y j) (hyO j)
  refine isRegularLocalRing_quotient_of_independent_mod_sq n _ hyB fun b hb i => ?_
  have h1 : d i (∑ j, b j * algebraMap O B (y j)) ∈ maximalIdeal B := by
    have := CodimOne.PowerSeries.derivationMapsPowSuccToPow k B (d i) (maximalIdeal B) 1 _ (by rwa [one_add_one_eq_two])
    rwa [pow_one] at this
  rw [map_sum] at h1
  have e : ∑ j, d i (b j * algebraMap O B (y j)) =
      ∑ j, algebraMap O B (y j) * d i (b j) + b i := by
    simp only [Derivation.leibniz, smul_eq_mul, hd, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact add_comm _ _
  rw [e] at h1
  have h2 : ∑ j, algebraMap O B (y j) * d i (b j) ∈ maximalIdeal B :=
    Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (hyB j)
  have := (maximalIdeal B).sub_mem h1 h2
  rwa [add_sub_cancel_left] at this

end Foliation.AllRanks.Local.Slicing

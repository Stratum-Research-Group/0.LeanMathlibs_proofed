import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FaceSaturatedIdeal
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.FaceSaturation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
universe u

section
variable {k : Type u} [CommRing k] {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {p : k} {S : Type u}
  [CommRing S] [Algebra (AddMonoidAlgebra k Q) S] {z : Ideal S} [z.IsPrime] {FF : S}

theorem exists_finsupp_sum_eq_of_mem_monomialIdeal (T : Type u) [CommRing T] [Algebra (AddMonoidAlgebra k Q) T] {E : Set (Fin r → ℤ)}
    {x : T} (hx : x ∈ monomialIdeal k Q T E) : ∃ h : (Fin r → ℤ) →₀ T, ↑h.support ⊆ E ∧
      x = h.sum (fun q a => monomialOrZero k Q T q * a) := by
  classical
  refine Submodule.span_induction (p := fun x _ => ∃ h : (Fin r → ℤ) →₀ T, ↑h.support ⊆ E ∧
      x = h.sum (fun q a => monomialOrZero k Q T q * a)) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨q, hq, rfl⟩
    refine ⟨Finsupp.single (q : Fin r → ℤ) 1, ?_, ?_⟩
    · intro y hy
      rw [Finset.mem_coe] at hy
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hy)]; exact hq
    · rw [Finsupp.sum_single_index (by rw [mul_zero]), mul_one, monomialOrZero_eq_monomial_of_mem _ q.2]
  · exact ⟨0, by simp, by simp⟩
  · rintro x y - - ⟨h1, hs1, rfl⟩ ⟨h2, hs2, rfl⟩
    refine ⟨h1 + h2, fun q hq => ?_, ?_⟩
    · rcases Finset.mem_union.mp (Finsupp.support_add hq) with h | h
      · exact hs1 h
      · exact hs2 h
    · rw [Finsupp.sum_add_index' (fun _ => by rw [mul_zero]) (fun _ _ _ => by rw [mul_add])]
  · rintro a x - ⟨h1, hs1, rfl⟩
    refine ⟨a • h1, fun q hq => hs1 (Finsupp.support_smul hq), ?_⟩
    rw [Finsupp.sum_smul_index' (fun _ => by rw [mul_zero]), smul_eq_mul, Finsupp.mul_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    simp only [smul_eq_mul]; ring

theorem exists_sum_monomialOrZero_eq_sum_erase (hyp : FlatToricBoundaryHypotheses k Q p S z FF) (T0 : Finset (Fin r → ℤ)) (hT0 : ∀ q ∈ T0, q ∈ Q)
    (h : (Fin r → ℤ) → LocalizationQuotient z FF) {q q' : Fin r → ℤ} (hq : q ∈ T0) (hq' : q' ∈ T0) (hne : q ≠ q')
    {b f : Fin r → ℤ} (hb : b ∈ Q) (hf : f ∈ unitFace k Q S z) (he : q' + f = q + b) :
    ∃ h1 : (Fin r → ℤ) → LocalizationQuotient z FF, ∑ i ∈ T0, monomialOrZero k Q (LocalizationQuotient z FF) i * h i =
      ∑ i ∈ T0.erase q', monomialOrZero k Q (LocalizationQuotient z FF) i * h1 i := by
  classical
  have hF := isFaceOfSaturated_unitFace hyp
  have hfQ : f ∈ Q := hF.sub _ hf
  have hu : IsUnit (monomialOrZero k Q (LocalizationQuotient z FF) f) := by
    rw [monomialOrZero_eq_monomial_of_mem _ hfQ]; exact isUnit_monomial_of_mem_unitFace ⟨f, hfQ⟩ hf
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  set δ := monomialOrZero k Q (LocalizationQuotient z FF) b * w * h q' with hδ
  refine ⟨fun i => h i + if i = q then δ else 0, ?_⟩
  have hqe : q ∈ T0.erase q' := Finset.mem_erase.mpr ⟨hne, hq⟩
  have hkey : monomialOrZero k Q (LocalizationQuotient z FF) q * δ = monomialOrZero k Q (LocalizationQuotient z FF) q' * h q' := by
    have h1 : monomialOrZero k Q (LocalizationQuotient z FF) q * monomialOrZero k Q (LocalizationQuotient z FF) b = monomialOrZero k Q (LocalizationQuotient z FF) q' * monomialOrZero k Q (LocalizationQuotient z FF) f := by
      rw [← monomialOrZero_add _ (hT0 q hq) hb, ← monomialOrZero_add _ (hT0 q' hq') hfQ, he]
    calc monomialOrZero k Q (LocalizationQuotient z FF) q * δ = (monomialOrZero k Q (LocalizationQuotient z FF) q * monomialOrZero k Q (LocalizationQuotient z FF) b) * w * h q' := by
          rw [hδ]; ring
      _ = monomialOrZero k Q (LocalizationQuotient z FF) q' * (monomialOrZero k Q (LocalizationQuotient z FF) f * w) * h q' := by rw [h1]; ring
      _ = monomialOrZero k Q (LocalizationQuotient z FF) q' * h q' := by rw [hw, mul_one]
  rw [← Finset.add_sum_erase T0 _ hq']
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' (T0.erase q') q, if_pos hqe, hkey, add_comm]

theorem exists_isAntichainModFace_sum_monomialOrZero_eq (hyp : FlatToricBoundaryHypotheses k Q p S z FF) : ∀ (n : ℕ) (T0 : Finset (Fin r → ℤ)), T0.card = n →
    (∀ q ∈ T0, q ∈ Q) → ∀ h : (Fin r → ℤ) → LocalizationQuotient z FF, ∃ T' ⊆ T0, IsAntichainModFace Q (unitFace k Q S z) T' ∧
      ∃ h' : (Fin r → ℤ) → LocalizationQuotient z FF,
        ∑ i ∈ T0, monomialOrZero k Q (LocalizationQuotient z FF) i * h i = ∑ i ∈ T', monomialOrZero k Q (LocalizationQuotient z FF) i * h' i := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T0 hcard hT0 h
    by_cases hanti : IsAntichainModFace Q (unitFace k Q S z) T0
    · exact ⟨T0, subset_refl _, hanti, h, rfl⟩
    · unfold IsAntichainModFace at hanti
      push Not at hanti
      obtain ⟨q, hq, q', hq', ⟨b, hb, f, hf, he⟩, hne⟩ := hanti
      obtain ⟨h1, hsum⟩ := exists_sum_monomialOrZero_eq_sum_erase hyp T0 hT0 h hq hq' hne hb hf he
      have hlt : (T0.erase q').card < n := by
        rw [Finset.card_erase_of_mem hq', ← hcard]
        exact Nat.sub_lt (Finset.card_pos.mpr ⟨q', hq'⟩) one_pos
      obtain ⟨T', hT', hA', h', hs'⟩ := ih _ hlt (T0.erase q') rfl
        (fun x hx => hT0 x (Finset.mem_of_mem_erase hx)) h1
      exact ⟨T', hT'.trans (Finset.erase_subset _ _), hA', h', hsum.trans hs'⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.FaceSaturation

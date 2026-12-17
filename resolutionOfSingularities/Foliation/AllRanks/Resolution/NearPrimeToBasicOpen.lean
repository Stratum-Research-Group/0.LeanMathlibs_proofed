import Foliation.AllRanks.Resolution.ActionAndReesIdeals

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution

open Resolution

section

variable {M : Type u} [CommRing M]

lemma pow_length_mul_prod_mem_rees_sum (T : Finset (M × ℚ)) (T' : Set (M × ℚ)) (u : M)
    (hu : ∀ t ∈ T, u * t.1 ∈ reesOfGens T' t.2) :
    ∀ l : List (M × ℚ), (∀ p ∈ l, p ∈ (T : Set (M × ℚ))) →
      u ^ l.length * (l.map Prod.fst).prod ∈ reesOfGens T' (l.map Prod.snd).sum := by
  intro l
  induction l with
  | nil => intro _; simpa using one_mem_rees T' (le_refl (0 : ℚ))
  | cons p l ih =>
    intro hl
    have hp : p ∈ T := hl p (by simp)
    have ih' := ih fun p' hp' => hl p' (by simp [hp'])
    simp only [List.map_cons, List.prod_cons, List.sum_cons, List.length_cons]
    have e : u ^ (l.length + 1) * (p.1 * (l.map Prod.fst).prod) =
        (u * p.1) * (u ^ l.length * (l.map Prod.fst).prod) := by ring
    rw [e]
    exact mul_mem_rees T' (hu p hp) ih'

theorem exists_notMem_pow_mul_mem_rees_of_filtrationLeAt (q : Ideal M) [hq : q.IsPrime] (T : Finset (M × ℚ)) (T' : Set (M × ℚ))
    (h : FiltrationLeAt q (reesOfGens (T : Set (M × ℚ))) (reesOfGens T')) :
    ∃ u ∉ q, ∀ e, ∀ y ∈ reesOfGens (T : Set (M × ℚ)) e, ∃ n : ℕ, u ^ n * y ∈ reesOfGens T' e := by
  have h1 : ∀ t : T, ∃ u ∉ q, u * (t : M × ℚ).1 ∈ reesOfGens T' (t : M × ℚ).2 := fun t =>
    h _ _ (fst_mem_rees_of_mem_gens (T : Set (M × ℚ)) (Finset.mem_coe.mpr t.2) le_rfl)
  choose U hUq hU using h1
  refine ⟨∏ t : T, U t, ?_, ?_⟩
  · exact (q.primeCompl).prod_mem (fun t _ => hUq t)
  · have hu : ∀ t ∈ T, (∏ t : T, U t) * t.1 ∈ reesOfGens T' t.2 := by
      intro t ht
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem U (Finset.mem_univ (⟨t, ht⟩ : T))
      rw [hc, mul_comm (U _) c, mul_assoc]
      exact Ideal.mul_mem_left _ _ (hU ⟨t, ht⟩)
    intro e y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, hl, he, rfl⟩ := hx
      exact ⟨l.length, rees_le_rees_of_le T' he (pow_length_mul_prod_mem_rees_sum T T' _ hu l hl)⟩
    | zero => exact ⟨0, by simp⟩
    | add x z _ _ hx hz =>
      obtain ⟨n1, h1⟩ := hx
      obtain ⟨n2, h2⟩ := hz
      refine ⟨n1 + n2, ?_⟩
      have e : (∏ t : T, U t) ^ (n1 + n2) * (x + z) =
          (∏ t : T, U t) ^ n2 * ((∏ t : T, U t) ^ n1 * x) +
            (∏ t : T, U t) ^ n1 * ((∏ t : T, U t) ^ n2 * z) := by ring
      rw [e]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h2)
    | smul c x _ hx =>
      obtain ⟨n, hn⟩ := hx
      refine ⟨n, ?_⟩
      rw [smul_eq_mul, mul_left_comm]
      exact Ideal.mul_mem_left _ _ hn

def killingFieldsSubmodule (Δ : DerivationDatum M) (ys : List M) : Submodule M (Fin Δ.rank → M) where
  carrier := Δ.fieldsVanishingOn ys
  add_mem' := by
    intro a b ha hb x hx
    rw [act_add_left, ha x hx, hb x hx, add_zero]
  zero_mem' := by intro x _; exact act_zero_left Δ x
  smul_mem' := by
    intro c a ha x hx
    rw [act_smul_left, ha x hx, mul_zero]

theorem exists_notMem_pow_mul_act_mem_rees_of_stableAt (Δ : DerivationDatum M) (q : Ideal M) [hq : q.IsPrime] (hN : IsNoetherianRing M)
    (T : Finset (M × ℚ)) (ys : List M) (d : ℚ) (hd : 0 ≤ d)
    (h : Δ.StableAt q (reesOfGens (T : Set (M × ℚ))) (Δ.fieldsVanishingOn ys) d) :
    ∃ u ∉ q, ∀ η ∈ Δ.fieldsVanishingOn ys, ∀ e, ∀ y ∈ reesOfGens (T : Set (M × ℚ)) e,
      ∃ n : ℕ, u ^ n * Δ.action η y ∈ reesOfGens (T : Set (M × ℚ)) (e - d) := by
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (killingFieldsSubmodule Δ ys) : (killingFieldsSubmodule Δ ys).FG)
  have hsG : ∀ η ∈ s, η ∈ Δ.fieldsVanishingOn ys := by
    intro η hη
    have : η ∈ killingFieldsSubmodule Δ ys := hs ▸ Submodule.subset_span (Finset.mem_coe.mpr hη)
    exact this
  have h1 : ∀ η : s, ∀ t : T, ∃ u ∉ q,
      u * Δ.action (η : Fin Δ.rank → M) (t : M × ℚ).1 ∈ reesOfGens (T : Set (M × ℚ)) ((t : M × ℚ).2 - d) :=
    fun η t => h η (hsG η η.2) _ _
      (fst_mem_rees_of_mem_gens (T : Set (M × ℚ)) (Finset.mem_coe.mpr t.2) le_rfl)
  choose U hUq hU using h1
  let u : M := ∏ η : s, ∏ t : T, U η t
  refine ⟨u, ?_, ?_⟩
  · exact (q.primeCompl).prod_mem (fun η _ => (q.primeCompl).prod_mem (fun t _ => hUq η t))
  · have hgen : ∀ η ∈ s, Δ.HasDegree (reesOfGens (T : Set (M × ℚ))) (u • η) d := by
      intro η hη
      apply hasDegree_rees_of_gens Δ _ _ hd
      intro p hp
      rw [act_smul_left]
      obtain ⟨c1, hc1⟩ := Finset.dvd_prod_of_mem (fun η : s => ∏ t : T, U η t)
        (Finset.mem_univ (⟨η, hη⟩ : s))
      obtain ⟨c2, hc2⟩ := Finset.dvd_prod_of_mem (U ⟨η, hη⟩)
        (Finset.mem_univ (⟨p, Finset.mem_coe.mp hp⟩ : T))
      have hu : u = U ⟨η, hη⟩ ⟨p, Finset.mem_coe.mp hp⟩ * (c2 * c1) := by
        show (∏ η : s, ∏ t : T, U η t) = _
        rw [hc1, hc2]; ring
      rw [hu, show U ⟨η, hη⟩ ⟨p, Finset.mem_coe.mp hp⟩ * (c2 * c1) * Δ.action η p.1 =
        (c2 * c1) * (U ⟨η, hη⟩ ⟨p, Finset.mem_coe.mp hp⟩ * Δ.action η p.1) by ring]
      exact Ideal.mul_mem_left _ _ (hU ⟨η, hη⟩ ⟨p, Finset.mem_coe.mp hp⟩)
    have hall : ∀ η ∈ killingFieldsSubmodule Δ ys, Δ.HasDegree (reesOfGens (T : Set (M × ℚ))) (u • η) d := by
      intro η hη
      rw [← hs] at hη
      induction hη using Submodule.span_induction with
      | mem x hx => exact hgen x hx
      | zero => intro e y _; rw [smul_zero, act_zero_left]; exact Ideal.zero_mem _
      | add x z _ _ hx hz =>
        intro e y hy
        rw [smul_add, act_add_left]
        exact Ideal.add_mem _ (hx e y hy) (hz e y hy)
      | smul c x _ hx =>
        intro e y hy
        rw [smul_comm, act_smul_left]
        exact Ideal.mul_mem_left _ _ (hx e y hy)
    intro η hη e y hy
    refine ⟨1, ?_⟩
    rw [pow_one, ← act_smul_left]
    exact hall η hη e y hy

end

theorem exists_basicOpen_of_filtrationLeAt_and_stableAt_rees : AnyUniverse.PointwiseNearPrimeUniform.{u} := by
  intro M _ Δ q hD hq
  have := hq
  exact ⟨fun T T' h => exists_notMem_pow_mul_mem_rees_of_filtrationLeAt q T T' h,
    fun T ys d hd h => exists_notMem_pow_mul_act_mem_rees_of_stableAt Δ q hD.1 T ys d hd h⟩

end Foliation.AllRanks.Resolution

end

import Desingularization.WeakFactorization.ToricRealization.CoordinateOrthants
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators

namespace Desingularization.WeakFactorization.ToricRealization
open Desingularization.WeakFactorization

variable {m : ℕ}
theorem single_one_injective : Function.Injective (fun i : Fin m => (Pi.single i 1 : Fin m → ℤ)) := by
  intro a b hab
  by_contra hne
  have := congr_fun hab a
  simp [hne] at this

theorem single_mem_coordGenerators_iff {S : Finset (Fin m)} {i : Fin m} : (Pi.single i 1 : Fin m → ℤ) ∈ coordGenerators S ↔ i ∈ S := by
  constructor
  · intro h
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp h
    rwa [← single_one_injective he]
  · exact fun h => Finset.mem_image_of_mem _ h

theorem card_coordGenerators (S : Finset (Fin m)) : (coordGenerators S).card = S.card :=
  Finset.card_image_of_injective _ single_one_injective

theorem ite_eq_single (i : Fin m) : (fun j => if i = j then (1 : ℚ) else 0) = Pi.single i 1 := by
  funext j; rw [Pi.single_apply]; by_cases hij : i = j
  · subst hij; simp
  · rw [if_neg hij, if_neg (Ne.symm hij)]

theorem linear_eq_ratPairing (ℓ : (Fin m → ℚ) →ₗ[ℚ] ℚ) (N : ℕ) (L : Fin m → ℤ)
    (hL : ∀ i, (N : ℚ) * ℓ (Pi.single i 1) = L i) (v : Fin m → ℚ) : (N : ℚ) * ℓ v = ratPairing L v := by
  classical
  rw [LinearMap.pi_apply_eq_sum_univ ℓ v, Finset.mul_sum]
  unfold ratPairing
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ite_eq_single, smul_eq_mul, ← hL i]; ring

theorem exists_int_mul_of_den_dvd (q : ℚ) (N : ℕ) (h : q.den ∣ N) : ∃ z : ℤ, (N : ℚ) * q = z := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨k * q.num, ?_⟩
  push_cast
  rw [← Rat.mul_den_eq_num]; ring

theorem exists_combinatorial_generators {m : ℕ} (Δ₀ Δ : RegularFan m) (hcoord : ∀ σ₀ ∈ Δ₀.cones, ∃ S : Finset (Fin m), σ₀ = coordGenerators S)
    (hR : Δ.IsRefinement Δ₀) (hP : Δ.IsProjectiveOver Δ₀) :
    ∃ B : Finset (Fin m → ℤ), (∀ b ∈ B, ∀ i, 0 ≤ b i) ∧
      ∀ S : Finset (Fin m), coordGenerators S ∈ Δ₀.cones →
        (∅ : Finset (Fin m → ℤ)) ∈ Δ.cones ∧
        (∀ b ∈ B, ∃ ρ ∈ Δ.cones, normalCone B S b = rationalCone ρ) ∧
        (∀ σ ∈ Δ.cones, rationalCone σ ⊆ coordOrthant S →
          ∃ τ ∈ Δ.cones, σ ⊆ τ ∧ τ.card = S.card ∧ ∃ b ∈ B, normalCone B S b = rationalCone τ) := by
  classical
  obtain ⟨ψ, hψ⟩ := hP
  have hℓex : ∀ (S : Finset (Fin m)) (τ : Finset (Fin m → ℤ)), ∃ ℓ : (Fin m → ℚ) →ₗ[ℚ] ℚ,
      coordGenerators S ∈ Δ₀.cones → τ ∈ Δ.cones → rationalCone τ ⊆ coordOrthant S → τ.card = S.card →
        ∀ x ∈ coordOrthant S, ψ x ≤ ℓ x ∧ (ψ x = ℓ x ↔ x ∈ rationalCone τ) := by
    intro S τ
    by_cases h : coordGenerators S ∈ Δ₀.cones ∧ τ ∈ Δ.cones ∧ rationalCone τ ⊆ coordOrthant S ∧ τ.card = S.card
    · obtain ⟨h1, h2, h3, h4⟩ := h
      obtain ⟨ℓ, hℓ⟩ := hψ _ h1 τ h2 (by rw [cone_coordGenerators]; exact h3)
        (by rw [card_coordGenerators]; exact h4)
      refine ⟨ℓ, fun _ _ _ _ x hx => hℓ x ?_⟩
      rw [cone_coordGenerators]; exact hx
    · exact ⟨0, fun h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ h⟩
  choose ℓ hℓ using hℓex
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ∏ S : Finset (Fin m), ∏ τ ∈ Δ.cones, ∏ i : Fin m,
      (ℓ S τ (Pi.single i 1)).den := ⟨_, rfl⟩
  have hNpos : 0 < N := by
    rw [hNdef]
    exact Finset.prod_pos fun S _ => Finset.prod_pos fun τ _ => Finset.prod_pos fun i _ =>
      Nat.pos_of_ne_zero (ℓ S τ (Pi.single i 1)).den_nz
  have hdvd : ∀ S : Finset (Fin m), ∀ τ ∈ Δ.cones, ∀ i : Fin m, (ℓ S τ (Pi.single i 1)).den ∣ N := by
    intro S τ hτ i
    rw [hNdef]
    have a1 : (ℓ S τ (Pi.single i 1)).den ∣ ∏ j : Fin m, (ℓ S τ (Pi.single j 1)).den :=
      Finset.dvd_prod_of_mem (fun j => (ℓ S τ (Pi.single j 1)).den) (Finset.mem_univ i)
    have a2 : ∏ j : Fin m, (ℓ S τ (Pi.single j 1)).den ∣
        ∏ τ' ∈ Δ.cones, ∏ j : Fin m, (ℓ S τ' (Pi.single j 1)).den :=
      Finset.dvd_prod_of_mem (fun τ' => ∏ j : Fin m, (ℓ S τ' (Pi.single j 1)).den) hτ
    have a3 : ∏ τ' ∈ Δ.cones, ∏ j : Fin m, (ℓ S τ' (Pi.single j 1)).den ∣
        ∏ S' : Finset (Fin m), ∏ τ' ∈ Δ.cones, ∏ j : Fin m, (ℓ S' τ' (Pi.single j 1)).den :=
      Finset.dvd_prod_of_mem (fun S' => ∏ τ' ∈ Δ.cones, ∏ j : Fin m, (ℓ S' τ' (Pi.single j 1)).den)
        (Finset.mem_univ S)
    exact a1.trans (a2.trans a3)
  have hLex : ∀ (S : Finset (Fin m)) (τ : Finset (Fin m → ℤ)) (i : Fin m), ∃ z : ℤ,
      τ ∈ Δ.cones → (N : ℚ) * ℓ S τ (Pi.single i 1) = z := by
    intro S τ i
    by_cases hτ : τ ∈ Δ.cones
    · obtain ⟨z, hz⟩ := exists_int_mul_of_den_dvd _ N (hdvd S τ hτ i)
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => absurd h hτ⟩
  choose L hL using hLex
  have hLpair : ∀ S, ∀ τ ∈ Δ.cones, ∀ v, (N : ℚ) * ℓ S τ v = ratPairing (L S τ) v :=
    fun S τ hτ v => linear_eq_ratPairing (ℓ S τ) N (L S τ) (fun i => hL S τ i hτ) v
  obtain ⟨M, hMdef⟩ : ∃ M : ℤ, M = 1 + ∑ S : Finset (Fin m), ∑ τ ∈ Δ.cones, ∑ i : Fin m, |L S τ i| :=
    ⟨_, rfl⟩
  have hLM : ∀ S, ∀ τ ∈ Δ.cones, ∀ i, |L S τ i| + 1 ≤ M := by
    intro S τ hτ i
    have h1 : |L S τ i| ≤ ∑ j : Fin m, |L S τ j| :=
      Finset.single_le_sum (f := fun j => |L S τ j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 : ∑ j : Fin m, |L S τ j| ≤ ∑ τ' ∈ Δ.cones, ∑ j : Fin m, |L S τ' j| :=
      Finset.single_le_sum (f := fun τ' => ∑ j : Fin m, |L S τ' j|)
        (fun τ' _ => Finset.sum_nonneg fun j _ => abs_nonneg _) hτ
    have h3 : ∑ τ' ∈ Δ.cones, ∑ j : Fin m, |L S τ' j| ≤
        ∑ S' : Finset (Fin m), ∑ τ' ∈ Δ.cones, ∑ j : Fin m, |L S' τ' j| :=
      Finset.single_le_sum (f := fun S' => ∑ τ' ∈ Δ.cones, ∑ j : Fin m, |L S' τ' j|)
        (fun S' _ => Finset.sum_nonneg fun τ' _ => Finset.sum_nonneg fun j _ => abs_nonneg _)
        (Finset.mem_univ S)
    rw [hMdef]; linarith
  have hM1 : 1 ≤ M := by
    have : 0 ≤ ∑ S : Finset (Fin m), ∑ τ ∈ Δ.cones, ∑ i : Fin m, |L S τ i| :=
      Finset.sum_nonneg fun S _ => Finset.sum_nonneg fun τ _ => Finset.sum_nonneg fun i _ => abs_nonneg _
    rw [hMdef]; linarith
  have hNq : (0 : ℚ) < N := by exact_mod_cast hNpos
  have hMq : (1 : ℚ) ≤ M := by exact_mod_cast hM1
  obtain ⟨bv, hbv⟩ : ∃ bv : Finset (Fin m) → Finset (Fin m → ℤ) → (Fin m → ℤ),
      ∀ S τ i, bv S τ i = if i ∈ S then L S τ i + M else 3 * M :=
    ⟨fun S τ i => if i ∈ S then L S τ i + M else 3 * M, fun _ _ _ => rfl⟩
  have hpair : ∀ S, ∀ τ ∈ Δ.cones, ∀ v : Fin m → ℚ,
      ratPairing (bv S τ) v = (N : ℚ) * ℓ S τ (fun i => if i ∈ S then v i else 0)
        + 2 * (M : ℚ) * ∑ i, (if i ∈ S then 0 else v i) + (M : ℚ) * ∑ i, v i := by
    intro S τ hτ v
    rw [hLpair S τ hτ]
    unfold ratPairing
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hbv]
    dsimp only
    split_ifs <;> push_cast <;> ring

  have hlow : ∀ S τ, (coordGenerators S ∈ Δ₀.cones ∧ τ ∈ Δ.cones ∧ rationalCone τ ⊆ coordOrthant S ∧
        τ.card = S.card) → ∀ S', coordGenerators S' ∈ Δ₀.cones → ∀ v ∈ coordOrthant S',
      (N : ℚ) * ψ v + (M : ℚ) * ∑ i, v i ≤ ratPairing (bv S τ) v ∧
      (ratPairing (bv S τ) v ≤ (N : ℚ) * ψ v + (M : ℚ) * ∑ i, v i → v ∈ rationalCone τ) := by
    intro S τ hv S' hS' v hvS'
    obtain ⟨hS, hτ, hτS, hcard⟩ := hv
    obtain ⟨w, hw⟩ : ∃ w : Fin m → ℚ, w = fun i => if i ∈ S then v i else 0 := ⟨_, rfl⟩
    have hwi : ∀ i, w i = if i ∈ S then v i else 0 := fun i => by rw [hw]
    obtain ⟨R, hRd⟩ : ∃ R : ℚ, R = ∑ i, (if i ∈ S then 0 else v i) := ⟨_, rfl⟩
    have hR0 : 0 ≤ R := by
      rw [hRd]
      exact Finset.sum_nonneg fun i _ => by split_ifs; exacts [le_rfl, hvS'.1 i]
    have hwS : w ∈ coordOrthant S :=
      ⟨fun i => by rw [hwi]; split_ifs; exacts [hvS'.1 i, le_rfl], fun i hi => by rw [hwi, if_neg hi]⟩
    have hwS' : w ∈ coordOrthant S' :=
      ⟨hwS.1, fun i hi => by rw [hwi]; split_ifs; exacts [hvS'.2 i hi, rfl]⟩
    obtain ⟨τ', hτ', hτ'S', hcard', hwτ'⟩ := exists_maximal_cone_covering hcoord hR hS' hwS'
    have hv' := hℓ S' τ' hS' hτ' hτ'S' hcard'
    have hvv := hℓ S τ hS hτ hτS hcard
    have e1 : ψ w = ℓ S' τ' w := ((hv' w hwS').2).mpr hwτ'
    have e2 : ψ w ≤ ℓ S τ w := (hvv w hwS).1
    have e3 : ψ v ≤ ℓ S' τ' v := (hv' v hvS').1
    have e4 : (N : ℚ) * ℓ S' τ' v - (N : ℚ) * ℓ S' τ' w ≤ ((M : ℚ) - 1) * R := by
      rw [hLpair S' τ' hτ', hLpair S' τ' hτ', hRd]
      unfold ratPairing
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hwi i]
      split_ifs with hi
      · simp
      · have h2 : ((L S' τ' i : ℤ) : ℚ) ≤ (M : ℚ) - 1 := by
          have h0 := hLM S' τ' hτ' i
          have : L S' τ' i ≤ M - 1 := by have := le_abs_self (L S' τ' i); linarith
          exact_mod_cast this
        rw [mul_zero, sub_zero]
        exact mul_le_mul_of_nonneg_right h2 (hvS'.1 i)
    have f1 : (N : ℚ) * ψ w = (N : ℚ) * ℓ S' τ' w := by rw [e1]
    have f2 : (N : ℚ) * ψ w ≤ (N : ℚ) * ℓ S τ w := mul_le_mul_of_nonneg_left e2 hNq.le
    have f3 : (N : ℚ) * ψ v ≤ (N : ℚ) * ℓ S' τ' v := mul_le_mul_of_nonneg_left e3 hNq.le
    have f5 : 0 ≤ ((M : ℚ) + 1) * R := mul_nonneg (by linarith) hR0
    have hexp := hpair S τ hτ v
    rw [← hw, ← hRd] at hexp
    rw [hexp]
    refine ⟨by nlinarith, fun hle => ?_⟩
    have hR00 : R = 0 := by
      have h6 : ((M : ℚ) + 1) * R ≤ 0 := by nlinarith
      by_contra hne
      have := mul_pos (by linarith : (0 : ℚ) < (M : ℚ) + 1) (lt_of_le_of_ne hR0 (Ne.symm hne))
      linarith
    have hvw : v = w := by
      funext i
      rw [hwi]
      split_ifs with hi
      · rfl
      · have hz : ∀ j ∈ (Finset.univ : Finset (Fin m)), (if j ∈ S then (0 : ℚ) else v j) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by split_ifs; exacts [le_rfl, hvS'.1 j])).mp
            (hRd ▸ hR00)
        have := hz i (Finset.mem_univ i)
        rwa [if_neg hi] at this
    have h7 : (N : ℚ) * ℓ S τ w ≤ (N : ℚ) * ψ w := by
      rw [← hvw]; rw [hR00] at hle; rw [← hvw] at hle; linarith
    have h8 : ℓ S τ w ≤ ψ w := le_of_mul_le_mul_left h7 hNq
    rw [hvw]
    exact ((hvv w hwS).2).mp (le_antisymm e2 h8)
  have heq : ∀ S τ, (coordGenerators S ∈ Δ₀.cones ∧ τ ∈ Δ.cones ∧ rationalCone τ ⊆ coordOrthant S ∧
        τ.card = S.card) → ∀ v ∈ rationalCone τ,
      ratPairing (bv S τ) v = (N : ℚ) * ψ v + (M : ℚ) * ∑ i, v i := by
    intro S τ hv v hvτ
    obtain ⟨hS, hτ, hτS, hcard⟩ := hv
    have hvS := hτS hvτ
    rw [hpair S τ hτ v]
    have hw : (fun i => if i ∈ S then v i else 0) = v := by
      funext i; split_ifs with hi
      · rfl
      · exact (hvS.2 i hi).symm
    have hRz : ∑ i, (if i ∈ S then (0 : ℚ) else v i) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        split_ifs with hi
        · rfl
        · exact hvS.2 i hi
    rw [hw, hRz, ← ((hℓ S τ hS hτ hτS hcard v hvS).2.mpr hvτ)]
    ring
  obtain ⟨B, hB⟩ : ∃ B : Finset (Fin m → ℤ), B =
      ((Finset.univ ×ˢ Δ.cones).filter (fun p : Finset (Fin m) × Finset (Fin m → ℤ) =>
        coordGenerators p.1 ∈ Δ₀.cones ∧ p.2 ∈ Δ.cones ∧ rationalCone p.2 ⊆ coordOrthant p.1 ∧
          p.2.card = p.1.card)).image (fun p => bv p.1 p.2) := ⟨_, rfl⟩
  have hmemB : ∀ b, b ∈ B ↔ ∃ S τ, (coordGenerators S ∈ Δ₀.cones ∧ τ ∈ Δ.cones ∧
      rationalCone τ ⊆ coordOrthant S ∧ τ.card = S.card) ∧ bv S τ = b := by
    intro b
    rw [hB, Finset.mem_image]
    constructor
    · rintro ⟨⟨S, τ⟩, hp, rfl⟩
      exact ⟨S, τ, (Finset.mem_filter.mp hp).2, rfl⟩
    · rintro ⟨S, τ, hv, rfl⟩
      exact ⟨(S, τ), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, hv.2.1⟩, hv⟩, rfl⟩
  have hnc : ∀ S τ, (coordGenerators S ∈ Δ₀.cones ∧ τ ∈ Δ.cones ∧ rationalCone τ ⊆ coordOrthant S ∧
        τ.card = S.card) → ∀ S', coordGenerators S' ∈ Δ₀.cones →
      normalCone B S' (bv S τ) = coordOrthant S' ∩ rationalCone τ := by
    intro S τ hv S' hS'
    ext v
    constructor
    · rintro ⟨hvS', hmin⟩
      refine ⟨hvS', (hlow S τ hv S' hS' v hvS').2 ?_⟩
      obtain ⟨τ', hτ', hτ'S', hcard', hvτ'⟩ := exists_maximal_cone_covering hcoord hR hS' hvS'
      have hmem : bv S' τ' ∈ B := (hmemB _).mpr ⟨S', τ', ⟨hS', hτ', hτ'S', hcard'⟩, rfl⟩
      calc ratPairing (bv S τ) v ≤ ratPairing (bv S' τ') v := hmin _ hmem
        _ = _ := heq S' τ' ⟨hS', hτ', hτ'S', hcard'⟩ v hvτ'
    · rintro ⟨hvS', hvτ⟩
      refine ⟨hvS', fun b' hb' => ?_⟩
      obtain ⟨S'', τ'', hv'', rfl⟩ := (hmemB b').mp hb'
      rw [heq S τ hv v hvτ]
      exact (hlow S'' τ'' hv'' S' hS' v hvS').1
  refine ⟨B, ?_, ?_⟩
  · intro b hb i
    obtain ⟨S, τ, ⟨hS, hτ, hτS, hcard⟩, rfl⟩ := (hmemB b).mp hb
    rw [hbv]
    split_ifs
    · have h1 := hLM S τ hτ i
      have h2 := neg_abs_le (L S τ i)
      linarith
    · linarith
  · intro S hS
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨τ, hτ, -, -, -⟩ := exists_maximal_cone_covering (x := 0) hcoord hR hS
        ⟨fun _ => le_rfl, fun _ _ => rfl⟩
      exact Δ.face_mem τ hτ ∅ (Finset.empty_subset _)
    · intro b hb
      obtain ⟨S₀, τ₀, hv₀, rfl⟩ := (hmemB b).mp hb
      have hτ₀ := hv₀.2.1
      have hτ₀S := hv₀.2.2.1
      have hnn : ∀ g ∈ τ₀, ∀ i, 0 ≤ g i := fun g hg => (generator_of_cone_subset_coordOrthant hτ₀S hg).1
      refine ⟨τ₀.filter (fun g => ∀ i, i ∉ S → g i = 0), filter_mem_cones Δ hτ₀ _, ?_⟩
      rw [hnc S₀ τ₀ hv₀ S hS]
      ext v
      constructor
      · rintro ⟨hvS, hvτ⟩
        exact mem_cone_filter_of_vanishing hnn hvτ hvS.2
      · intro hv
        refine ⟨cone_subset_coordOrthant (fun g hg => ⟨hnn g (Finset.mem_filter.mp hg).1,
          (Finset.mem_filter.mp hg).2⟩) hv, cone_mono (Finset.filter_subset _ _) hv⟩
    · intro σ hσ hσS
      obtain ⟨x, hx⟩ : ∃ x : Fin m → ℚ, x = ∑ v ∈ σ, (1 : ℚ) • castVector v := ⟨_, rfl⟩
      have hxσ : x ∈ rationalCone σ := ⟨fun _ => 1, fun _ => zero_le_one, hx⟩
      obtain ⟨τ, hτ, hτS, hcard, hxτ⟩ := exists_maximal_cone_covering hcoord hR hS (hσS hxσ)
      have hστ : σ ⊆ τ := by
        intro g hg
        by_contra hgτ
        have hxστ : x ∈ rationalCone (σ ∩ τ) := by
          rw [← Δ.cone_inter σ hσ τ hτ]; exact ⟨hxσ, hxτ⟩
        obtain ⟨c, hc, hxc⟩ := hxστ
        obtain ⟨d, hd⟩ := exists_coefficient_functional hσ hg
        have h1 : ratPairing d x = 1 := by rw [hx]; exact hd (fun _ => 1)
        have hsum : ∑ v ∈ σ ∩ τ, c v • (fun i => (v i : ℚ)) =
            ∑ v ∈ σ, (if v ∈ τ then c v else 0) • castVector v := by
          rw [← Finset.filter_mem_eq_inter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun v _ => ?_
          split_ifs
          · rfl
          · exact (zero_smul _ _).symm
        have h2 : ratPairing d x = 0 := by
          rw [hxc, hsum]
          exact (hd _).trans (if_neg hgτ)
        rw [h1] at h2
        exact one_ne_zero h2
      refine ⟨τ, hτ, hστ, hcard, bv S τ, (hmemB _).mpr ⟨S, τ, ⟨hS, hτ, hτS, hcard⟩, rfl⟩, ?_⟩
      rw [hnc S τ ⟨hS, hτ, hτS, hcard⟩ S hS]
      exact Set.inter_eq_right.mpr hτS

end Desingularization.WeakFactorization.ToricRealization

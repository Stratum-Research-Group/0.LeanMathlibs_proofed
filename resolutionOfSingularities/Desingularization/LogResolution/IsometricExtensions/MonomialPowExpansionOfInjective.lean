import Desingularization.LogResolution.IsometricExtensions.BoxPowSuccEquiv
universe u
namespace Desingularization.LogResolution.FiberSystems.NewtonFormalInverse

section
variable {j : ℕ} {H : Type u} [Field H] (p : ℕ) [Fact p.Prime] [CharP H p] (f y : Fin j → H)

theorem exists_eq_sum_monomial_mul_pow_of_injective (hy : ∀ x : H, ∃ c : (Fin j → Fin p) → H, x = ∑ I, (∏ m, y m ^ (I m : ℕ)) * c I ^ p)
    (a : ℕ) (hind : ∀ z : (Fin j → Fin (p ^ a)) → H,
      ∑ I, (∏ m, f m ^ (I m : ℕ)) * z I ^ p ^ a = 0 → z = 0) (x : H) :
    ∃ z : (Fin j → Fin (p ^ a)) → H, x = ∑ I, (∏ m, f m ^ (I m : ℕ)) * z I ^ p ^ a := by
  classical
  let K : Subfield H := (iterateFrobenius H p a).fieldRange
  have hK : ∀ k : K, ∃ z : H, z ^ p ^ a = k := fun k => by
    obtain ⟨z, hz⟩ := RingHom.mem_fieldRange.1 k.2
    exact ⟨z, by rw [← hz, iterateFrobenius_def]⟩
  have hKmem : ∀ z : H, z ^ p ^ a ∈ K := fun z =>
    RingHom.mem_fieldRange.2 ⟨z, by rw [iterateFrobenius_def]⟩
  let v : (Fin j → Fin (p ^ a)) → H := fun I => ∏ m, f m ^ (I m : ℕ)
  let w : (Fin j → Fin (p ^ a)) → H := fun I => ∏ m, y m ^ (I m : ℕ)
  have hsmul : ∀ (k : K) (h : H), k • h = (k : H) * h := fun k h => rfl
  have hw : Submodule.span K (Set.range w) = ⊤ := by
    rw [eq_top_iff]; intro x _
    obtain ⟨c, hc⟩ := exists_sum_monomial_mul_pow_pow_of_exists_sum_pow p y hy a x
    rw [hc]
    refine Submodule.sum_mem _ fun I _ => ?_
    have : w I * c I ^ p ^ a = (⟨c I ^ p ^ a, hKmem _⟩ : K) • w I := by rw [hsmul, mul_comm]
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I, rfl⟩)
  have hv : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg I
    choose z hz using fun I => hK (g I)
    have h0 : ∑ I, (∏ m, f m ^ (I m : ℕ)) * z I ^ p ^ a = 0 := by
      rw [← hg]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [hsmul, hz, mul_comm]
    have hzI := congrFun (hind z h0) I
    apply Subtype.ext
    rw [← hz I, hzI, Pi.zero_apply, zero_pow (pow_ne_zero a (Fact.out : p.Prime).ne_zero)]
    rfl
  have hfin : Module.Finite K H := ⟨Submodule.fg_def.2 ⟨_, Set.finite_range w, hw⟩⟩
  have hle : Module.finrank K H ≤ Fintype.card (Fin j → Fin (p ^ a)) := by
    have := finrank_range_le_card (R := K) w
    rwa [Set.finrank, hw, finrank_top] at this
  have hge := hv.fintype_card_le_finrank
  have hspan := hv.span_eq_top_of_card_eq_finrank' (le_antisymm hge hle)
  have hx : x ∈ Submodule.span K (Set.range v) := hspan ▸ Submodule.mem_top
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hx
  choose z hz using fun I => hK (g I)
  refine ⟨z, ?_⟩
  rw [← hg]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [hsmul, ← hz I, mul_comm]

end

end Desingularization.LogResolution.FiberSystems.NewtonFormalInverse

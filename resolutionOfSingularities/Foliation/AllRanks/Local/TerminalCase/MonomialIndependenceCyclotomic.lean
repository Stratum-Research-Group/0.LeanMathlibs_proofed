import Foliation.AllRanks.Local.TerminalCase.NoTwist
import Foliation.AllRanks.Local.GradedData.KummerCharacterInjective

universe u

namespace Foliation.AllRanks.Local.TerminalCase

set_option linter.style.haveILetI false

open IsLocalRing Statement.RationalCharts Slicing Polynomial

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {n ρ : ℕ}

noncomputable def adjoinOverBase (D : UniformizationData k Ω E) (ζ : E) : IntermediateField D.K E := IntermediateField.adjoin D.K {ζ}

theorem mem_adjoinOverBase_self (ζ : E) : ζ ∈ adjoinOverBase D ζ := IntermediateField.subset_adjoin _ _ rfl

theorem mem_adjoinOverBase_of_mem_base (ζ : E) {x : E} (hx : x ∈ D.K) : x ∈ adjoinOverBase D ζ := (adjoinOverBase D ζ).algebraMap_mem ⟨x, hx⟩

theorem algEquiv_apply_eq_self_of_mem_fixed {F : IntermediateField D.K E} (τ : E ≃ₐ[F] E) {x : E} (hx : x ∈ F) : τ x = x := τ.commutes ⟨x, hx⟩

theorem laurentMonomial_ne_zero (hn0 : ∀ i, D.n i ≠ 0) (a : Fin D.numBoundary → ℤ) : laurentMonomial D.n a ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hn0 i)

theorem laurentMonomial_sub_eq_div (hn0 : ∀ i, D.n i ≠ 0) (a b : Fin D.numBoundary → ℤ) : laurentMonomial D.n (a - b) = laurentMonomial D.n a / laurentMonomial D.n b := by
  unfold laurentMonomial
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.sub_apply, zpow_sub₀ (hn0 i)]

theorem laurentMonomial_mem_Kn (a : Fin D.numBoundary → ℤ) : laurentMonomial D.n a ∈ D.adjoinBoundary := by
  have := TowerCharts.mul_prod_zpow_n_mem_Kn (D := D) D.K.one_mem a
  rw [one_mul] at this
  exact this

theorem laurentMonomial_pow_mem_K (hV : D.IsValidWithoutGoodOrDensity n ρ) (a : Fin D.numBoundary → ℤ) : laurentMonomial D.n a ^ D.rootOrder ∈ D.K :=
  TowerCharts.prod_zpow_n_pow_rootOrder_mem_K hV a

theorem multiplier_mem_adjoinOverBase_and_pow_eq_one (hm : 0 < D.rootOrder) {ζ : E} (hζ : IsPrimitiveRoot ζ D.rootOrder) (τ : E ≃ₐ[adjoinOverBase D ζ] E) {x : E}
    (hx0 : x ≠ 0) (hxm : x ^ D.rootOrder ∈ D.K) : τ x / x ∈ adjoinOverBase D ζ ∧ (τ x / x) ^ D.rootOrder = 1 := by
  haveI : NeZero D.rootOrder := ⟨hm.ne'⟩
  have h1 : (τ x / x) ^ D.rootOrder = 1 := by
    rw [div_pow, ← _root_.map_pow, algEquiv_apply_eq_self_of_mem_fixed τ (mem_adjoinOverBase_of_mem_base ζ hxm), div_self (pow_ne_zero _ hx0)]
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one h1
  refine ⟨?_, h1⟩
  rw [← hi]
  exact pow_mem (mem_adjoinOverBase_self ζ) i

theorem laurentMonomial_linearIndependent_over_adjoinOverBase [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) (hn0 : ∀ i, D.n i ≠ 0) {ζ : E}
    (hζ : IsPrimitiveRoot ζ D.rootOrder) :
    ∀ (s : Finset (Fin D.numBoundary → ℤ)) (c : (Fin D.numBoundary → ℤ) → E), (∀ a ∈ s, c a ∈ adjoinOverBase D ζ) →
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → laurentMonomial D.n (a - b) ∉ D.K) → ∑ a ∈ s, c a * laurentMonomial D.n a = 0 → ∀ a ∈ s, c a = 0 := by
  classical
  have hm : 0 < D.rootOrder := hV.isWeakKummerData.1
  intro s
  refine Finset.induction_on s (fun c _ _ _ a ha => by simp at ha) ?_
  intro a0 t ha0 ih c hc hpair hsum
  have hx := laurentMonomial_ne_zero hn0
  set χ : (E ≃ₐ[adjoinOverBase D ζ] E) → (Fin D.numBoundary → ℤ) → E := fun τ a => τ (laurentMonomial D.n a) / laurentMonomial D.n a with hχdef
  have hχmem : ∀ τ a, χ τ a ∈ adjoinOverBase D ζ := fun τ a => (multiplier_mem_adjoinOverBase_and_pow_eq_one hm hζ τ (hx a) (laurentMonomial_pow_mem_K hV a)).1
  have hχ : ∀ τ a, τ (laurentMonomial D.n a) = χ τ a * laurentMonomial D.n a := fun τ a => by
    simp only [hχdef, div_mul_cancel₀ _ (hx a)]
  have hχ0 : ∀ τ a, χ τ a ≠ 0 := fun τ a => div_ne_zero (fun h => hx a (τ.injective (by rw [h, _root_.map_zero])))
    (hx a)
  rw [Finset.sum_insert ha0] at hsum
  have hpt : ∀ a ∈ t, ∀ b ∈ t, a ≠ b → laurentMonomial D.n (a - b) ∉ D.K := fun a ha b hb hab =>
    hpair a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab
  have ht0 : ∀ a ∈ t, c a = 0 := by
    intro a ha
    by_contra hca
    apply hpair a (Finset.mem_insert_of_mem ha) a0 (Finset.mem_insert_self a0 t) (fun h => ha0 (h ▸ ha))
    apply mem_K_of_mem_Kn_of_mem_adjoin_rootOfUnity hV hm hζ.pow_eq_one (laurentMonomial_mem_Kn _)
    apply mem_of_forall_algEquiv_fixed hV (adjoinOverBase D ζ)
    intro τ
    have hrel : ∑ b ∈ t, (c b * (χ τ b - χ τ a0)) * laurentMonomial D.n b = 0 := by
      have h1 := congrArg τ hsum
      rw [_root_.map_add, _root_.map_mul, _root_.map_sum, _root_.map_zero, algEquiv_apply_eq_self_of_mem_fixed τ (hc a0 (Finset.mem_insert_self a0 t)), hχ τ a0] at h1
      have h2 : ∑ x ∈ t, τ (c x * laurentMonomial D.n x) = ∑ x ∈ t, c x * (χ τ x * laurentMonomial D.n x) :=
        Finset.sum_congr rfl fun b hb => by rw [_root_.map_mul, algEquiv_apply_eq_self_of_mem_fixed τ (hc b (Finset.mem_insert_of_mem hb)), hχ τ b]
      rw [h2] at h1
      calc ∑ b ∈ t, (c b * (χ τ b - χ τ a0)) * laurentMonomial D.n b
          = ∑ b ∈ t, c b * (χ τ b * laurentMonomial D.n b) - χ τ a0 * ∑ b ∈ t, c b * laurentMonomial D.n b := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun b _ => by ring
        _ = (c a0 * (χ τ a0 * laurentMonomial D.n a0) + ∑ b ∈ t, c b * (χ τ b * laurentMonomial D.n b)) -
              χ τ a0 * (c a0 * laurentMonomial D.n a0 + ∑ b ∈ t, c b * laurentMonomial D.n b) := by ring
        _ = 0 := by rw [h1, hsum]; ring
    have := ih (fun b => c b * (χ τ b - χ τ a0))
      (fun b hb => (adjoinOverBase D ζ).mul_mem (hc b (Finset.mem_insert_of_mem hb)) ((adjoinOverBase D ζ).sub_mem (hχmem τ b) (hχmem τ a0)))
      hpt hrel a ha
    have hχeq : χ τ a = χ τ a0 := by
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hca
      · exact sub_eq_zero.1 h
    rw [laurentMonomial_sub_eq_div hn0, map_div₀, hχ τ a, hχ τ a0, hχeq, mul_div_mul_left _ _ (hχ0 τ a0)]
  rw [Finset.sum_eq_zero (fun b hb => by rw [ht0 b hb, zero_mul]), add_zero] at hsum
  intro a ha
  rcases Finset.mem_insert.1 ha with rfl | ha
  · exact (mul_eq_zero.1 hsum).resolve_right (hx _)
  · exact ht0 a ha

end Foliation.AllRanks.Local.TerminalCase

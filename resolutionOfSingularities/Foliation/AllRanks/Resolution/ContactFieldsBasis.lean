import Foliation.AllRanks.Resolution.ActionAndReesIdeals
namespace Foliation.AllRanks.Resolution end Foliation.AllRanks.Resolution

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution.ContactStages

open Resolution Finset

variable {M : Type*} [CommRing M]

lemma _root_.Foliation.AllRanks.Resolution.contactList_get_cons_zero (x : M) (xs : List M) : (x :: xs).get (0 : Fin (xs.length + 1)) = x := rfl

lemma _root_.Foliation.AllRanks.Resolution.contactList_get_cons_succ (x : M) (xs : List M) (i : Fin xs.length) :
    (x :: xs).get i.succ = xs.get i := rfl

section
variable (Δ : DerivationDatum M)

def _root_.Foliation.AllRanks.Resolution.HasAdaptedBasis (q : Ideal M) (xs : List M) : Prop :=
  xs.length ≤ Δ.rank ∧ ∃ u ∉ q, ∃ Y : Fin xs.length → Fin Δ.rank → M,
    ∃ T : Finset (Fin Δ.rank), T.card = Δ.rank - xs.length ∧ ∃ β : Fin Δ.rank → Fin Δ.rank → M,
      (∀ l i, Δ.action (Y l) (xs.get i) = if l = i then u else 0) ∧
      (∀ t ∈ T, β t ∈ Δ.fieldsVanishingOn xs) ∧
      (∀ η ∈ Δ.fieldsVanishingOn xs, ∃ n : ℕ, ∃ c : Fin Δ.rank → M, u ^ n • η = ∑ t ∈ T, c t • β t) ∧
      (∀ η : Fin Δ.rank → M, ∃ n : ℕ, ∃ c : Fin xs.length → M, ∃ d : Fin Δ.rank → M,
          u ^ n • η = ∑ l, c l • Y l + ∑ t ∈ T, d t • β t) ∧
      (∀ (c : Fin xs.length → M) (d : Fin Δ.rank → M),
          ∑ l, c l • Y l + ∑ t ∈ T, d t • β t = 0 →
            ∃ n : ℕ, (∀ l, u ^ n * c l = 0) ∧ ∀ t ∈ T, u ^ n * d t = 0)

lemma _root_.Foliation.AllRanks.Resolution.hasAdaptedBasis_nil (q : Ideal M) [hq : q.IsPrime] : HasAdaptedBasis Δ q [] := by
  have h1 : (1 : M) ∉ q := fun h => hq.ne_top ((Ideal.eq_top_iff_one q).mpr h)
  refine ⟨Nat.zero_le _, 1, h1, fun l => absurd l.isLt (by simp), univ, by simp,
    fun t => Pi.single t 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro l; exact absurd l.isLt (by simp)
  · intro t _ x hx; simp at hx
  · intro η _
    refine ⟨0, η, ?_⟩
    funext k; simp [Finset.sum_apply, Pi.single_apply]
  · intro η
    refine ⟨0, fun l => absurd l.isLt (by simp), η, ?_⟩
    funext k; simp [Finset.sum_apply, Pi.single_apply]
  · intro c d h
    refine ⟨0, fun l => absurd l.isLt (by simp), fun t _ => ?_⟩
    have := congrFun h t
    simpa [Finset.sum_apply, Pi.single_apply] using this

lemma _root_.Foliation.AllRanks.Resolution.hasAdaptedBasis_cons (q : Ideal M) [hq : q.IsPrime] (xs : List M) (x : M) (h : HasAdaptedBasis Δ q xs)
    (hθ : ∃ θ ∈ Δ.fieldsVanishingOn xs, Δ.action θ x ∉ q) : HasAdaptedBasis Δ q (x :: xs) := by
  obtain ⟨hlen, u, hu, Y, T, hcard, β, hY, hβG, hspan, hgen, hind⟩ := h
  obtain ⟨θ, hθG, hθx⟩ := hθ
  have hun : ∀ n : ℕ, u ^ n ∉ q := fun n h => hu (hq.mem_of_pow_mem n h)
  obtain ⟨n0, c0, hc0⟩ := hspan θ hθG
  have hx1 : u ^ n0 * Δ.action θ x = ∑ t ∈ T, c0 t * Δ.action (β t) x := by
    have := congrArg (fun η => Δ.action η x) hc0
    simpa only [act_smul_left, act_sum_left] using this
  have ht0 : ∃ t0 ∈ T, Δ.action (β t0) x ∉ q := by
    by_contra hno
    simp only [not_exists, not_and, not_not] at hno
    have : u ^ n0 * Δ.action θ x ∈ q := by
      rw [hx1]; exact Ideal.sum_mem _ fun t ht => Ideal.mul_mem_left _ _ (hno t ht)
    exact (hq.mem_or_mem this).elim (hun n0) hθx
  obtain ⟨t0, ht0T, hw⟩ := ht0

  let β' : Fin Δ.rank → Fin Δ.rank → M := fun t => Δ.action (β t0) x • β t - Δ.action (β t) x • β t0
  let Y' : Fin (xs.length + 1) → Fin Δ.rank → M :=
    Fin.cons (u • β t0) (fun l => Δ.action (β t0) x • Y l - Δ.action (Y l) x • β t0)
  have hβxs : ∀ t ∈ T, ∀ i : Fin xs.length, Δ.action (β t) (xs.get i) = 0 :=
    fun t ht i => hβG t ht _ (List.get_mem xs i)
  have hG : ∀ η, η ∈ Δ.fieldsVanishingOn (x :: xs) ↔ η ∈ Δ.fieldsVanishingOn xs ∧ Δ.action η x = 0 := by
    intro η
    simp only [DerivationDatum.fieldsVanishingOn, Set.mem_ofPred_eq, List.mem_cons, forall_eq_or_imp]
    exact and_comm
  have hcard' : 0 < T.card := Finset.card_pos.mpr ⟨t0, ht0T⟩
  have hsplit : ∀ f : Fin Δ.rank → Fin Δ.rank → M, ∑ t ∈ T, f t = f t0 + ∑ t ∈ T.erase t0, f t :=
    fun f => (Finset.add_sum_erase T f ht0T).symm
  have hsplit' : ∀ f : Fin Δ.rank → M, ∑ t ∈ T, f t = f t0 + ∑ t ∈ T.erase t0, f t :=
    fun f => (Finset.add_sum_erase T f ht0T).symm
  refine ⟨?_, u * Δ.action (β t0) x, fun h => (hq.mem_or_mem h).elim hu hw, Y', T.erase t0, ?_,
    β', ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_cons]; omega
  · rw [Finset.card_erase_of_mem ht0T, hcard]
    simp only [List.length_cons]; omega
  ·
    intro l i
    refine Fin.cases ?_ (fun l => ?_) l <;> refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Y', Fin.cons_zero, contactList_get_cons_zero, act_smul_left, if_true]
    · simp only [Y', Fin.cons_zero, contactList_get_cons_succ, act_smul_left, hβxs t0 ht0T, mul_zero]
      rw [if_neg (Fin.succ_ne_zero i).symm]
    · simp only [Y', Fin.cons_succ, contactList_get_cons_zero, act_sub_left, act_smul_left]
      rw [if_neg (Fin.succ_ne_zero l)]; ring
    · simp only [Y', Fin.cons_succ, contactList_get_cons_succ, act_sub_left, act_smul_left, hβxs t0 ht0T, hY,
        Fin.succ_inj, mul_zero, sub_zero]
      split_ifs <;> ring
  ·
    intro t ht
    have htT := Finset.mem_of_mem_erase ht
    rw [hG]
    constructor
    · intro y hy
      obtain ⟨i, rfl⟩ := List.get_of_mem hy
      simp only [β', act_sub_left, act_smul_left, hβxs t htT, hβxs t0 ht0T, mul_zero, sub_zero]
    · simp only [β', act_sub_left, act_smul_left]; ring
  ·
    intro η hη
    rw [hG] at hη
    obtain ⟨n, c, hc⟩ := hspan η hη.1
    have hx0 : ∑ t ∈ T, c t * Δ.action (β t) x = 0 := by
      have := congrArg (fun η => Δ.action η x) hc
      simp only [act_smul_left, act_sum_left, hη.2, mul_zero] at this
      exact this.symm
    refine ⟨n + 1, fun t => Δ.action (β t0) x ^ n * u * c t, ?_⟩
    funext k
    have hck := congrFun hc k
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at hck
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, β', Pi.sub_apply]
    have e1 := hsplit' (fun t => c t * β t k)
    have e2 := hsplit' (fun t => c t * Δ.action (β t) x)
    have e3 : ∑ t ∈ T.erase t0, Δ.action (β t0) x ^ n * u * c t *
        (Δ.action (β t0) x * β t k - Δ.action (β t) x * β t0 k) =
        Δ.action (β t0) x ^ n * u * Δ.action (β t0) x * ∑ t ∈ T.erase t0, c t * β t k -
        Δ.action (β t0) x ^ n * u * β t0 k * ∑ t ∈ T.erase t0, c t * Δ.action (β t) x := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [e3]
    rw [hx0] at e2
    rw [← hck] at e1
    have hA : ∑ t ∈ T.erase t0, c t * β t k = u ^ n * η k - c t0 * β t0 k := by
      rw [e1]; ring
    have hB : ∑ t ∈ T.erase t0, c t * Δ.action (β t) x = - (c t0 * Δ.action (β t0) x) := by
      linear_combination -e2
    rw [hA, hB]; ring
  ·
    intro η
    obtain ⟨n, c, d, hcd⟩ := hgen η
    refine ⟨n + 1, Fin.cons (Δ.action (β t0) x ^ n * (∑ l, c l * Δ.action (Y l) x +
        ∑ t ∈ T.erase t0, d t * Δ.action (β t) x + Δ.action (β t0) x * d t0))
        (fun l => Δ.action (β t0) x ^ n * u * c l),
      fun t => Δ.action (β t0) x ^ n * u * d t, ?_⟩
    change (u * Δ.action (β t0) x) ^ (n + 1) • η = ∑ l : Fin (xs.length + 1), _ + _
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Y']
    funext k
    have hk := congrFun hcd k
    simp only [Pi.smul_apply, Finset.sum_apply, Pi.add_apply, smul_eq_mul] at hk
    simp only [Pi.smul_apply, Finset.sum_apply, Pi.add_apply, smul_eq_mul, β', Pi.sub_apply]
    have e1 := hsplit' (fun t => d t * β t k)
    have s1 : ∑ l, Δ.action (β t0) x ^ n * u * c l * (Δ.action (β t0) x * Y l k - Δ.action (Y l) x * β t0 k) =
        Δ.action (β t0) x ^ n * u * Δ.action (β t0) x * ∑ l, c l * Y l k -
        Δ.action (β t0) x ^ n * u * β t0 k * ∑ l, c l * Δ.action (Y l) x := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
    have s2 : ∑ t ∈ T.erase t0, Δ.action (β t0) x ^ n * u * d t *
        (Δ.action (β t0) x * β t k - Δ.action (β t) x * β t0 k) =
        Δ.action (β t0) x ^ n * u * Δ.action (β t0) x * ∑ t ∈ T.erase t0, d t * β t k -
        Δ.action (β t0) x ^ n * u * β t0 k * ∑ t ∈ T.erase t0, d t * Δ.action (β t) x := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [s1, s2]
    linear_combination (Δ.action (β t0) x ^ n * u * Δ.action (β t0) x) * hk +
      (Δ.action (β t0) x ^ n * u * Δ.action (β t0) x) * e1
  ·
    intro c' d' h0
    let cc : Fin xs.length → M := fun l => Δ.action (β t0) x * c' l.succ
    let D : Fin Δ.rank → M := fun t => if t = t0 then
      u * c' 0 - ∑ l, c' l.succ * Δ.action (Y l) x - ∑ s ∈ T.erase t0, d' s * Δ.action (β s) x
      else Δ.action (β t0) x * d' t
    have hDne : ∀ s ∈ T.erase t0, D s = Δ.action (β t0) x * d' s :=
      fun s hs => by simp [D, Finset.ne_of_mem_erase hs]
    have hD0 : D t0 = u * c' 0 - ∑ l, c' l.succ * Δ.action (Y l) x -
        ∑ s ∈ T.erase t0, d' s * Δ.action (β s) x := by simp [D]
    have hsum : ∑ l, cc l • Y l + ∑ t ∈ T, D t • β t = 0 := by
      have hE : ∑ t ∈ T.erase t0, D t • β t =
          ∑ t ∈ T.erase t0, (Δ.action (β t0) x * d' t) • β t :=
        Finset.sum_congr rfl (fun s hs => by rw [hDne s hs])
      rw [hsplit (fun t => D t • β t), hE, ← h0]
      change _ = ∑ l : Fin (xs.length + 1), _ + _
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Y', β']
      funext k
      simp only [Pi.smul_apply, Finset.sum_apply, Pi.add_apply, smul_eq_mul, Pi.sub_apply, hD0]
      have s1 : ∑ l, c' l.succ * (Δ.action (β t0) x * Y l k - Δ.action (Y l) x * β t0 k) =
          ∑ l, Δ.action (β t0) x * c' l.succ * Y l k - β t0 k * ∑ l, c' l.succ * Δ.action (Y l) x := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun t _ => by ring
      have s2 : ∑ s ∈ T.erase t0, d' s * (Δ.action (β t0) x * β s k - Δ.action (β s) x * β t0 k) =
          ∑ s ∈ T.erase t0, Δ.action (β t0) x * d' s * β s k -
            β t0 k * ∑ s ∈ T.erase t0, d' s * Δ.action (β s) x := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun t _ => by ring
      rw [s1, s2]; ring
    obtain ⟨n, hcn, hdn⟩ := hind cc D hsum
    refine ⟨n + 1, fun l => ?_, fun s hs => ?_⟩
    · refine Fin.cases ?_ (fun l => ?_) l
      · have h1 := hdn t0 ht0T
        rw [hD0] at h1
        have h2 : ∀ l : Fin xs.length, u ^ n * (Δ.action (β t0) x * c' l.succ) = 0 := hcn
        have h3 : ∀ s ∈ T.erase t0, u ^ n * (Δ.action (β t0) x * d' s) = 0 := fun s hs => by
          rw [← hDne s hs]; exact hdn s (Finset.mem_of_mem_erase hs)
        have h4 : u ^ n * Δ.action (β t0) x * (∑ l, c' l.succ * Δ.action (Y l) x) = 0 := by
          rw [Finset.mul_sum]
          exact Finset.sum_eq_zero fun l _ => by linear_combination (Δ.action (Y l) x) * h2 l
        have h5 : u ^ n * Δ.action (β t0) x * (∑ s ∈ T.erase t0, d' s * Δ.action (β s) x) = 0 := by
          rw [Finset.mul_sum]
          exact Finset.sum_eq_zero fun s hs => by linear_combination (Δ.action (β s) x) * h3 s hs
        change (u * Δ.action (β t0) x) ^ (n + 1) * c' 0 = 0
        linear_combination (Δ.action (β t0) x ^ (n + 1)) * h1 + Δ.action (β t0) x ^ n * h4 +
          Δ.action (β t0) x ^ n * h5
      · change (u * Δ.action (β t0) x) ^ (n + 1) * c' l.succ = 0
        linear_combination (u * Δ.action (β t0) x ^ n) * hcn l
    · change (u * Δ.action (β t0) x) ^ (n + 1) * d' s = 0
      have := hdn s (Finset.mem_of_mem_erase hs)
      rw [hDne s hs] at this
      linear_combination (u * Δ.action (β t0) x ^ n) * this

theorem _root_.Foliation.AllRanks.Resolution.hasAdaptedBasis_of_isContactSystem (q : Ideal M) [q.IsPrime] : ∀ xs : List M, Δ.IsContactSystem q xs → HasAdaptedBasis Δ q xs
  | [], _ => hasAdaptedBasis_nil Δ q
  | x :: xs, h => hasAdaptedBasis_cons Δ q xs x (hasAdaptedBasis_of_isContactSystem q xs h.1) h.2.2.2

end

end Foliation.AllRanks.Resolution.ContactStages

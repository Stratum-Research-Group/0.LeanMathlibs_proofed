import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.NormalizedLift
open scoped NNReal
open MvPolynomial

set_option synthInstance.maxHeartbeats 200000

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NearFibers

variable {M : Type u} [NormedField M] [IsUltrametricDist M] {K' : Subfield M} {e : ℕ} {s : Fin e → M}
variable {r : ℕ} {K1 : Subfield M} {β : Fin r → M}

variable (K' s β) in
def NearFiber (h : MvPolynomial (Fin e) K') (δ k v : ℕ) (x : M) : Prop :=
  ∃ Y : Fin r → M, (∀ j, SingularSet K' s h δ k v (Y j)) ∧ ‖x - ∑ j, β j * Y j‖ < 1

section
variable {h : MvPolynomial (Fin e) K'} {δ : ℕ}

lemma isClose_add {k v : ℕ} {x x' : M} (hx : NearFiber K' s β h δ k v x) (hx' : NearFiber K' s β h δ k v x') :
    NearFiber K' s β h δ k v (x + x') := by
  obtain ⟨Y, hY, hn⟩ := hx
  obtain ⟨Y', hY', hn'⟩ := hx'
  refine ⟨Y + Y', fun j => isBounded_add (hY j) (hY' j), ?_⟩
  have : x + x' - ∑ j, β j * (Y + Y') j = (x - ∑ j, β j * Y j) + (x' - ∑ j, β j * Y' j) := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
  rw [this]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hn hn')

lemma isClose_neg {k v : ℕ} {x : M} (hx : NearFiber K' s β h δ k v x) : NearFiber K' s β h δ k v (-x) := by
  obtain ⟨Y, hY, hn⟩ := hx
  refine ⟨-Y, fun j => isBounded_neg (hY j), ?_⟩
  have : -x - ∑ j, β j * (-Y) j = -(x - ∑ j, β j * Y j) := by
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]; ring
  rw [this, norm_neg]
  exact hn

lemma isClose_sub {k v : ℕ} {x x' : M} (hx : NearFiber K' s β h δ k v x) (hx' : NearFiber K' s β h δ k v x') :
    NearFiber K' s β h δ k v (x - x') := by
  rw [sub_eq_add_neg]
  exact isClose_add hx (isClose_neg hx')

lemma isClose_zero (k v : ℕ) : NearFiber K' s β h δ k v 0 :=
  ⟨0, fun _ => isBounded_zero k v, by simp⟩

lemma isClose_sum {k v : ℕ} {ι : Type*} (S : Finset ι) (f : ι → M)
    (hf : ∀ i ∈ S, NearFiber K' s β h δ k v (f i)) : NearFiber K' s β h δ k v (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using isClose_zero (K' := K') (s := s) (β := β) (h := h) (δ := δ) k v
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact isClose_add (hf i (Finset.mem_insert_self i S))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma isClose_raise (hh : aeval s h ≠ 0) (hδ : h.totalDegree ≤ δ) {k v k' v' : ℕ} {x : M}
    (hx : NearFiber K' s β h δ k v x) (hk : k ≤ k') (hv : v ≤ v') : NearFiber K' s β h δ k' v' x := by
  obtain ⟨Y, hY, hn⟩ := hx
  exact ⟨Y, fun j => isBounded_mono (isBounded_raise hh hδ (hY j) hk) hv, hn⟩

lemma isClose_of_near {k v : ℕ} {x x' : M} (hx : NearFiber K' s β h δ k v x) (hc : ‖x' - x‖ < 1) :
    NearFiber K' s β h δ k v x' := by
  obtain ⟨Y, hY, hn⟩ := hx
  refine ⟨Y, hY, ?_⟩
  rw [show x' - ∑ j, β j * Y j = (x' - x) + (x - ∑ j, β j * Y j) by ring]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hc hn)

end

variable {p : ℕ} [Fact p.Prime] [CharP M p]

lemma isClose_top {h : MvPolynomial (Fin e) K'} {δ k v : ℕ} {N T : ℕ} (q : ℕ)
    (α' : Fin N → M) (w : Fin T → Fin N → M) (a : Fin T → K') {R θ : ℝ} (hR : 0 ≤ R) (hθ0 : 0 ≤ θ)
    (ha : ∀ t, ‖(a t : M)‖ ≤ R) (hRθ : R ^ p ^ q * θ < 1)
    (Ytop : Fin T → Fin r → M) (hY : ∀ t j, SingularSet K' s h δ k v (Ytop t j))
    (hclose : ∀ t, ‖∑ l, α' l * w t l ^ p ^ q - ∑ j, β j * Ytop t j‖ ≤ θ) :
    NearFiber K' s β h δ k v (∑ l, α' l * (∑ t, (a t : M) • w t) l ^ p ^ q) := by
  refine ⟨fun j => ∑ t, ((a t ^ p ^ q : K') : M) * Ytop t j,
    fun j => isBounded_sum _ _ (fun t _ => isBounded_const _ (hY t j)), ?_⟩
  have hexp : ∑ l, α' l * (∑ t, (a t : M) • w t) l ^ p ^ q =
      ∑ t, ((a t ^ p ^ q : K') : M) * ∑ l, α' l * w t l ^ p ^ q := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_pow_char_pow, mul_pow,
      Finset.mul_sum]
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro t _; apply Finset.sum_congr rfl
    intro l _; push_cast; ring
  rw [hexp]
  have : ∑ t, ((a t ^ p ^ q : K') : M) * ∑ l, α' l * w t l ^ p ^ q -
      ∑ j, β j * ∑ t, ((a t ^ p ^ q : K') : M) * Ytop t j =
      ∑ t, ((a t ^ p ^ q : K') : M) * (∑ l, α' l * w t l ^ p ^ q - ∑ j, β j * Ytop t j) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro t _
    apply Finset.sum_congr rfl; intro j _; ring
  rw [this]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (by positivity) (fun t _ => ?_)) hRθ
  rw [norm_mul]
  push_cast
  rw [norm_pow]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (ha t) _) (hclose t) (norm_nonneg _)
    (by positivity)

lemma isClose_of_degree_lt {h : MvPolynomial (Fin e) K'} {δ k₁ v₁ k₂ v₂ : ℕ} {N : ℕ} (q : ℕ)
    (α' : Fin N → M) (σ : Fin N → Fin r → M) (γ : Fin N → Fin r → Fin r → M) {R θ : ℝ}
    (hR : 0 ≤ R) (hθ0 : 0 ≤ θ) (hRθ : R ^ p ^ q * θ < 1) (hσR : ∀ l i', ‖σ l i'‖ ≤ R)
    (hσ : ∀ l i', SingularSet K' s h δ k₁ v₁ (σ l i')) (hγ : ∀ l i' j, SingularSet K' s h δ k₂ v₂ (γ l i' j))
    (hclose : ∀ l i', ‖α' l * β i' ^ p ^ q - ∑ j, β j * γ l i' j‖ ≤ θ) :
    NearFiber K' s β h δ (k₂ + p ^ q * k₁) (v₂ + p ^ q * v₁)
      (∑ l, α' l * (∑ i', β i' * σ l i') ^ p ^ q) := by
  refine ⟨fun j => ∑ l, ∑ i', γ l i' j * σ l i' ^ p ^ q, fun j => isBounded_sum _ _ (fun l _ =>
    isBounded_sum _ _ (fun i' _ => isBounded_mul (hγ l i' j) (isBounded_pow (hσ l i') _))), ?_⟩
  have hexp : ∑ l, α' l * (∑ i', β i' * σ l i') ^ p ^ q -
      ∑ j, β j * ∑ l, ∑ i', γ l i' j * σ l i' ^ p ^ q =
      ∑ l, ∑ i', (α' l * β i' ^ p ^ q - ∑ j, β j * γ l i' j) * σ l i' ^ p ^ q := by
    have h1 : ∀ l, α' l * (∑ i', β i' * σ l i') ^ p ^ q =
        ∑ i', α' l * β i' ^ p ^ q * σ l i' ^ p ^ q := by
      intro l; rw [sum_pow_char_pow, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i' _; rw [mul_pow]; ring
    have h2 : ∑ j, β j * ∑ l, ∑ i', γ l i' j * σ l i' ^ p ^ q =
        ∑ l, ∑ i', (∑ j, β j * γ l i' j) * σ l i' ^ p ^ q := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro l _
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i' _
      apply Finset.sum_congr rfl; intro j _; ring
    rw [Finset.sum_congr rfl (fun l _ => h1 l), h2, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro l _
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i' _; ring
  rw [hexp]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (by positivity) (fun l _ => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (by positivity) (fun i' _ => ?_))) hRθ
  rw [norm_mul, norm_pow, mul_comm]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hσR l i') _) (hclose l i') (norm_nonneg _)
    (by positivity)

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NearFibers

import Mathlib

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace LogRegularNormality
open AddMonoidAlgebra
open scoped Pointwise

def IsCompletelyIntegrallyClosedDvd (O : Type*) [CommRing O] : Prop :=
  ∀ a b d : O, b ≠ 0 → d ≠ 0 → (∀ n : ℕ, b ^ n ∣ d * a ^ n) → b ∣ a

theorem pow_dvd_mul_sub_mul_pow {O : Type*} [CommRing O] {a b d : O} (h : ∀ n : ℕ, b ^ n ∣ d * a ^ n) (e : O)
    (n : ℕ) : b ^ n ∣ d * (a - b * e) ^ n := by
  have hab : a - b * e = a + b * (-e) := by ring
  rw [hab, add_pow, Finset.mul_sum]
  refine Finset.dvd_sum fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  obtain ⟨c, hc⟩ := h i
  have hb : b ^ n = b ^ i * b ^ (n - i) := by rw [← pow_add, Nat.add_sub_cancel' hi']
  refine ⟨c * (-e) ^ (n - i) * (n.choose i : O), ?_⟩
  calc d * (a ^ i * (b * -e) ^ (n - i) * (n.choose i : O))
      = (d * a ^ i) * b ^ (n - i) * (-e) ^ (n - i) * (n.choose i : O) := by rw [mul_pow]; ring
    _ = b ^ n * (c * (-e) ^ (n - i) * (n.choose i : O)) := by rw [hc, hb]; ring

theorem exists_algebraMap_eq_of_forall_mul_pow {R K : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [Field K] [Algebra R K] [IsFractionRing R K] {x : K} {c : R} (hc : c ≠ 0)
    (h : ∀ n : ℕ, ∃ r : R, algebraMap R K r = algebraMap R K c * x ^ n) :
    ∃ y : R, algebraMap R K y = x := by
  have hc' : algebraMap R K c ≠ 0 := by
    rwa [Ne, IsFractionRing.to_map_eq_zero_iff]
  set M : Submodule R K := Submodule.span R {(algebraMap R K c)⁻¹}
  have hMfg : M.FG := ⟨{(algebraMap R K c)⁻¹}, by simp [M]⟩
  have : IsNoetherian R M := isNoetherian_of_fg_of_noetherian M hMfg
  have hle : (Algebra.adjoin R {x}).toSubmodule ≤ M := by
    rw [Algebra.adjoin_eq_span, Submodule.span_le]
    rintro _ hz
    obtain ⟨n, rfl⟩ := Submonoid.mem_closure_singleton.mp hz
    obtain ⟨r, hr⟩ := h n
    have : x ^ n = r • (algebraMap R K c)⁻¹ := by
      rw [Algebra.smul_def, hr, mul_comm (algebraMap R K c), mul_assoc, mul_inv_cancel₀ hc', mul_one]
    rw [SetLike.mem_coe, this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hint : IsIntegral R x :=
    IsIntegral.of_mem_of_fg _ (Submodule.FG.of_le_of_isNoetherian hle) x (Algebra.subset_adjoin rfl)
  exact (isIntegrallyClosed_iff K).mp inferInstance hint

theorem isCompletelyIntegrallyClosedDvd_of_isIntegrallyClosed (R : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] :
    IsCompletelyIntegrallyClosedDvd R := by
  intro a b d hb hd h
  let K := FractionRing R
  have hbm : b ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero hb
  set x : K := IsLocalization.mk' K a ⟨b, hbm⟩
  have hx : x * algebraMap R K b = algebraMap R K a := IsLocalization.mk'_spec K a ⟨b, hbm⟩
  have hb' : algebraMap R K b ≠ 0 := by rwa [Ne, IsFractionRing.to_map_eq_zero_iff]
  obtain ⟨y, hy⟩ := exists_algebraMap_eq_of_forall_mul_pow (K := K) hd (x := x) (fun n => by
    obtain ⟨e, he⟩ := h n
    refine ⟨e, ?_⟩
    have h1 := congrArg (algebraMap R K) he
    simp only [map_mul, map_pow, ← hx, mul_pow] at h1
    have h2 : (algebraMap R K b) ^ n ≠ 0 := pow_ne_zero _ hb'
    apply mul_left_cancel₀ h2
    rw [← h1]; ring)
  refine ⟨y, IsFractionRing.injective R K ?_⟩
  rw [map_mul, hy, mul_comm, hx]

theorem exists_eq_sum_nsmul_of_mem_closure {r : ℕ} (G : Finset (Fin r → ℤ)) {x : Fin r → ℤ}
    (hx : x ∈ AddSubmonoid.closure (G : Set (Fin r → ℤ))) :
    ∃ c : (Fin r → ℤ) → ℕ, x = ∑ g ∈ G, c g • g := by
  classical
  induction hx using AddSubmonoid.closure_induction with
  | mem g hg =>
    refine ⟨fun h => if h = g then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single g (fun h _ hne => by simp [hne])
      (fun hn => (hn (Finset.mem_coe.1 hg)).elim)]
    simp
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c1, rfl⟩ := hx
    obtain ⟨c2, rfl⟩ := hy
    exact ⟨c1 + c2, by simp [add_smul, Finset.sum_add_distrib]⟩

theorem mem_of_forall_add_nsmul_mem {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} (hQ : Q.FG)
    (hsat : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q) {m w : Fin r → ℤ}
    (h : ∀ n : ℕ, m + n • w ∈ Q) : w ∈ Q := by
  classical
  obtain ⟨G, hG, -⟩ := hQ.exists_minimal_closure_eq
  have hGQ : ∀ g ∈ G, g ∈ Q := fun g hg => hG ▸ AddSubmonoid.subset_closure hg
  have hmem : ∀ n : ℕ, m + n • w ∈ AddSubmonoid.closure (G : Set (Fin r → ℤ)) := fun n => by
    rw [hG]; exact h n
  choose c hc using fun n : ℕ => exists_eq_sum_nsmul_of_mem_closure G (hmem n)
  obtain ⟨i, j, hij, hle⟩ := (wellQuasiOrdered_le (α := G → ℕ)) (fun n g => c n g)
  have hterm : ∀ g ∈ G, (c j g - c i g) • g = c j g • g - c i g • g := by
    intro g hg
    have := hle ⟨g, hg⟩
    rw [eq_sub_iff_add_eq, ← add_smul, Nat.sub_add_cancel this]
  have hsum : (j - i) • w = ∑ g ∈ G, (c j g - c i g) • g := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← hc j, ← hc i]
    have : (j - i) • w + i • w = j • w := by rw [← add_smul, Nat.sub_add_cancel hij.le]
    rw [← this]; abel
  refine hsat w (j - i) (by omega) ?_
  rw [hsum]
  exact Q.sum_mem fun g hg => Q.nsmul_mem (hGQ g hg) _

theorem setOf_apply_eq_finite {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} (hQ : Q.FG) (lam : Q →+ ℕ)
    (hlam : ∀ q, lam q = 0 → q = 0) (N : ℕ) : {q : Q | lam q = N}.Finite := by
  classical
  obtain ⟨G, hG, -⟩ := hQ.exists_minimal_closure_eq
  have hGQ : ∀ g ∈ G, g ∈ Q := fun g hg => hG ▸ AddSubmonoid.subset_closure hg
  let f : (G → Fin (N + 1)) → (Fin r → ℤ) := fun d => ∑ g : G, (d g : ℕ) • (g : Fin r → ℤ)
  refine ((Set.finite_range f).preimage Subtype.val_injective.injOn).subset ?_
  intro q hq
  have hq0 : lam q = N := hq
  have hmem : (q : Fin r → ℤ) ∈ AddSubmonoid.closure (G : Set (Fin r → ℤ)) := by rw [hG]; exact q.2
  obtain ⟨c, hc⟩ := exists_eq_sum_nsmul_of_mem_closure G hmem
  have hq' : q = ∑ g : G, c g • (⟨g, hGQ g g.2⟩ : Q) := by
    apply Subtype.ext
    rw [hc, ← Finset.sum_coe_sort G]
    push_cast
    rfl
  have hlq : lam q = ∑ g : G, c g * lam ⟨g, hGQ g g.2⟩ := by
    conv_lhs => rw [hq']
    rw [map_sum]
    simp only [map_nsmul, smul_eq_mul]
  have hbound : ∀ g : G, (g : Fin r → ℤ) ≠ 0 → c g ≤ N := by
    intro g hg0
    have hpos : 1 ≤ lam ⟨g, hGQ g g.2⟩ :=
      Nat.one_le_iff_ne_zero.2 fun h0 => hg0 (congrArg Subtype.val (hlam _ h0))
    have h1 : c g * lam ⟨g, hGQ g g.2⟩ ≤ lam q := by
      rw [hlq]
      exact Finset.single_le_sum (f := fun g : G => c g * lam ⟨g, hGQ g g.2⟩)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)
    have h2 : c g ≤ c g * lam ⟨g, hGQ g g.2⟩ := Nat.le_mul_of_pos_right _ hpos
    omega
  refine ⟨fun g => ⟨if (g : Fin r → ℤ) = 0 then 0 else c g, ?_⟩, ?_⟩
  · split_ifs with h
    · omega
    · have := hbound g h; omega
  · simp only [f]
    rw [hc, ← Finset.sum_coe_sort G]
    refine Finset.sum_congr rfl fun g _ => ?_
    split_ifs with h <;> simp [h]

end LogRegularNormality
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts

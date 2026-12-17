import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Ideal.Span

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.AdicSectionValue

variable {S S' R : Type*} [CommRing S] [CommRing S'] [CommRing R]

structure SectionApproxData (Φ : S →+* S') (κ : S →+* R) (g F X : S') (z : R) (s' : S') (N : ℕ) where
  m : ℕ
  a : S
  a₁ : S
  q : R
  q₁ : R
  unit : IsUnit q₁
  rel : Φ a - Φ a₁ * s' ∈ Ideal.span ({g, F ^ m * X ^ N} : Set S')
  rel₁ : Φ a₁ ∈ Ideal.span ({g, F ^ m} : Set S')
  hq : z ^ m * q = κ a
  hq₁ : z ^ m * q₁ = κ a₁

theorem mul_mem_span_pair_mul {g u v x y : S'} (hx : x ∈ Ideal.span ({g, u} : Set S')) (hy : y ∈ Ideal.span ({g, v} : Set S')) :
    x * y ∈ Ideal.span ({g, u * v} : Set S') := by
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hx
  obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.1 hy
  exact Ideal.mem_span_pair.2 ⟨a * c * g + a * d * v + b * c * u, b * d, by ring⟩

theorem mem_span_pair_of_mem_span_pair_mul {g u x : S'} (w : S') (hx : x ∈ Ideal.span ({g, u * w} : Set S')) :
    x ∈ Ideal.span ({g, u} : Set S') := by
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hx
  exact Ideal.mem_span_pair.2 ⟨a, b * w, by ring⟩

theorem mem_span_pair_of_mem_span_singleton {g u x : S'} (hx : x ∈ Ideal.span ({g} : Set S')) : x ∈ Ideal.span ({g, u} : Set S') := by
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  exact Ideal.mem_span_pair.2 ⟨a, 0, by ring⟩

variable {Φ : S →+* S'} {κ : S →+* R} {g F X : S'} {z ϖ : R}

namespace SectionApproxData

def ofLE {s' : S'} {N N' : ℕ} (D : SectionApproxData Φ κ g F X z s' N') (h : N ≤ N') : SectionApproxData Φ κ g F X z s' N :=
  { D with rel := mem_span_pair_of_mem_span_pair_mul (X ^ (N' - N)) (by
      rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' h]; exact D.rel) }

theorem map_numerator_mem_span {s' : S'} {N : ℕ} (D : SectionApproxData Φ κ g F X z s' N) : Φ D.a ∈ Ideal.span ({g, F ^ D.m} : Set S') := by
  have h1 := mem_span_pair_of_mem_span_pair_mul (X ^ N) D.rel
  have h2 : Φ D.a₁ * s' ∈ Ideal.span ({g, F ^ D.m} : Set S') := Ideal.mul_mem_right _ _ D.rel₁
  have e : Φ D.a = (Φ D.a - Φ D.a₁ * s') + Φ D.a₁ * s' := by ring
  rw [e]; exact Ideal.add_mem _ h1 h2

end SectionApproxData

theorem eq_zero_of_pow_mul_eq_zero (hz : ∀ x : R, z * x = 0 → x = 0) (N : ℕ) (x : R) (h : z ^ N * x = 0) : x = 0 := by
  induction N generalizing x with
  | zero => simpa using h
  | succ N ih => exact hz x (ih _ (by rw [← mul_assoc, ← pow_succ]; exact h))

theorem cross_mul_sub_mem_span_pow (hz : ∀ x : R, z * x = 0 → x = 0)
    (hpull : ∀ (e : S) (M N : ℕ), Φ e ∈ Ideal.span ({g, F ^ M * X ^ N} : Set S') → ∃ r, κ e = z ^ M * ϖ ^ N * r)
    {s' : S'} {N : ℕ} (D E : SectionApproxData Φ κ g F X z s' N) :
    D.q * E.q₁ - E.q * D.q₁ ∈ Ideal.span ({ϖ ^ N} : Set R) := by
  have hrel : Φ (D.a * E.a₁ - E.a * D.a₁) ∈ Ideal.span ({g, F ^ (D.m + E.m) * X ^ N} : Set S') := by
    have e1 : Φ (D.a * E.a₁ - E.a * D.a₁) = (Φ D.a - Φ D.a₁ * s') * Φ E.a₁ - (Φ E.a - Φ E.a₁ * s') * Φ D.a₁ := by
      rw [map_sub, map_mul, map_mul]; ring
    have k1 := mul_mem_span_pair_mul D.rel E.rel₁
    have k2 := mul_mem_span_pair_mul E.rel D.rel₁
    rw [show F ^ D.m * X ^ N * F ^ E.m = F ^ (D.m + E.m) * X ^ N by ring] at k1
    rw [show F ^ E.m * X ^ N * F ^ D.m = F ^ (D.m + E.m) * X ^ N by ring] at k2
    rw [e1]; exact Ideal.sub_mem _ k1 k2
  obtain ⟨r, hr⟩ := hpull _ _ _ hrel
  have e2 : κ (D.a * E.a₁ - E.a * D.a₁) = z ^ (D.m + E.m) * (D.q * E.q₁ - E.q * D.q₁) := by
    rw [map_sub, map_mul, map_mul, ← D.hq, ← E.hq₁, ← E.hq, ← D.hq₁, pow_add]; ring
  have e3 : D.q * E.q₁ - E.q * D.q₁ = ϖ ^ N * r := by
    rw [← sub_eq_zero]
    apply eq_zero_of_pow_mul_eq_zero hz (D.m + E.m)
    rw [mul_sub, ← e2, hr]; ring
  rw [e3]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

def IsSectionValue (Φ : S →+* S') (κ : S →+* R) (g F X : S') (z ϖ : R) (s' : S') (y : R) : Prop :=
  ∀ (N : ℕ) (D : SectionApproxData Φ κ g F X z s' N), y * D.q₁ - D.q ∈ Ideal.span ({ϖ ^ N} : Set R)

theorem mem_span_pow_of_mul_isUnit_mem {q₁ x : R} (hu : IsUnit q₁) (N : ℕ) (h : x * q₁ ∈ Ideal.span ({ϖ ^ N} : Set R)) :
    x ∈ Ideal.span ({ϖ ^ N} : Set R) := by
  have e : x = x * q₁ * ↑hu.unit⁻¹ := by rw [mul_assoc, IsUnit.mul_val_inv, mul_one]
  rw [e]; exact Ideal.mul_mem_right _ _ h

theorem isSectionValue_of_forall_approx (hz : ∀ x : R, z * x = 0 → x = 0)
    (hpull : ∀ (e : S) (M N : ℕ), Φ e ∈ Ideal.span ({g, F ^ M * X ^ N} : Set S') → ∃ r, κ e = z ^ M * ϖ ^ N * r)
    {s' : S'} {y : R} (h : ∀ N, ∃ D : SectionApproxData Φ κ g F X z s' N, y * D.q₁ - D.q ∈ Ideal.span ({ϖ ^ N} : Set R)) :
    IsSectionValue Φ κ g F X z ϖ s' y := by
  intro N E
  obtain ⟨D, hD⟩ := h N
  have hc := cross_mul_sub_mem_span_pow hz hpull D E
  apply mem_span_pow_of_mul_isUnit_mem D.unit N
  have e : (y * E.q₁ - E.q) * D.q₁ = (y * D.q₁ - D.q) * E.q₁ + (D.q * E.q₁ - E.q * D.q₁) := by ring
  rw [e]; exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hD) hc

theorem isSectionValue_unique [hR : IsAdicComplete (Ideal.span ({ϖ} : Set R)) R]
    (hd : ∀ s' N, Nonempty (SectionApproxData Φ κ g F X z s' N)) {s' : S'} {y y' : R}
    (hy : IsSectionValue Φ κ g F X z ϖ s' y) (hy' : IsSectionValue Φ κ g F X z ϖ s' y') : y = y' := by
  rw [← sub_eq_zero]
  refine (IsAdicComplete.toIsHausdorff (I := Ideal.span ({ϖ} : Set R)) (M := R)).haus _ fun N => ?_
  rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]
  obtain ⟨D⟩ := hd s' N
  apply mem_span_pow_of_mul_isUnit_mem D.unit N
  have e : (y - y') * D.q₁ = (y * D.q₁ - D.q) - (y' * D.q₁ - D.q) := by ring
  rw [e]; exact Ideal.sub_mem _ (hy N D) (hy' N D)

theorem exists_isSectionValue [hR : IsAdicComplete (Ideal.span ({ϖ} : Set R)) R] (hz : ∀ x : R, z * x = 0 → x = 0)
    (hpull : ∀ (e : S) (M N : ℕ), Φ e ∈ Ideal.span ({g, F ^ M * X ^ N} : Set S') → ∃ r, κ e = z ^ M * ϖ ^ N * r)
    (hd : ∀ s' N, Nonempty (SectionApproxData Φ κ g F X z s' N)) (s' : S') : ∃ y, IsSectionValue Φ κ g F X z ϖ s' y := by
  classical
  let D : ∀ N, SectionApproxData Φ κ g F X z s' N := fun N => Classical.choice (hd s' N)
  let x : ℕ → R := fun N => (D N).q * ↑(D N).unit.unit⁻¹
  have hx : ∀ N, x N * (D N).q₁ = (D N).q := fun N => by
    show (D N).q * ↑(D N).unit.unit⁻¹ * (D N).q₁ = (D N).q
    rw [mul_assoc, IsUnit.val_inv_mul, mul_one]
  have hcau : ∀ N N', N ≤ N' → x N - x N' ∈ Ideal.span ({ϖ ^ N} : Set R) := by
    intro N N' hNN
    have hc := cross_mul_sub_mem_span_pow hz hpull (D N) ((D N').ofLE hNN)
    apply mem_span_pow_of_mul_isUnit_mem (D N).unit N
    apply mem_span_pow_of_mul_isUnit_mem (D N').unit N
    have e : (x N - x N') * (D N).q₁ * (D N').q₁ = (D N).q * (D N').q₁ - (D N').q * (D N).q₁ := by
      rw [sub_mul, sub_mul, hx N, mul_right_comm (x N'), hx N']
    rw [e]; exact hc
  obtain ⟨L, hL⟩ := (IsAdicComplete.toIsPrecomplete (I := Ideal.span ({ϖ} : Set R)) (M := R)).prec
    (f := x) (fun {m m'} hmm => by
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]; exact hcau m m' hmm)
  refine ⟨L, isSectionValue_of_forall_approx hz hpull fun N => ⟨D N, ?_⟩⟩
  have h1 := hL N
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow] at h1
  have e : L * (D N).q₁ - (D N).q = -((x N - L) * (D N).q₁) := by rw [sub_mul, hx N]; ring
  rw [e]; exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_right _ _ h1)

theorem exists_ringHom_section_of_isAdicComplete (Φ : S →+* S') (κ : S →+* R) (g F X : S') (z ϖ : R)
    [hR : IsAdicComplete (Ideal.span ({ϖ} : Set R)) R] (hz : ∀ x : R, z * x = 0 → x = 0)
    (hpull : ∀ (e : S) (M N : ℕ), Φ e ∈ Ideal.span ({g, F ^ M * X ^ N} : Set S') → ∃ r, κ e = z ^ M * ϖ ^ N * r)
    (hd : ∀ s' N, Nonempty (SectionApproxData Φ κ g F X z s' N)) :
    ∃ σ : S' →+* R, (∀ s, σ (Φ s) = κ s) ∧ (∀ s' ∈ Ideal.span ({g} : Set S'), σ s' = 0) ∧
      ∀ s' N (D : SectionApproxData Φ κ g F X z s' N), σ s' * D.q₁ - D.q ∈ Ideal.span ({ϖ ^ N} : Set R) := by
  classical
  choose f hf using exists_isSectionValue hz hpull hd
  have hex : ∀ s' y, (∀ N, ∃ D : SectionApproxData Φ κ g F X z s' N, y * D.q₁ - D.q ∈ Ideal.span ({ϖ ^ N} : Set R)) →
      f s' = y := fun s' y h => isSectionValue_unique hd (hf s') (isSectionValue_of_forall_approx hz hpull h)
  have hΦ : ∀ s, f (Φ s) = κ s := fun s => hex _ _ fun N =>
    ⟨⟨0, s, 1, κ s, 1, isUnit_one, by simp, Ideal.mem_span_pair.2 ⟨0, 1, by simp⟩, by simp, by simp⟩, by simp⟩
  have hone : f 1 = 1 := by simpa using hΦ 1
  have hzero : f 0 = 0 := by simpa using hΦ 0
  have hadd : ∀ s' t', f (s' + t') = f s' + f t' := by
    intro s' t'
    refine hex _ _ fun N => ?_
    obtain ⟨D⟩ := hd s' N
    obtain ⟨E⟩ := hd t' N
    refine ⟨⟨D.m + E.m, D.a * E.a₁ + E.a * D.a₁, D.a₁ * E.a₁, D.q * E.q₁ + E.q * D.q₁, D.q₁ * E.q₁,
      D.unit.mul E.unit, ?_, ?_, ?_, ?_⟩, ?_⟩
    · have e : Φ (D.a * E.a₁ + E.a * D.a₁) - Φ (D.a₁ * E.a₁) * (s' + t') =
          (Φ D.a - Φ D.a₁ * s') * Φ E.a₁ + (Φ E.a - Φ E.a₁ * t') * Φ D.a₁ := by
        simp only [map_add, map_mul]; ring
      have k1 := mul_mem_span_pair_mul D.rel E.rel₁
      have k2 := mul_mem_span_pair_mul E.rel D.rel₁
      rw [show F ^ D.m * X ^ N * F ^ E.m = F ^ (D.m + E.m) * X ^ N by ring] at k1
      rw [show F ^ E.m * X ^ N * F ^ D.m = F ^ (D.m + E.m) * X ^ N by ring] at k2
      rw [e]; exact Ideal.add_mem _ k1 k2
    · have k := mul_mem_span_pair_mul D.rel₁ E.rel₁
      rw [← pow_add] at k; rw [map_mul]; exact k
    · rw [map_add, map_mul, map_mul, ← D.hq, ← E.hq₁, ← E.hq, ← D.hq₁, pow_add]; ring
    · rw [map_mul, ← D.hq₁, ← E.hq₁, pow_add]; ring
    · have e : (f s' + f t') * (D.q₁ * E.q₁) - (D.q * E.q₁ + E.q * D.q₁) =
          (f s' * D.q₁ - D.q) * E.q₁ + (f t' * E.q₁ - E.q) * D.q₁ := by ring
      rw [e]; exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (hf s' N D)) (Ideal.mul_mem_right _ _ (hf t' N E))
  have hmul : ∀ s' t', f (s' * t') = f s' * f t' := by
    intro s' t'
    refine hex _ _ fun N => ?_
    obtain ⟨D⟩ := hd s' N
    obtain ⟨E⟩ := hd t' N
    refine ⟨⟨D.m + E.m, D.a * E.a, D.a₁ * E.a₁, D.q * E.q, D.q₁ * E.q₁, D.unit.mul E.unit, ?_, ?_, ?_, ?_⟩, ?_⟩
    · have e : Φ (D.a * E.a) - Φ (D.a₁ * E.a₁) * (s' * t') =
          (Φ D.a - Φ D.a₁ * s') * Φ E.a + Φ D.a₁ * s' * (Φ E.a - Φ E.a₁ * t') := by
        simp only [map_mul]; ring
      have k1 := mul_mem_span_pair_mul D.rel E.map_numerator_mem_span
      have k2 := mul_mem_span_pair_mul (Ideal.mul_mem_right s' _ D.rel₁) E.rel
      rw [show F ^ D.m * X ^ N * F ^ E.m = F ^ (D.m + E.m) * X ^ N by ring] at k1
      rw [show F ^ D.m * (F ^ E.m * X ^ N) = F ^ (D.m + E.m) * X ^ N by ring] at k2
      rw [e]; exact Ideal.add_mem _ k1 k2
    · have k := mul_mem_span_pair_mul D.rel₁ E.rel₁
      rw [← pow_add] at k; rw [map_mul]; exact k
    · rw [map_mul, ← D.hq, ← E.hq, pow_add]; ring
    · rw [map_mul, ← D.hq₁, ← E.hq₁, pow_add]; ring
    · have e : f s' * f t' * (D.q₁ * E.q₁) - D.q * E.q =
          (f s' * D.q₁ - D.q) * (f t' * E.q₁) + D.q * (f t' * E.q₁ - E.q) := by ring
      rw [e]; exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (hf s' N D)) (Ideal.mul_mem_left _ _ (hf t' N E))
  refine ⟨⟨⟨⟨f, hone⟩, hmul⟩, hzero, hadd⟩, hΦ, fun s' hs' => ?_, fun s' N D => hf s' N D⟩
  refine hex _ _ fun N => ⟨⟨0, 0, 1, 0, 1, isUnit_one, ?_, Ideal.mem_span_pair.2 ⟨0, 1, by simp⟩,
    by simp, by simp⟩, by simp⟩
  have : -s' ∈ Ideal.span ({g, F ^ 0 * X ^ N} : Set S') := mem_span_pair_of_mem_span_singleton ((Ideal.neg_mem_iff _).2 hs')
  simpa using this

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.AdicSectionValue

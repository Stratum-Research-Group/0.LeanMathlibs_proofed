import Mathlib
import Desingularization.SemistableReduction.StrictSemistability.KnudsenMumfordWaterman

namespace Desingularization.SemistableReduction.RationalConeComplexes

open Desingularization.SemistableReduction.KnudsenMumfordWaterman

theorem mem_rationalCone_iff {r : ℕ} (s : Finset (Fin r → ℤ)) (x : Fin r → ℚ) :
    x ∈ rationalCone s ↔ ∃ a : (Fin r → ℤ) → ℚ, (∀ v, 0 ≤ a v) ∧ x = ∑ v ∈ s, a v • toRatVec v := Iff.rfl

theorem toRatVec_injective {r : ℕ} : Function.Injective (toRatVec : (Fin r → ℤ) → Fin r → ℚ) := by
  intro v w h
  funext i
  have := congrFun h i
  simpa [toRatVec] using this

theorem toRatVec_sum_zsmul {r : ℕ} (t : Finset (Fin r → ℤ)) (z : (Fin r → ℤ) → ℤ) :
    toRatVec (∑ v ∈ t, z v • v) = ∑ v ∈ t, (z v : ℚ) • toRatVec v := by
  funext i
  simp [toRatVec, Finset.sum_apply]

theorem toRatVec_zsmul {r : ℕ} (a : ℤ) (v : Fin r → ℤ) : toRatVec (a • v) = (a : ℚ) • toRatVec v := by
  funext i
  simp [toRatVec]

theorem exists_pos_nat_mul_eq_intCast {r : ℕ} (t : Finset (Fin r → ℤ)) (f : (Fin r → ℤ) → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ z : (Fin r → ℤ) → ℤ, ∀ v ∈ t, (z v : ℚ) = N * f v := by
  refine ⟨∏ v ∈ t, (f v).den, Finset.prod_pos fun v _ => (f v).den_pos,
    fun v => ⌊((∏ w ∈ t, (f w).den : ℕ) : ℚ) * f v⌋, fun v hv => ?_⟩
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun w => (f w).den) hv
  have hm' : (∏ w ∈ t, (f w).den) = (f v).den * m := hm
  have key : ((∏ w ∈ t, (f w).den : ℕ) : ℚ) * f v = ((m * (f v).num : ℤ) : ℚ) := by
    rw [hm']
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  show ((⌊((∏ w ∈ t, (f w).den : ℕ) : ℚ) * f v⌋ : ℤ) : ℚ) = _
  rw [key, Int.floor_intCast]

theorem eq_zero_of_linearIndependent_of_sum_smul_eq_zero {r : ℕ} {t : Finset (Fin r → ℤ)}
    (ht : LinearIndependent ℤ (fun v : t => (v : Fin r → ℤ))) (f : (Fin r → ℤ) → ℚ)
    (hf : ∑ v ∈ t, f v • toRatVec v = 0) : ∀ v ∈ t, f v = 0 := by
  obtain ⟨N, hN, z, hz⟩ := exists_pos_nat_mul_eq_intCast t f
  have h0 : ∑ v ∈ t, z v • v = 0 := by
    apply toRatVec_injective
    rw [toRatVec_sum_zsmul]
    have e0 : toRatVec (0 : Fin r → ℤ) = 0 := by funext i; simp [toRatVec]
    rw [e0]
    calc ∑ v ∈ t, (z v : ℚ) • toRatVec v = ∑ v ∈ t, ((N : ℚ) * f v) • toRatVec v :=
          Finset.sum_congr rfl fun v hv => by rw [hz v hv]
      _ = (N : ℚ) • ∑ v ∈ t, f v • toRatVec v := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun v _ => by rw [mul_smul]
      _ = 0 := by rw [hf, smul_zero]
  have h1 := (Fintype.linearIndependent_iff.mp ht) (fun x => z x)
    (by rw [Finset.sum_coe_sort t (fun v => z v • v)]; exact h0)
  intro v hv
  have hzv : z v = 0 := h1 ⟨v, hv⟩
  have h2 := hz v hv
  rw [hzv, Int.cast_zero] at h2
  rcases mul_eq_zero.mp h2.symm with h | h
  · exact absurd h (Nat.cast_ne_zero.mpr hN.ne')
  · exact h

theorem add_mem_rationalCone {r : ℕ} {V : Finset (Fin r → ℤ)} {x y : Fin r → ℚ} (hx : x ∈ rationalCone V)
    (hy : y ∈ rationalCone V) : x + y ∈ rationalCone V := by
  obtain ⟨a, ha, rfl⟩ := (mem_rationalCone_iff V x).mp hx
  obtain ⟨b, hb, rfl⟩ := (mem_rationalCone_iff V y).mp hy
  refine (mem_rationalCone_iff V _).mpr ⟨a + b, fun v => add_nonneg (ha v) (hb v), ?_⟩
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by rw [Pi.add_apply, add_smul]

theorem smul_mem_rationalCone {r : ℕ} {V : Finset (Fin r → ℤ)} {x : Fin r → ℚ} {q : ℚ} (hq : 0 ≤ q)
    (hx : x ∈ rationalCone V) : q • x ∈ rationalCone V := by
  obtain ⟨a, ha, rfl⟩ := (mem_rationalCone_iff V x).mp hx
  refine (mem_rationalCone_iff V _).mpr ⟨fun v => q * a v, fun v => mul_nonneg hq (ha v), ?_⟩
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun v _ => by rw [mul_smul]

theorem zero_mem_rationalCone {r : ℕ} (V : Finset (Fin r → ℤ)) : (0 : Fin r → ℚ) ∈ rationalCone V :=
  (mem_rationalCone_iff V _).mpr ⟨0, fun _ => le_refl 0, by simp⟩

theorem sum_toRatVec_mem_rationalCone {r : ℕ} {V : Finset (Fin r → ℤ)} (s : Finset (Fin r → ℤ))
    (h : ∀ u ∈ s, toRatVec u ∈ rationalCone V) : ∑ u ∈ s, toRatVec u ∈ rationalCone V := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_rationalCone V
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact add_mem_rationalCone (h x (Finset.mem_insert_self _ _))
      (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

theorem toRatVec_mem_rationalCone {r : ℕ} {V : Finset (Fin r → ℤ)} {v : Fin r → ℤ} (hv : v ∈ V) :
    toRatVec v ∈ rationalCone V := by
  classical
  refine (mem_rationalCone_iff V _).mpr ⟨fun w => if w = v then 1 else 0, fun w => ?_, ?_⟩
  · show (0 : ℚ) ≤ if w = v then 1 else 0
    split_ifs <;> norm_num
  · simp only [ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_eq' V v, if_pos hv]

theorem exists_toRatVec_eq_sum_of_maximal_simplex {r : ℕ} {V : Finset (Fin r → ℤ)} {ℓ : (Fin r → ℤ) →+ ℤ} {c : ℕ}
    {T : Finset (Finset (Fin r → ℤ))} (h : IsUnimodularTriangulation V ℓ c T)
    {s : Finset (Fin r → ℤ)} (hs : s ∈ T) (hmax : ∀ t ∈ T, s ⊆ t → t = s)
    {v : Fin r → ℤ} (hv : v ∈ V) : ∃ δ : (Fin r → ℤ) → ℚ, toRatVec v = ∑ u ∈ s, δ u • toRatVec u := by
  classical
  obtain ⟨-, hmem, hcov, hint⟩ := h
  set b : Fin r → ℚ := ∑ u ∈ s, toRatVec u with hb
  set d : Fin r → ℚ := toRatVec v with hd
  have hbV : b ∈ rationalCone V := sum_toRatVec_mem_rationalCone s fun u hu => (hmem s hs).1 u hu
  have hdV : d ∈ rationalCone V := toRatVec_mem_rationalCone hv
  have hP : ∀ k : ℕ, b + (1 / ((k : ℚ) + 1)) • d ∈ rationalCone V := fun k =>
    add_mem_rationalCone hbV (smul_mem_rationalCone (by positivity) hdV)
  choose tf htfT htf using fun k : ℕ => hcov _ (hP k)
  obtain ⟨⟨t0, ht0⟩, hinf⟩ := Finite.exists_infinite_fiber (fun k : ℕ => (⟨tf k, htfT k⟩ : T))
  have hfib : (fun k : ℕ => (⟨tf k, htfT k⟩ : T)) ⁻¹' {⟨t0, ht0⟩} = {k | tf k = t0} := by
    ext k
    simp [Subtype.ext_iff]
  have hK : Set.Infinite {k : ℕ | tf k = t0} := by
    rw [← hfib]
    exact Set.infinite_coe_iff.mp hinf
  have hα : ∀ k, tf k = t0 → ∃ α : (Fin r → ℤ) → ℚ, (∀ w, 0 ≤ α w) ∧
      b + (1 / ((k : ℚ) + 1)) • d = ∑ w ∈ t0, α w • toRatVec w := fun k hk => by
    have := htf k
    rw [hk] at this
    exact (mem_rationalCone_iff t0 _).mp this
  have hind := (hmem t0 ht0).2.2.1
  obtain ⟨k1, hk1⟩ := hK.nonempty
  obtain ⟨k2, hk2, hk12⟩ := hK.exists_gt k1
  obtain ⟨α1, hα1, e1⟩ := hα k1 hk1
  obtain ⟨α2, hα2, e2⟩ := hα k2 hk2
  set ε1 : ℚ := 1 / ((k1 : ℚ) + 1) with hε1
  set ε2 : ℚ := 1 / ((k2 : ℚ) + 1) with hε2
  have hε1pos : 0 < ε1 := by positivity
  have hε12 : ε2 < ε1 := by
    rw [hε1, hε2]
    apply one_div_lt_one_div_of_lt (by positivity)
    have : (k1 : ℚ) < k2 := by exact_mod_cast hk12
    linarith
  have hne : ε1 - ε2 ≠ 0 := (sub_pos.mpr hε12).ne'
  set δ : (Fin r → ℤ) → ℚ := fun w => (ε1 - ε2)⁻¹ * (α1 w - α2 w) with hδ
  set β : (Fin r → ℤ) → ℚ := fun w => α1 w - ε1 * δ w with hβ
  have hdδ : d = ∑ w ∈ t0, δ w • toRatVec w := by
    have h1 : ∑ w ∈ t0, δ w • toRatVec w = (ε1 - ε2)⁻¹ • ((b + ε1 • d) - (b + ε2 • d)) := by
      rw [e1, e2, ← Finset.sum_sub_distrib, Finset.smul_sum]
      exact Finset.sum_congr rfl fun w _ => by rw [← sub_smul, smul_smul]
    rw [h1, add_sub_add_left_eq_sub, ← sub_smul, smul_smul, inv_mul_cancel₀ hne, one_smul]
  have hbβ : b = ∑ w ∈ t0, β w • toRatVec w := by
    have h1 : ∑ w ∈ t0, β w • toRatVec w = ∑ w ∈ t0, α1 w • toRatVec w - ε1 • ∑ w ∈ t0, δ w • toRatVec w := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ => by rw [smul_smul, ← sub_smul]
    rw [h1, ← e1, ← hdδ, add_sub_cancel_right]
  have hcoef : ∀ k : ℕ, ∀ α : (Fin r → ℤ) → ℚ,
      b + (1 / ((k : ℚ) + 1)) • d = ∑ w ∈ t0, α w • toRatVec w →
      ∀ w ∈ t0, α w = β w + (1 / ((k : ℚ) + 1)) * δ w := fun k α hk w hw => by
    have hz : ∑ u ∈ t0, (α u - (β u + (1 / ((k : ℚ) + 1)) * δ u)) • toRatVec u = 0 := by
      have h1 : ∑ u ∈ t0, (α u - (β u + (1 / ((k : ℚ) + 1)) * δ u)) • toRatVec u =
          ∑ u ∈ t0, α u • toRatVec u - (∑ u ∈ t0, β u • toRatVec u +
            (1 / ((k : ℚ) + 1)) • ∑ u ∈ t0, δ u • toRatVec u) := by
        rw [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun u _ => by rw [smul_smul, ← add_smul, ← sub_smul]
      rw [h1, ← hk, ← hbβ, ← hdδ, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_linearIndependent_of_sum_smul_eq_zero hind _ hz w hw)
  have hβnn : ∀ w ∈ t0, 0 ≤ β w := by
    intro w hw
    by_contra hneg
    have hb0 : 0 < -β w := by linarith [not_le.mp hneg]
    obtain ⟨N, hN⟩ := exists_nat_gt (δ w / (-β w))
    obtain ⟨k, hk, hkN⟩ := hK.exists_gt N
    obtain ⟨α, hαnn, eα⟩ := hα k hk
    have hαw := hcoef k α eα w hw
    have hkpos : (0 : ℚ) < (k : ℚ) + 1 := by positivity
    have h1 : δ w < ((k : ℚ) + 1) * (-β w) := by
      have : δ w / (-β w) < (k : ℚ) + 1 := by
        have : (N : ℚ) < k := by exact_mod_cast hkN
        linarith
      exact (div_lt_iff₀ hb0).mp this
    have h2 : 1 / ((k : ℚ) + 1) * δ w < -β w := by
      have e : 1 / ((k : ℚ) + 1) * δ w = δ w / ((k : ℚ) + 1) := by ring
      rw [e, div_lt_iff₀ hkpos]
      linarith [mul_comm (-β w) ((k : ℚ) + 1)]
    have := hαnn w
    linarith
  have hbt : b ∈ rationalCone t0 := (mem_rationalCone_iff t0 b).mpr ⟨fun w => max (β w) 0,
    fun w => le_max_right _ _, by
      rw [hbβ]
      exact Finset.sum_congr rfl fun w hw => by
        show _ = max (β w) 0 • toRatVec w
        rw [max_eq_left (hβnn w hw)]⟩
  have hbs : b ∈ rationalCone s := (mem_rationalCone_iff s b).mpr ⟨fun _ => 1, fun _ => zero_le_one, by
    simp only [one_smul, hb]⟩
  have hbi : b ∈ rationalCone (s ∩ t0) := by
    rw [← hint s hs t0 ht0]
    exact ⟨hbs, hbt⟩
  obtain ⟨γ, -, hγ⟩ := (mem_rationalCone_iff _ b).mp hbi
  have hsub : s ⊆ t0 := by
    intro u hu
    by_contra hut
    have hz : ∑ w ∈ s, ((1 : ℚ) - if w ∈ t0 then γ w else 0) • toRatVec w = 0 := by
      have h1 : ∑ w ∈ s, ((1 : ℚ) - if w ∈ t0 then γ w else 0) • toRatVec w =
          ∑ w ∈ s, toRatVec w - ∑ w ∈ s ∩ t0, γ w • toRatVec w := by
        rw [← Finset.sum_ite_mem, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun w _ => by split_ifs <;> simp [sub_smul]
      rw [h1, ← hb, ← hγ, sub_self]
    have := eq_zero_of_linearIndependent_of_sum_smul_eq_zero (hmem s hs).2.2.1 _ hz u hu
    rw [if_neg hut] at this
    norm_num at this
  have ht0s := hmax t0 ht0 hsub
  refine ⟨δ, ?_⟩
  rw [hdδ, ht0s]

theorem exists_zsmul_mem_span_of_maximal_simplex {r : ℕ} (V : Finset (Fin r → ℤ)) (ℓ : (Fin r → ℤ) →+ ℤ) (c : ℕ)
    (T : Finset (Finset (Fin r → ℤ))) (h : Desingularization.SemistableReduction.KnudsenMumfordWaterman.IsUnimodularTriangulation V ℓ c T)
    (s : Finset (Fin r → ℤ)) (hs : s ∈ T) (hmax : ∀ t ∈ T, s ⊆ t → t = s) :
    ∀ v ∈ V, ∃ a : ℤ, a ≠ 0 ∧ a • v ∈ Submodule.span ℤ (s : Set (Fin r → ℤ)) := by
  intro v hv
  obtain ⟨δ, hδ⟩ := exists_toRatVec_eq_sum_of_maximal_simplex h hs hmax hv
  obtain ⟨N, hN, z, hz⟩ := exists_pos_nat_mul_eq_intCast s δ
  refine ⟨N, by exact_mod_cast hN.ne', ?_⟩
  have heq : (N : ℤ) • v = ∑ u ∈ s, z u • u := by
    apply toRatVec_injective
    rw [toRatVec_zsmul, toRatVec_sum_zsmul, hδ, Finset.smul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [smul_smul, hz u hu, Int.cast_natCast]
  rw [heq]
  exact Submodule.sum_mem _ fun u hu => Submodule.smul_mem _ _
    (Submodule.subset_span (Finset.mem_coe.mpr hu))

end Desingularization.SemistableReduction.RationalConeComplexes

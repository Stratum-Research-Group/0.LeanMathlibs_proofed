import Mathlib
namespace Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.Saturation
section

section

variable {L : Type*} [CommRing L]

def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.saturation {R₀ : Type*} [CommSemiring R₀] [Algebra R₀ L] (R : Subalgebra R₀ L) {g : L} (hg : g ∈ R) :
    Subalgebra R₀ L where
  carrier := {x | ∃ M : ℕ, g ^ M * x ∈ R}
  mul_mem' := by
    rintro x y ⟨M, hM⟩ ⟨N, hN⟩
    refine ⟨M + N, ?_⟩
    have e : g ^ (M + N) * (x * y) = (g ^ M * x) * (g ^ N * y) := by ring
    rw [e]; exact R.mul_mem hM hN
  add_mem' := by
    rintro x y ⟨M, hM⟩ ⟨N, hN⟩
    refine ⟨M + N, ?_⟩
    have e : g ^ (M + N) * (x + y) = g ^ N * (g ^ M * x) + g ^ M * (g ^ N * y) := by ring
    rw [e]
    exact R.add_mem (R.mul_mem (R.pow_mem hg N) hM) (R.mul_mem (R.pow_mem hg M) hN)
  algebraMap_mem' c := ⟨0, by rw [pow_zero, one_mul]; exact R.algebraMap_mem c⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.pow_mul_mem_mono {R₀ : Type*} [CommSemiring R₀] [Algebra R₀ L] {R : Subalgebra R₀ L} {g x : L} (hg : g ∈ R)
    {M N : ℕ} (hMN : M ≤ N) (h : g ^ M * x ∈ R) : g ^ N * x ∈ R := by
  have e : g ^ N * x = g ^ (N - M) * (g ^ M * x) := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hMN]
  rw [e]; exact R.mul_mem (R.pow_mem hg _) h

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.exists_uniform_bound_of_monotone {ι : Type*} [Fintype ι] (P : ι → ℕ → Prop) (hmono : ∀ i M N, M ≤ N → P i M → P i N)
    (h : ∀ i, ∃ M, P i M) : ∃ M, ∀ i, P i M := by
  classical
  choose f hf using h
  exact ⟨Finset.univ.sup f, fun i => hmono i _ _ (Finset.le_sup (Finset.mem_univ i)) (hf i)⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.pow_mul_mem_span_mono {R₀ : Type*} [CommSemiring R₀] [Algebra R₀ L] {R : Subalgebra R₀ L} {g x : L} (hg : g ∈ R)
    {t : Set L} {M N : ℕ} (hMN : M ≤ N) (h : g ^ M * x ∈ Submodule.span R t) : g ^ N * x ∈ Submodule.span R t := by
  have e : g ^ N * x = g ^ (N - M) * (g ^ M * x) := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hMN]
  rw [e]
  exact Submodule.smul_mem _ (⟨_, R.pow_mem hg (N - M)⟩ : R) h

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.exists_pow_mul_mem_span_of_mem_span {R₁ R₂ : Type*} [CommSemiring R₁] [CommSemiring R₂] [Algebra R₁ L] [Algebra R₂ L]
    {R : Subalgebra R₁ L} {R' : Subalgebra R₂ L} {g : L} (hg : g ∈ R) (hR' : ∀ y ∈ R', ∃ M : ℕ, g ^ M * y ∈ R)
    {s t : Set L} (hs : ∀ x ∈ s, ∃ M : ℕ, g ^ M * x ∈ Submodule.span R t) {x : L} (hx : x ∈ Submodule.span R' s) :
    ∃ M : ℕ, g ^ M * x ∈ Submodule.span R t := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact hs y hy
  | zero => exact ⟨0, by rw [mul_zero]; exact Submodule.zero_mem _⟩
  | add a b _ _ ha hb =>
    refine ha.elim fun M hM => hb.elim fun N hN => ⟨M + N, ?_⟩
    rw [mul_add]
    exact Submodule.add_mem _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.pow_mul_mem_span_mono hg (Nat.le_add_right M N) hM)
      (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.pow_mul_mem_span_mono hg (Nat.le_add_left N M) hN)
  | smul a y _ hy =>
    refine hy.elim fun M hM => (hR' a a.2).elim fun N hN => ⟨N + M, ?_⟩
    have e : g ^ (N + M) * (a • y) = (g ^ N * (a : L)) * (g ^ M * y) := by
      rw [Subalgebra.smul_def]; ring
    rw [e]
    exact Submodule.smul_mem _ (⟨_, hN⟩ : R) hM

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.exists_pow_mul_isIntegral {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] [Algebra R₁ L] [Algebra R₂ L]
    {T : Subalgebra R₁ L} {R : Subalgebra R₂ L} {g : L} (hg : g ∈ R) (hT : ∀ y ∈ T, ∃ M : ℕ, g ^ M * y ∈ R)
    {z : L} (hz : IsIntegral T z) : ∃ M : ℕ, IsIntegral R (g ^ M * z) := by
  classical
  obtain ⟨p, hpm, hp⟩ := hz
  set q : Polynomial L := p.map (algebraMap T L) with hq
  have hqm : q.Monic := hpm.map _
  have hcoef : ∀ i, ∃ M : ℕ, g ^ M * q.coeff i ∈ R := fun i => by
    rw [hq, Polynomial.coeff_map]; exact hT _ (p.coeff i).2
  obtain ⟨M, hM⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.exists_uniform_bound_of_monotone (fun i : Fin (q.natDegree + 1) => fun M => g ^ M * q.coeff i ∈ R)
    (fun i M N h hM => _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.pow_mul_mem_mono hg h hM) (fun i => hcoef i)
  set Q := q.scaleRoots (g ^ M) with hQ
  have hQm : Q.Monic := by
    rw [Polynomial.Monic, hQ, Polynomial.leadingCoeff_scaleRoots]; exact hqm
  have hlift : Q ∈ Polynomial.lifts (algebraMap R L) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [hQ, Polynomial.coeff_scaleRoots]
    rcases lt_trichotomy i q.natDegree with hi | hi | hi
    · have hmem : q.coeff i * (g ^ M) ^ (q.natDegree - i) ∈ R := by
        have e : q.coeff i * (g ^ M) ^ (q.natDegree - i) =
            g ^ (M * (q.natDegree - i - 1)) * (g ^ M * q.coeff i) := by
          rw [← pow_mul, ← mul_assoc, ← pow_add]
          have : M * (q.natDegree - i - 1) + M = M * (q.natDegree - i) := by
            have h1 : q.natDegree - i = (q.natDegree - i - 1) + 1 := by omega
            conv_rhs => rw [h1]
            ring
          rw [this, mul_comm]
        rw [e]
        exact R.mul_mem (R.pow_mem hg _) (hM ⟨i, by omega⟩)
      exact ⟨⟨_, hmem⟩, rfl⟩
    · subst hi
      rw [Nat.sub_self, pow_zero, mul_one]
      exact ⟨1, by rw [map_one]; exact hqm.symm⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, zero_mul]
      exact ⟨0, map_zero _⟩
  obtain ⟨Q', hQ'map, -, hQ'm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hQm
  refine ⟨M, Q', hQ'm, ?_⟩
  rw [← Polynomial.eval_map, hQ'map, hQ, ← Polynomial.eval₂_id]
  have h2 := Polynomial.scaleRoots_eval₂_mul (p := q) (RingHom.id L) z (g ^ M)
  rw [RingHom.id_apply] at h2
  rw [h2, Polynomial.eval₂_id, hq, Polynomial.eval_map, hp, mul_zero]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.mem_span_of_partitions_of_unity {R₁ : Type*} [CommSemiring R₁] [Algebra R₁ L] (B : Subalgebra R₁ L) (s : Set L) {x : L}
    {n n' : ℕ} (f b : Fin n → L) (f' b' : Fin n' → L) (hf : ∀ q, f q ∈ B ∧ b q ∈ B) (hsum : ∑ q, b q * f q = 1)
    (hf' : ∀ q, f' q ∈ B ∧ b' q ∈ B) (hsum' : ∑ q, b' q * f' q = 1)
    (h : ∀ q q', ∃ N : ℕ, (f q * f' q') ^ N * x ∈ Submodule.span B s) : x ∈ Submodule.span B s := by
  classical
  have hmem : ∀ p : Fin n × Fin n', f p.1 * f' p.2 ∈ B := fun p => B.mul_mem (hf p.1).1 (hf' p.2).1
  obtain ⟨N, hN⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.exists_uniform_bound_of_monotone
    (fun p : Fin n × Fin n' => fun N => (f p.1 * f' p.2) ^ N * x ∈ Submodule.span B s)
    (fun p M N h hM => _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.pow_mul_mem_span_mono (hmem p) h hM) (fun p => h p.1 p.2)
  let e : Fin n × Fin n' → B := fun p => ⟨_, hmem p⟩
  have htop : Ideal.span (Set.range e) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have h1 : (1 : B) = ∑ p : Fin n × Fin n',
        (⟨b p.1 * b' p.2, B.mul_mem (hf p.1).2 (hf' p.2).2⟩ : B) * e p := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, e, OneMemClass.coe_one]
      rw [Fintype.sum_prod_type]
      have : ∀ q q', b q * b' q' * (f q * f' q') = (b q * f q) * (b' q' * f' q') := fun _ _ => by ring
      simp_rw [this]
      rw [← Finset.sum_mul_sum, hsum, hsum', mul_one]
    rw [h1]
    exact Ideal.sum_mem _ fun p _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨p, rfl⟩)
  have htop' := Ideal.span_pow_eq_top _ htop N
  have key : ∀ y : B, y ∈ Ideal.span ((fun y : B => y ^ N) '' Set.range e) →
      (y : L) * x ∈ Submodule.span B s := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨_, ⟨p, rfl⟩, rfl⟩ := hy
      show ((e p ^ N : B) : L) * x ∈ _
      rw [SubmonoidClass.coe_pow]
      exact hN p
    | zero => rw [ZeroMemClass.coe_zero, zero_mul]; exact Submodule.zero_mem _
    | add a c _ _ ha hc => rw [AddMemClass.coe_add, add_mul]; exact Submodule.add_mem _ ha hc
    | smul a c _ hc =>
      have e2 : ((a • c : B) : L) * x = a • ((c : L) * x) := by
        rw [smul_eq_mul, Subalgebra.coe_mul, mul_assoc]; rfl
      rw [e2]; exact Submodule.smul_mem _ a hc
  have h1 := key 1 (by rw [htop']; trivial)
  rwa [OneMemClass.coe_one, one_mul] at h1

end

end

end Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.Saturation

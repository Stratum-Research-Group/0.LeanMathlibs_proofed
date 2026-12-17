import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.RestrictionToStratumClosure
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncOnChartAfterBlowup
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mul_mem_nonUnitsIn {ξ : Subalgebra k K} {r x : K} (hr : r ∈ ξ) (hx : x ∈ nonUnitsIn ξ) : r * x ∈ nonUnitsIn ξ := by
  obtain ⟨hx1, hx2⟩ := hx
  refine ⟨ξ.mul_mem hr hx1, fun ⟨_, h0, hi⟩ => hx2 ⟨hx1, right_ne_zero_of_mul h0, ?_⟩⟩
  have : x⁻¹ = r * (r * x)⁻¹ := by rw [mul_inv, mul_inv_cancel_left₀ (left_ne_zero_of_mul h0)]
  rw [this]; exact ξ.mul_mem hr hi

theorem zero_mem_nonUnitsIn (ξ : Subalgebra k K) : (0 : K) ∈ nonUnitsIn ξ := ⟨ξ.zero_mem, fun h => h.2.1 rfl⟩

theorem add_mem_nonUnitsIn {ξ : Subalgebra k K} (hξ : IsLocalSubalgebra ξ) {x y : K} (hx : x ∈ nonUnitsIn ξ) (hy : y ∈ nonUnitsIn ξ) :
    x + y ∈ nonUnitsIn ξ := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  refine ⟨ξ.add_mem hx1 hy1, fun ⟨_, h0, hi⟩ => ?_⟩
  rcases hξ (x * (x + y)⁻¹) (ξ.mul_mem hx1 hi) with h | h
  · rw [mul_comm] at h; exact (mul_mem_nonUnitsIn hi ⟨hx1, hx2⟩).2 h
  · have e : 1 - x * (x + y)⁻¹ = (x + y)⁻¹ * y := by field_simp; ring
    rw [e] at h; exact (mul_mem_nonUnitsIn hi ⟨hy1, hy2⟩).2 h

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_inv {R : Subalgebra k K} {a : K} (ha : IsUnitIn R a) : IsUnitIn R a⁻¹ :=
  ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩

theorem isUnitIn_mono {B ξ : Subalgebra k K} (h : B ≤ ξ) {a : K} (ha : IsUnitIn B a) : IsUnitIn ξ a :=
  ⟨h ha.1, ha.2.1, h ha.2.2⟩

theorem isUnitIn_sub_of_mem_nonUnitsIn {B ξ : Subalgebra k K} (hB : IsLocalSubalgebra B) (hBξ : B ≤ ξ) {t p : K} (ht : IsUnitIn B t)
    (hp : p ∈ nonUnitsIn ξ) (hpB : p ∈ B) : IsUnitIn B (t - p) := by
  rcases hB (p * t⁻¹) (B.mul_mem hpB ht.2.2) with h | h
  · rw [mul_comm] at h; exact absurd (isUnitIn_mono hBξ h) (mul_mem_nonUnitsIn (hBξ ht.2.2) hp).2
  · have e : t - p = (1 - p * t⁻¹) * t := by field_simp [ht.2.1]
    rw [e]; exact isUnitIn_mul h ht

theorem mem_closureIdeal_iff {ξ B : Subalgebra k K} (h : B ≤ ξ) {x : K} : x ∈ closureIdeal ξ B ↔ x ∈ B ∧ x ∈ nonUnitsIn ξ :=
  ⟨fun ⟨a, b⟩ => ⟨a, b h⟩, fun ⟨a, b⟩ => ⟨a, fun _ => b⟩⟩

theorem pow_le_one_of_le_one {O : Subalgebra k K} {J : Submodule O K} (hJ : J ≤ 1) (n : ℕ) : J ^ n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact (mul_le_mul' ih hJ).trans (by simp)

theorem mem_of_mem_one {O : Subalgebra k K} {x : K} (h : x ∈ (1 : Submodule O K)) : x ∈ O := by
  obtain ⟨y, rfl⟩ := Submodule.mem_one.1 h; exact y.2

theorem mem_one_of_mem {O : Subalgebra k K} {x : K} (h : x ∈ O) : x ∈ (1 : Submodule O K) :=
  Submodule.mem_one.2 ⟨⟨x, h⟩, rfl⟩

theorem exists_eq_div_pow_of_mem_adjoin {O : Subalgebra k K} {J : Submodule O K} {j : K} (hj : j ∈ J) (hj0 : j ≠ 0) :
    ∀ z ∈ Algebra.adjoin k ((O : Set K) ∪ (fun f => f / j) '' (J : Set K)),
      ∃ n, ∃ g ∈ J ^ n, z = g / j ^ n := by
  intro z hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨f, hf, rfl⟩
    · exact ⟨0, x, by rw [pow_zero]; exact mem_one_of_mem hx, by simp⟩
    · exact ⟨1, f, by simpa using hf, by simp⟩
  | algebraMap r => exact ⟨0, algebraMap k K r, by rw [pow_zero]; exact mem_one_of_mem (O.algebraMap_mem r), by simp⟩
  | add x y _ _ a b =>
    obtain ⟨n, g, hg, rfl⟩ := a
    obtain ⟨m, g', hg', rfl⟩ := b
    refine ⟨n + m, g * j ^ m + g' * j ^ n, add_mem ?_ ?_, ?_⟩
    · rw [pow_add]; exact Submodule.mul_mem_mul hg (Submodule.pow_mem_pow _ hj m)
    · rw [add_comm, pow_add]; exact Submodule.mul_mem_mul hg' (Submodule.pow_mem_pow _ hj n)
    · field_simp; ring
  | mul x y _ _ a b =>
    obtain ⟨n, g, hg, rfl⟩ := a
    obtain ⟨m, g', hg', rfl⟩ := b
    refine ⟨n + m, g * g', ?_, ?_⟩
    · rw [pow_add]; exact Submodule.mul_mem_mul hg hg'
    · rw [pow_add, div_mul_div_comm]

theorem div_pow_mem_adjoin_of_mem_pow {O : Subalgebra k K} {J : Submodule O K} {j : K} :
    ∀ n, ∀ g ∈ J ^ n, g / j ^ n ∈ Algebra.adjoin k ((O : Set K) ∪ (fun f => f / j) '' (J : Set K)) := by
  intro n
  induction n with
  | zero =>
    intro g hg
    simp only [pow_zero, div_one] at hg ⊢
    exact Algebra.subset_adjoin (Or.inl (mem_of_mem_one hg))
  | succ n ih =>
    intro g hg
    rw [pow_succ] at hg
    refine Submodule.mul_induction_on hg (fun m hm f hf => ?_) (fun x y a b => ?_)
    · have e : m * f / j ^ (n + 1) = m / j ^ n * (f / j) := by rw [pow_succ, div_mul_div_comm]
      rw [e]; exact Subalgebra.mul_mem _ (ih m hm) (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩))
    · rw [add_div]; exact add_mem a b

theorem le_of_mem_spec {S ξ' : Subalgebra k K} (h : ξ' ∈ spec S) : S ≤ ξ' := by
  obtain ⟨p, _, rfl⟩ := h; intro x hx; exact Algebra.subset_adjoin (Or.inl hx)

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {p x : K} :
    x ∈ spanIn R {p} ↔ ∃ a ∈ R, x = a * p := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, a.2, by rw [Subalgebra.smul_def, smul_eq_mul]⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, ha⟩, by rw [Subalgebra.smul_def, smul_eq_mul]⟩

theorem mem_radicalIn_singleton_iff {R : Subalgebra k K} {p f : K} :
    f ∈ radicalIn R {p} ↔ f ∈ R ∧ ∃ n : ℕ, ∃ a ∈ R, f ^ n = a * p := by
  unfold radicalIn; simp only [Set.mem_ofPred_eq, mem_spanIn_singleton_iff]

theorem mem_radicalIn_iff_mem_radical {R : Subalgebra k K} {p f : K} (hp : p ∈ R) (hf : f ∈ R) :
    f ∈ radicalIn R {p} ↔ (⟨f, hf⟩ : R) ∈ (Ideal.span {(⟨p, hp⟩ : R)}).radical := by
  rw [mem_radicalIn_singleton_iff, Ideal.mem_radical_iff]
  constructor
  · rintro ⟨_, n, a, ha, h⟩
    refine ⟨n, Ideal.mem_span_singleton'.2 ⟨⟨a, ha⟩, Subtype.ext ?_⟩⟩
    simp [h]
  · rintro ⟨n, h⟩
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 h
    refine ⟨hf, n, a, a.2, ?_⟩
    have := congrArg Subtype.val ha
    simpa using this.symm

theorem add_mem_radicalIn {R : Subalgebra k K} {p f g : K} (hp : p ∈ R) (hf : f ∈ radicalIn R {p}) (hg : g ∈ radicalIn R {p}) :
    f + g ∈ radicalIn R {p} := by
  have hf' := (mem_radicalIn_iff_mem_radical hp hf.1).1 hf
  have hg' := (mem_radicalIn_iff_mem_radical hp hg.1).1 hg
  exact (mem_radicalIn_iff_mem_radical hp (R.add_mem hf.1 hg.1)).2 (Ideal.add_mem _ hf' hg')

theorem mul_mem_radicalIn {R : Subalgebra k K} {p a f : K} (hp : p ∈ R) (ha : a ∈ R) (hf : f ∈ radicalIn R {p}) :
    a * f ∈ radicalIn R {p} := by
  have hf' := (mem_radicalIn_iff_mem_radical hp hf.1).1 hf
  exact (mem_radicalIn_iff_mem_radical hp (R.mul_mem ha hf.1)).2 (Ideal.mul_mem_left _ (⟨a, ha⟩ : R) hf')

theorem mem_radicalIn_of_pow_mem {R : Subalgebra k K} {p f : K} (hf : f ∈ R) {n : ℕ} (h : f ^ n ∈ radicalIn R {p}) :
    f ∈ radicalIn R {p} := by
  obtain ⟨_, m, a, ha, e⟩ := mem_radicalIn_singleton_iff.1 h
  exact mem_radicalIn_singleton_iff.2 ⟨hf, n * m, a, ha, by rw [pow_mul, e]⟩

theorem mem_radicalIn_trans {R : Subalgebra k K} {a b f : K} (ha : a ∈ radicalIn R {b}) (hf : f ∈ radicalIn R {a}) :
    f ∈ radicalIn R {b} := by
  obtain ⟨_, n, c, hc, e⟩ := mem_radicalIn_singleton_iff.1 hf
  obtain ⟨_, m, d, hd, e'⟩ := mem_radicalIn_singleton_iff.1 ha
  refine mem_radicalIn_singleton_iff.2 ⟨hf.1, n * m, c ^ m * d, R.mul_mem (R.pow_mem hc m) hd, ?_⟩
  rw [pow_mul, e, mul_pow, e']; ring

theorem radicalIn_eq_of_mem_of_mem {R : Subalgebra k K} {a b : K} (ha : a ∈ radicalIn R {b}) (hb : b ∈ radicalIn R {a}) :
    radicalIn R {a} = radicalIn R {b} :=
  Set.ext fun _ => ⟨fun h => mem_radicalIn_trans ha h, fun h => mem_radicalIn_trans hb h⟩

theorem radicalIn_mono {R R' : Subalgebra k K} (h : R ≤ R') {p f : K} (hf : f ∈ radicalIn R {p}) : f ∈ radicalIn R' {p} := by
  obtain ⟨hf, n, a, ha, e⟩ := mem_radicalIn_singleton_iff.1 hf
  exact mem_radicalIn_singleton_iff.2 ⟨h hf, n, a, h ha, e⟩

theorem exists_pow_mem_spanIn_of_forall_spec (hB : SubalgebraSpecProperties k) {O : Subalgebra k K} (hO : GlobalPresentations.IsAffineChart O) {φ : K} (hφ : φ ∈ O)
    (hφ0 : φ ≠ 0) {S : Set K} (h : ∀ R ∈ spec O, IsUnitIn R φ → ∃ b ∈ S, IsUnitIn R b) :
    ∃ n : ℕ, φ ^ n ∈ spanIn O S := by
  have hsp := (hB.away_chart hO hφ hφ0).2
  have h1 : (1 : K) ∈ spanIn (localizationAway O φ) S := by
    rw [hB.span_local]
    intro R hR
    rw [hsp] at hR
    obtain ⟨b, hbS, hb⟩ := h R hR.1 hR.2
    have e : (1 : K) = b⁻¹ * b := by rw [inv_mul_cancel₀ hb.2.1]
    rw [e]
    exact (Submodule.span R S).smul_mem (⟨b⁻¹, hb.2.2⟩ : R) (Submodule.subset_span hbS)
  obtain ⟨n, hn⟩ := (hB.span_away hφ hφ0).1 h1
  exact ⟨n, by simpa using hn⟩

theorem le_of_forall_not_isUnitIn (hB : SubalgebraSpecProperties k) {O R ξ : Subalgebra k K} (hR : R ∈ spec O) (hOξ : O ≤ ξ)
    (h : ∀ i ∈ O, ¬ IsUnitIn ξ i → ¬ IsUnitIn R i) : R ≤ ξ := by
  obtain ⟨p, _, hp, hRe, _⟩ := hB.atPrime (le_of_mem_spec hR) hR
  rw [hRe]; unfold localizationAt
  refine Algebra.adjoin_le (Set.union_subset (fun x hx => hOξ hx) ?_)
  rintro x ⟨b, hb, rfl⟩
  have hU : IsUnitIn R b := by by_contra hc; exact hb ((hp b).2 hc)
  by_contra hc
  exact h b b.2 (fun hU' => hc hU'.2.2) hU
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncOnChartAfterBlowup

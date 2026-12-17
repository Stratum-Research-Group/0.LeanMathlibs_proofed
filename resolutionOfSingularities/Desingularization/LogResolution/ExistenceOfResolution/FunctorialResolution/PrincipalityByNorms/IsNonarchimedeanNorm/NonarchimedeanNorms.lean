import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.IsNonarchimedeanNorm.NonarchimedeanNorms
open scoped NNReal

section

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.IsNonarchimedeanNorm {R : Type*} [CommRing R] (φ : R → ℝ≥0) : Prop where
  map_mul : ∀ x y, φ (x * y) = φ x * φ y
  map_add_le_max : ∀ x y, φ (x + y) ≤ max (φ x) (φ y)
  map_one : φ 1 = 1
  map_zero : φ 0 = 0
  le_one : ∀ x, φ x ≤ 1

section
variable {R : Type*} [CommRing R] {φ : R → ℝ≥0}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.IsNonarchimedeanNorm.map_pow (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.IsNonarchimedeanNorm φ) (x : R) (n : ℕ) : φ (x ^ n) = φ x ^ n := by
  induction n with
  | zero => simp [h.map_one]
  | succ n ih => rw [pow_succ, h.map_mul, ih, pow_succ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.IsNonarchimedeanNorm.map_prod (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.IsNonarchimedeanNorm φ) {ι : Type*} (s : Finset ι) (f : ι → R) : φ (∏ i ∈ s, f i) = ∏ i ∈ s, φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.map_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, h.map_mul, ih]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.IsNonarchimedeanNorm.le_of_mem_span (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.IsNonarchimedeanNorm φ) {S : Set R} {B : ℝ≥0} (hS : ∀ s ∈ S, φ s ≤ B) :
    ∀ x ∈ Ideal.span S, φ x ≤ B := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => simp [h.map_zero]
  | add x y _ _ hx hy => exact (h.map_add_le_max x y).trans (max_le hx hy)
  | smul r x _ hx =>
    rw [smul_eq_mul, h.map_mul]
    exact (mul_le_mul' (h.le_one r) hx).trans (by simp)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.IsNonarchimedeanNorm.le_pow_of_mem_span_pow (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.IsNonarchimedeanNorm φ) {S : Set R} {B : ℝ≥0} (hS : ∀ s ∈ S, φ s ≤ B) :
    ∀ (D : ℕ), ∀ x ∈ Ideal.span S ^ D, φ x ≤ B ^ D := by
  intro D
  induction D with
  | zero =>
    intro x _
    simpa using h.le_one x
  | succ D ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro x hx y hy
      rw [h.map_mul, pow_succ]
      exact mul_le_mul' (ih x hx) (h.le_of_mem_span hS y hy)
    · intro x y hx hy
      exact (h.map_add_le_max x y).trans (max_le hx hy)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.IsNonarchimedeanNorm.map_eq_one_of_isUnit (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.IsNonarchimedeanNorm φ) {u : R} (hu : IsUnit u) : φ u = 1 := by
  obtain ⟨v, rfl⟩ := hu
  have h1 : φ (v : R) * φ ((v⁻¹ : Rˣ) : R) = 1 := by rw [← h.map_mul]; simp [h.map_one]
  have a1 := h.le_one (v : R)
  have a2 := h.le_one ((v⁻¹ : Rˣ) : R)
  by_contra hne
  have hlt : φ (v : R) < 1 := lt_of_le_of_ne a1 hne
  have : φ (v : R) * φ ((v⁻¹ : Rˣ) : R) < 1 := by
    calc φ (v : R) * φ ((v⁻¹ : Rˣ) : R) ≤ φ (v : R) * 1 := mul_le_mul' le_rfl a2
      _ < 1 := by simpa using hlt
  exact absurd h1 (ne_of_lt this)

end

section
variable {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] {φ : R → ℝ≥0}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.exists_pow_dvd_norm_eq_of_ne_zero (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.IsNonarchimedeanNorm φ) {a : R} (ha : Prime a) (hφ : ∀ x, φ x = 1 ↔ ¬ a ∣ x) {x : R} (hx : x ≠ 0) :
    ∃ m, a ^ m ∣ x ∧ φ x = φ a ^ m := by
  classical
  have hfin : FiniteMultiplicity a x := FiniteMultiplicity.of_not_isUnit ha.not_isUnit hx
  let m := Nat.find hfin
  have hm : ¬ a ^ (m + 1) ∣ x := Nat.find_spec hfin
  have hdvd : a ^ m ∣ x := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0]; simp
    · obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      have hlt : m' < m := by omega
      have := Nat.find_min hfin hlt
      rw [not_not] at this
      rw [hm']; exact this
  obtain ⟨t, htx⟩ := hdvd
  refine ⟨m, ⟨t, htx⟩, ?_⟩
  have ht : ¬ a ∣ t := by
    rintro ⟨t', rfl⟩
    exact hm ⟨t', by rw [htx]; ring⟩
  rw [htx, h.map_mul, h.map_pow, (hφ t).2 ht, mul_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.exists_pow_dvd_of_norm_lub (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.IsNonarchimedeanNorm φ) {a : R} (ha : Prime a) (hφ : ∀ x, φ x = 1 ↔ ¬ a ∣ x) (hla : φ a ≠ 0)
    {T : Set R} {M : ℝ≥0} (hM : IsLUB (φ '' T) M) {D N e : ℕ} (hD : 0 < D) (hN : 0 < N)
    (hMe : M ^ (D * N) = φ a ^ e) : ∃ c, e = c * N ∧ ∀ x ∈ Ideal.span T ^ D, a ^ c ∣ x := by
  classical
  set l := φ a with hl
  have hl1 : l < 1 := lt_of_le_of_ne (h.le_one a) (fun h1 => ((hφ a).1 h1) dvd_rfl)
  have hl0 : 0 < l := pos_iff_ne_zero.mpr hla
  have hM0 : M ≠ 0 := by
    rintro rfl
    rw [zero_pow (by positivity)] at hMe
    exact (pow_ne_zero e hla) hMe.symm
  have hex : ∃ m, ∃ t ∈ T, t ≠ 0 ∧ φ t = l ^ m := by
    by_contra hno
    push Not at hno
    apply hM0
    refine le_antisymm (hM.2 ?_) bot_le
    rintro _ ⟨t, ht, rfl⟩
    by_cases ht0 : t = 0
    · rw [ht0, h.map_zero]
    · obtain ⟨m, -, hm⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.exists_pow_dvd_norm_eq_of_ne_zero h ha hφ ht0
      exact absurd hm (hno m t ht ht0)
  let k := Nat.find hex
  obtain ⟨t0, ht0T, ht00, ht0⟩ := Nat.find_spec hex
  have hub : ∀ t ∈ T, φ t ≤ l ^ k := by
    intro t ht
    by_cases htz : t = 0
    · rw [htz, h.map_zero]; exact zero_le
    · obtain ⟨m, -, hm⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.exists_pow_dvd_norm_eq_of_ne_zero h ha hφ htz
      rw [hm]
      exact pow_le_pow_of_le_one zero_le hl1.le (Nat.find_min' hex ⟨t, ht, htz, hm⟩)
  have hMk : M = l ^ k := le_antisymm (hM.2 (by rintro _ ⟨t, ht, rfl⟩; exact hub t ht))
    (hM.1 ⟨t0, ht0T, ht0⟩)
  have hinj : StrictAnti (fun n : ℕ => l ^ n) := pow_right_strictAnti₀ hl0 hl1
  have he : e = k * D * N := by
    rw [hMk, ← pow_mul] at hMe
    have := hinj.injective hMe
    rw [← this]; ring
  refine ⟨k * D, by rw [he], ?_⟩
  intro x hx
  have hxle : φ x ≤ l ^ (k * D) := by
    rw [pow_mul, ← hMk]
    exact h.le_pow_of_mem_span_pow (fun t ht => hM.1 ⟨t, ht, rfl⟩) D x hx
  by_cases hx0 : x = 0
  · rw [hx0]; exact dvd_zero _
  obtain ⟨m, hm, hφx⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.exists_pow_dvd_norm_eq_of_ne_zero h ha hφ hx0
  rw [hφx] at hxle
  have : k * D ≤ m := (pow_le_pow_iff_right_of_lt_one₀ hl0 hl1).1 hxle
  exact (pow_dvd_pow a this).trans hm

omit [IsNoetherianRing R] in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.prod_pow_dvd_of_pow_dvd {r : ℕ} {a : Fin r → R} (ha : ∀ i, Prime (a i)) (hne : ∀ i k, i ≠ k → ¬ a i ∣ a k)
    (c : Fin r → ℕ) {x : R} (hx : ∀ i, a i ^ c i ∣ x) : ∀ s : Finset (Fin r), ∏ i ∈ s, a i ^ c i ∣ x := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.prod_insert his]
    obtain ⟨y, hy⟩ := ih
    have hnd : ¬ a i ∣ ∏ k ∈ s, a k ^ c k := by
      intro hd
      obtain ⟨k, hk, hdk⟩ := ((ha i).dvd_finsetProd_iff _).1 hd
      have := (ha i).dvd_of_dvd_pow hdk
      exact hne i k (fun h => his (h ▸ hk)) this
    have h2 : a i ^ c i ∣ (∏ k ∈ s, a k ^ c k) * y := hy ▸ hx i
    obtain ⟨z, hz⟩ := (ha i).pow_dvd_of_dvd_mul_left (c i) hnd h2
    exact ⟨z, by rw [hy, hz]; ring⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.exists_span_pow_eq_span_of_norms {r : ℕ} (a : Fin r → R) (ha : ∀ i, Prime (a i)) (hne : ∀ i k, i ≠ k → ¬ a i ∣ a k)
    (T : Set R) (D N : ℕ) (hD : 0 < D) (hN : 0 < N) (e : Fin r → ℕ)
    (hi : ∀ i, ∃ (φ : R → ℝ≥0) (M : ℝ≥0), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.IsNonarchimedeanNorm φ ∧ (∀ x, φ x = 1 ↔ ¬ a i ∣ x) ∧ φ (a i) ≠ 0 ∧
      IsLUB (φ '' T) M ∧ M ^ (D * N) = ∏ k, φ (a k) ^ e k)
    (h0 : ∃ (φ : R → ℝ≥0) (M : ℝ≥0), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.IsNonarchimedeanNorm φ ∧ (∀ x, φ x = 1 → IsUnit x) ∧ (∀ k, φ (a k) ≠ 0) ∧
      IsLUB (φ '' T) M ∧ M ^ (D * N) = ∏ k, φ (a k) ^ e k) :
    ∃ g : R, g ≠ 0 ∧ Ideal.span T ^ D = Ideal.span {g} := by
  classical
  have hc : ∀ i, ∃ c, e i = c * N ∧ ∀ x ∈ Ideal.span T ^ D, a i ^ c ∣ x := by
    intro i
    obtain ⟨φ, M, h, hφ, hla, hM, hMe⟩ := hi i
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.exists_pow_dvd_of_norm_lub h (ha i) hφ hla hM hD hN ?_
    rw [hMe, Finset.prod_eq_single i]
    · intro k _ hk
      rw [(hφ (a k)).2 (hne i k (Ne.symm hk)), one_pow]
    · simp
  choose c hce hcd using hc
  set g := ∏ i, a i ^ c i with hg
  have hdiv : ∀ x ∈ Ideal.span T ^ D, g ∣ x := fun x hx =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.prod_pow_dvd_of_pow_dvd ha hne c (fun i => hcd i x hx) Finset.univ
  have hg0 : g ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (ha i).ne_zero)
  have hle : Ideal.span T ^ D ≤ Ideal.span {g} := fun x hx => Ideal.mem_span_singleton.mpr (hdiv x hx)
  obtain ⟨φ, M, h, hunit, hak, hM, hMe⟩ := h0
  have hφg : φ g = ∏ i, φ (a i) ^ c i := by rw [hg, h.map_prod]; simp only [h.map_pow]
  have hφg0 : φ g ≠ 0 := by
    rw [hφg]; exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hak i))
  have hMg : M ^ D = φ g := by
    have h1 : (M ^ D) ^ N = (φ g) ^ N := by
      rw [← pow_mul, hMe, hφg, ← Finset.prod_pow]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [← pow_mul, hce i]
    exact le_antisymm ((pow_le_pow_iff_left₀ zero_le zero_le hN.ne').1 h1.le)
      ((pow_le_pow_iff_left₀ zero_le zero_le hN.ne').1 h1.ge)
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (Ideal.span T ^ D) : (Ideal.span T ^ D).FG)
  have hsI : ∀ y ∈ s, y ∈ Ideal.span T ^ D := fun y hy => hs ▸ Ideal.subset_span hy
  have hMT : ∀ t ∈ T, φ t ≤ M := fun t ht => hM.1 ⟨t, ht, rfl⟩
  have hex : ∃ y ∈ s, φ y = M ^ D := by
    by_contra hno
    push Not at hno
    have hlt : ∀ y ∈ s, φ y < M ^ D := fun y hy =>
      lt_of_le_of_ne (h.le_pow_of_mem_span_pow hMT D y (hsI y hy)) (hno y hy)
    have hpos : (⊥ : ℝ≥0) < M ^ D := by rw [hMg]; exact pos_iff_ne_zero.mpr hφg0
    have hμ : s.sup φ < M ^ D := (Finset.sup_lt_iff hpos).2 hlt
    set μ := s.sup φ
    have hbound : ∀ x ∈ Ideal.span T ^ D, φ x ≤ μ := by
      rw [← hs]
      exact h.le_of_mem_span (fun y hy => Finset.le_sup (f := φ) hy)
    set ν : ℝ≥0 := μ ^ ((D : ℝ)⁻¹) with hν
    have hνD : ν ^ D = μ := NNReal.rpow_inv_natCast_pow μ hD.ne'
    have htν : ∀ t ∈ T, φ t ≤ ν := by
      intro t ht
      have h1 : φ t ^ D ≤ ν ^ D := by
        rw [hνD, ← h.map_pow]
        exact hbound _ (Ideal.pow_mem_pow (Ideal.subset_span ht) D)
      exact (pow_le_pow_iff_left₀ zero_le zero_le hD.ne').1 h1
    have hMν : M ≤ ν := hM.2 (by rintro _ ⟨t, ht, rfl⟩; exact htν t ht)
    have : M ^ D ≤ μ := hνD ▸ pow_le_pow_left₀ zero_le hMν D
    exact absurd hμ (not_lt.mpr this)
  obtain ⟨y, hys, hφy⟩ := hex
  obtain ⟨t, rfl⟩ := hdiv y (hsI y hys)
  have ht1 : φ t = 1 := by
    rw [h.map_mul, hMg] at hφy
    exact (mul_right_eq_self₀.1 hφy).resolve_right hφg0
  obtain ⟨u, hu⟩ := hunit t ht1
  have hgI : g ∈ Ideal.span T ^ D := by
    have := Ideal.mul_mem_right ((u⁻¹ : Rˣ) : R) _ (hsI _ hys)
    rwa [← hu, mul_assoc, Units.mul_inv, mul_one] at this
  exact ⟨g, hg0, le_antisymm hle ((Ideal.span_singleton_le_iff_mem _).2 hgI)⟩

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.IsNonarchimedeanNorm.NonarchimedeanNorms

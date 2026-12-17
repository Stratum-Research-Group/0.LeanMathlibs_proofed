import Mathlib

open DirectSum

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjEmbedding

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

theorem exists_mem_zero_sub_mem_span (s : Finset A) (hs : Algebra.adjoin (𝒜 0) (s : Set A) = ⊤) (a : A) :
    ∃ c ∈ 𝒜 0, a - c ∈ Ideal.span (s : Set A) := by
  have ha : a ∈ Algebra.adjoin (𝒜 0) (s : Set A) := hs ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact ⟨0, zero_mem _, by simpa using Ideal.subset_span hx⟩
  | algebraMap r => exact ⟨r, r.2, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, hxc⟩ := hx
    obtain ⟨c', hc', hyc⟩ := hy
    exact ⟨c + c', add_mem hc hc', by convert add_mem hxc hyc using 1; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨c, hc, hxc⟩ := hx
    obtain ⟨c', hc', hyc⟩ := hy
    refine ⟨c * c', by simpa using SetLike.mul_mem_graded hc hc', ?_⟩
    have : x * y - c * c' = (x - c) * y + c * (y - c') := by ring
    rw [this]
    exact add_mem (Ideal.mul_mem_right _ _ hxc) (Ideal.mul_mem_left _ _ hyc)

variable {𝒜}

theorem exists_eq_sum_mul_generators (s : Finset A) (hs : Algebra.adjoin (𝒜 0) (s : Set A) = ⊤) (e : A → ℕ)
    (he : ∀ x ∈ s, x ∈ 𝒜 (e x)) {k : ℕ} (hk : 1 ≤ k) {a : A} (ha : a ∈ 𝒜 k) :
    ∃ c : A → A, (∀ x ∈ s, c x ∈ 𝒜 (k - e x)) ∧
      a = ∑ x ∈ s.filter (fun x => e x ≤ k), c x * x := by
  classical
  obtain ⟨c, hc, hac⟩ := exists_mem_zero_sub_mem_span 𝒜 s hs a
  obtain ⟨b, -, hb⟩ := Submodule.mem_span_finset.mp hac
  simp only [smul_eq_mul] at hb
  refine ⟨fun x => (decompose 𝒜 (b x) (k - e x) : A), fun x _ => SetLike.coe_mem _, ?_⟩
  have h1 : (decompose 𝒜 (a - c) k : A) = a := by
    rw [decompose_sub, DFinsupp.sub_apply, Submodule.coe_sub, decompose_of_mem_same 𝒜 ha,
      decompose_of_mem_ne 𝒜 hc (by omega), sub_zero]
  rw [← h1, ← hb, decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [coe_decompose_mul_of_right_mem 𝒜 k (he x hx)]

theorem fg_of_adjoin_eq_top [IsNoetherianRing R] (s : Finset A) (hs : Algebra.adjoin (𝒜 0) (s : Set A) = ⊤)
    (e : A → ℕ) (he : ∀ x ∈ s, x ∈ 𝒜 (e x)) (hepos : ∀ x ∈ s, 1 ≤ e x) (h0 : (𝒜 0).FG) (k : ℕ) :
    (𝒜 k).FG := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact h0
    refine Submodule.FG.of_le (Submodule.fg_biSup (s.filter (fun x => e x ≤ k))
      (fun x => (𝒜 (k - e x)).map (LinearMap.mulRight R x)) fun x hx => (ih _ ?_).map _) ?_
    · have := hepos x (Finset.mem_filter.mp hx).1
      omega
    · intro a ha
      obtain ⟨c, hc, rfl⟩ := exists_eq_sum_mul_generators s hs e he hk ha
      refine Submodule.sum_mem _ fun x hx => ?_
      exact Submodule.mem_iSup_of_mem x (Submodule.mem_iSup_of_mem hx
        ⟨c x, hc x (Finset.mem_filter.mp hx).1, rfl⟩)

theorem mem_span_pow_of_mul_le (s : Finset A) (hs : Algebra.adjoin (𝒜 0) (s : Set A) = ⊤)
    (e : A → ℕ) (he : ∀ x ∈ s, x ∈ 𝒜 (e x)) (E : ℕ) (hE : ∀ x ∈ s, e x ≤ E) (hE1 : 1 ≤ E) :
    ∀ m k, m * E ≤ k → ∀ a ∈ 𝒜 k, a ∈ Ideal.span (s : Set A) ^ m := by
  intro m
  induction m with
  | zero => intro k _ a _; simp
  | succ m ih =>
    intro k hk a ha
    obtain ⟨t, ht⟩ : ∃ t, t = m * E := ⟨_, rfl⟩
    rw [Nat.succ_mul, ← ht] at hk
    obtain ⟨c, hc, rfl⟩ := exists_eq_sum_mul_generators s hs e he (by omega) ha
    refine Ideal.sum_mem _ fun x hx => ?_
    have hx' := (Finset.mem_filter.mp hx).1
    rw [pow_succ]
    refine Ideal.mul_mem_mul (ih _ ?_ _ (hc x hx')) (Ideal.subset_span hx')
    have := hE x hx'
    omega

theorem mul_le_add (i j : ℕ) : 𝒜 i * 𝒜 j ≤ 𝒜 (i + j) :=
  Submodule.mul_le.mpr fun _ ha _ hb => SetLike.mul_mem_graded ha hb

theorem exists_le_mul_sub_of_le [IsNoetherianRing R] (s : Finset A) (hs : Algebra.adjoin (𝒜 0) (s : Set A) = ⊤)
    (e : A → ℕ) (he : ∀ x ∈ s, x ∈ 𝒜 (e x)) (hepos : ∀ x ∈ s, 1 ≤ e x) :
    ∃ L, 1 ≤ L ∧ ∃ K, L ≤ K ∧ ∀ k, K ≤ k → 𝒜 k ≤ 𝒜 L * 𝒜 (k - L) := by
  classical
  set L := ∏ x ∈ s, e x with hLdef
  have hL : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun x hx => by
    have := hepos x hx; omega)
  have hdvd : ∀ x ∈ s, e x ∣ L := fun x hx => Finset.dvd_prod_of_mem e hx
  let y : A → A := fun x => x ^ (L / e x)
  have hy : ∀ x ∈ s, y x ∈ 𝒜 L := fun x hx => by
    have := SetLike.pow_mem_graded (L / e x) (he x hx)
    rwa [smul_eq_mul, Nat.div_mul_cancel (hdvd x hx)] at this
  set J := Ideal.span ((s.image y : Finset A) : Set A)
  have hSpanLeRadical : Ideal.span (s : Set A) ≤ J.radical := by
    rw [Ideal.span_le]
    intro x hx
    exact ⟨L / e x, Ideal.subset_span (by simp only [Finset.coe_image]; exact ⟨x, hx, rfl⟩)⟩
  obtain ⟨M, hM⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hSpanLeRadical ⟨s, rfl⟩
  set E := max 1 (s.sup e)
  have hE : ∀ x ∈ s, e x ≤ E := fun x hx => (Finset.le_sup hx).trans (le_max_right _ _)
  refine ⟨L, hL, max (M * E) L, le_max_right _ _, fun k hk a ha => ?_⟩
  have haJ : a ∈ J := hM (mem_span_pow_of_mul_le s hs e he E hE (le_max_left _ _) M k
    ((le_max_left _ _).trans hk) a ha)
  obtain ⟨b, -, hb⟩ := Submodule.mem_span_finset.mp haJ
  simp only [smul_eq_mul] at hb
  have hkL : L ≤ k := (le_max_right _ _).trans hk
  have h1 : a = ∑ z ∈ s.image y, (decompose 𝒜 (b z) (k - L) : A) * z := by
    conv_lhs => rw [← decompose_of_mem_same 𝒜 ha, ← hb]
    rw [decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    rw [coe_decompose_mul_of_right_mem_of_le 𝒜 (hy x hx) hkL]
  rw [h1]
  refine Submodule.sum_mem _ fun z hz => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
  rw [mul_comm (𝒜 L)]
  exact Submodule.mul_mem_mul (SetLike.coe_mem _) (hy x hx)

theorem exists_mul_le_pow [IsNoetherianRing R] (s : Finset A)
    (hs : Algebra.adjoin (𝒜 0) (s : Set A) = ⊤)
    (e : A → ℕ) (he : ∀ x ∈ s, x ∈ 𝒜 (e x)) (hepos : ∀ x ∈ s, 1 ≤ e x) :
    ∃ d, 1 ≤ d ∧ ∀ n, 1 ≤ n → 𝒜 (n * d) ≤ 𝒜 d ^ n := by
  obtain ⟨L, hL, K, hLK, hK⟩ := exists_le_mul_sub_of_le s hs e he hepos
  have peel : ∀ j k, K + j * L ≤ k → 𝒜 k ≤ 𝒜 ((j + 1) * L) * 𝒜 (k - (j + 1) * L) := by
    intro j
    induction j with
    | zero => intro k hk; simpa using hK k (by simpa using hk)
    | succ j ih =>
      intro k hk
      have h1 := hK k (by nlinarith)
      have h2 := ih (k - L) (by
        have : (j + 1) * L = j * L + L := by ring
        omega)
      refine h1.trans ((mul_le_mul' le_rfl h2).trans ?_)
      rw [← mul_assoc]
      refine (mul_le_mul' (mul_le_add L ((j + 1) * L)) le_rfl).trans (le_of_eq ?_)
      congr 2
      · ring
      · have : (j + 1 + 1) * L = L + (j + 1) * L := by ring
        rw [this, Nat.sub_sub]
  refine ⟨(K + 1) * L, by nlinarith, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h := peel K ((n + 1) * ((K + 1) * L)) (by
      have h1 : 2 * ((K + 1) * L) ≤ (n + 1) * ((K + 1) * L) := Nat.mul_le_mul_right _ (by omega)
      have h2 : K ≤ K * L := Nat.le_mul_of_pos_right K hL
      nlinarith [h1, h2])
    have : (n + 1) * ((K + 1) * L) - (K + 1) * L = n * ((K + 1) * L) := by
      rw [Nat.succ_mul, Nat.add_sub_cancel]
    rw [this] at h
    rw [pow_succ']
    exact h.trans (mul_le_mul' le_rfl ih)

theorem exists_fin_span_range_eq (M : Submodule R A) (hM : M.FG) :
    ∃ (N : ℕ) (g : Fin (N + 1) → A), Submodule.span R (Set.range g) = M := by
  obtain ⟨n, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hM
  exact ⟨n, Fin.cons 0 s, by rw [Fin.range_cons, Submodule.span_insert_zero, hs]⟩

attribute [local instance] MvPolynomial.gradedAlgebra

theorem aeval_mem_mul_of_isHomogeneous {N d : ℕ} (g : Fin (N + 1) → A) (hg : ∀ i, g i ∈ 𝒜 d) {n : ℕ}
    {p : MvPolynomial (Fin (N + 1)) R} (hp : p.IsHomogeneous n) :
    MvPolynomial.aeval g p ∈ 𝒜 (n * d) := by
  classical
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [MvPolynomial.aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have hmn := hp (MvPolynomial.mem_support_iff.mp hm)
  have := SetLike.prod_pow_mem_graded (A := 𝒜) (F := m.support) (i := fun _ => d) (g := g)
    (n := m) (hF := fun i _ => hg i)
  rw [Finsupp.prod]
  convert this using 2
  subst hmn
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, smul_eq_mul]

theorem le_map_aeval_homogeneousSubmodule {N d : ℕ} (g : Fin (N + 1) → A)
    (hspan : Submodule.span R (Set.range g) = 𝒜 d) (hV : ∀ n, 1 ≤ n → 𝒜 (n * d) ≤ 𝒜 d ^ n)
    {n : ℕ} (hn : 1 ≤ n) :
    𝒜 (n * d) ≤ (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R n).map
      (MvPolynomial.aeval g).toLinearMap := by
  refine (hV n hn).trans ?_
  clear hV
  induction n, hn using Nat.le_induction with
  | base =>
    rw [pow_one, ← hspan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨MvPolynomial.X i, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
      (MvPolynomial.isHomogeneous_X R i), by simp⟩
  | succ n hn ih =>
    rw [pow_succ']
    refine (mul_le_mul' (b := (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R 1).map
        (MvPolynomial.aeval g).toLinearMap) ?_ ih).trans ?_
    · rw [← hspan, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨MvPolynomial.X i, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
        (MvPolynomial.isHomogeneous_X R i), by simp⟩
    · rw [Submodule.mul_le]
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      refine ⟨p * q, ?_, by simp⟩
      simp only [SetLike.mem_coe, MvPolynomial.mem_homogeneousSubmodule] at hp hq ⊢
      simpa [add_comm] using hp.mul hq

theorem exists_le_map_aeval_homogeneousSubmodule [IsNoetherianRing R] (hA : Algebra.FiniteType R A)
    (h0 : Module.Finite R (𝒜 0)) :
    ∃ (d N : ℕ) (g : Fin (N + 1) → A), 1 ≤ d ∧ (∀ i, g i ∈ 𝒜 d) ∧
      ∀ n, 1 ≤ n → 𝒜 (n * d) ≤ (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R n).map
        (MvPolynomial.aeval g).toLinearMap := by
  classical
  have : IsScalarTower R (𝒜 0) A := .of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType (𝒜 0) A := Algebra.FiniteType.of_restrictScalars_finiteType R _ _
  obtain ⟨s, hs, hse⟩ := GradedAlgebra.exists_finset_adjoin_eq_top_and_homogeneous_ne_zero 𝒜
  choose! e hepos he using hse
  have hepos' : ∀ x ∈ s, 1 ≤ e x := fun x hx => Nat.one_le_iff_ne_zero.mpr (hepos x hx)
  obtain ⟨d, hd, hV⟩ := exists_mul_le_pow s hs e he hepos'
  have hfg := fg_of_adjoin_eq_top s hs e he hepos' (Module.Finite.iff_fg.mp h0) d
  obtain ⟨N, g, hspan⟩ := exists_fin_span_range_eq _ hfg
  have hg : ∀ i, g i ∈ 𝒜 d := fun i => hspan ▸ Submodule.subset_span ⟨i, rfl⟩
  exact ⟨d, N, g, hd, hg, fun n hn => le_map_aeval_homogeneousSubmodule g hspan hV hn⟩

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjEmbedding

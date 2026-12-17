import LargeCharacteristic.Stage.PhaseOneCentreIdeals
import LargeCharacteristic.Excellent.Stage.PhaseOneSigma

noncomputable section

universe u

open scoped ENNReal

namespace LargeCharacteristic.Excellent

variable {k : Type u} [Field k] {d : ℕ} (I : ExcStageInvariant k d)
variable {R : Type u} [CommRing R] [Algebra k R] {r : ℕ} (st : AffineStage R r)

theorem phaseOneSigma_ideal_le_centre (O : Type u) [CommRing O] [Algebra k O] (hE : ExcLocal k d O)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    I.ideal O a ≤ I.centre O ∧ I.centre O ≤ (I.ideal O a).radical := by
  let _ := hE.isLocalRing
  obtain ⟨m, e, f, x, Y, u, w, hw, -, -, -, hid, hcen, -⟩ := I.lift O hE
  rw [hid a ha ha', hcen]
  constructor
  · refine sup_le (Ideal.span_mono Set.subset_union_left) ?_
    unfold weightedMonomialIdeal
    refine Ideal.span_le.2 ?_
    rintro g ⟨b, hb, rfl⟩
    obtain ⟨j, hj⟩ : ∃ j, b j ≠ 0 := by
      by_contra hc
      push Not at hc
      have : ∑ j, (b j : ℝ) * (w j : ℝ) = 0 := by simp [hc]
      linarith
    have hY : Y j ∈ Ideal.span (Set.range x ∪ Set.range Y) := Ideal.subset_span (Or.inr ⟨j, rfl⟩)
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hY _ (Nat.pos_of_ne_zero hj))
  · rw [Ideal.span_le]
    rintro g (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact Ideal.le_radical (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))
    · have hwj : (0 : ℝ) < (w j : ℝ) := by exact_mod_cast (hw j).1
      refine ⟨⌈a / (w j : ℝ)⌉₊, Ideal.mem_sup_right (Ideal.subset_span
        ⟨Finsupp.single j ⌈a / (w j : ℝ)⌉₊, ?_, ?_⟩)⟩
      · rw [Finset.sum_eq_single j (fun i _ hi => by simp [Ne.symm hi])
          (by simp)]
        simp only [Finsupp.single_eq_same]
        have := Nat.le_ceil (a / (w j : ℝ))
        rwa [div_le_iff₀ hwj] at this
      · rw [Finset.prod_eq_single j (fun i _ hi => by simp [Ne.symm hi])
          (by simp)]
        simp

theorem phaseOneSigma_mem_of_map_ideal (O : Type u) [CommRing O] [Algebra k O] (hE : ExcLocal k d O)
    (p : Ideal O) [p.IsPrime] (hp : I.centre O ≤ p) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (z : O)
    (hz : algebraMap O (Localization.AtPrime p) z ∈
      (I.ideal O a).map (algebraMap O (Localization.AtPrime p))) : z ∈ I.ideal O a := by
  obtain ⟨⟨x, s⟩, hxs⟩ := (IsLocalization.mem_map_algebraMap_iff p.primeCompl
    (Localization.AtPrime p)).1 hz
  simp only at hxs
  rw [← map_mul] at hxs
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists p.primeCompl (Localization.AtPrime p)).1 hxs
  have hmem : ((c : O) * (s : O)) * z ∈ I.ideal O a := by
    rw [show ((c : O) * (s : O)) * z = (c : O) * (z * (s : O)) by ring, hc]
    exact Ideal.mul_mem_left _ _ x.2
  refine I.ideal_primary O hE a ha ha' _ _ ?_ hmem
  intro hcs
  exact (p.primeCompl.mul_mem c.2 s.2) (hp hcs)

private theorem phaseOneSigma_comap_ideal_aux (q : Ideal st.algebra) [q.IsPrime]
    (p : Ideal (Localization.AtPrime q)) [p.IsPrime] (y : Ideal st.algebra) [y.IsPrime]
    (hpy : p.comap (algebraMap st.algebra (Localization.AtPrime q)) = y)
    (hEy : ExcLocal k d (Localization.AtPrime y)) (hEq : ExcLocal k d (Localization.AtPrime q))
    (hP : I.centre (Localization.AtPrime q) ≤ p) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hdel : I.ideal (Localization.AtPrime p) a =
      (I.ideal (Localization.AtPrime q) a).map
        (algebraMap (Localization.AtPrime q) (Localization.AtPrime p))) :
    (I.ideal (Localization.AtPrime y) a).comap (algebraMap st.algebra (Localization.AtPrime y)) =
      (I.ideal (Localization.AtPrime q) a).comap (algebraMap st.algebra (Localization.AtPrime q)) := by
  subst hpy
  let e0 := IsLocalization.localizationLocalizationAtPrimeIsoLocalization q.primeCompl p
  let e := e0.restrictScalars k
  obtain ⟨-, -, h3, -⟩ := I.map_algEquiv _ _ e hEy
  have he := h3 a ha ha'
  have hcomm : ∀ x : st.algebra, e (algebraMap st.algebra _ x) =
      algebraMap (Localization.AtPrime q) (Localization.AtPrime p)
        (algebraMap st.algebra (Localization.AtPrime q) x) := by
    intro x
    exact (e0.commutes x).trans rfl
  ext x
  simp only [Ideal.mem_comap]
  constructor
  · intro hx
    have h1 : e (algebraMap st.algebra _ x) ∈ I.ideal (Localization.AtPrime p) a := by
      rw [he]; exact Ideal.mem_map_of_mem _ hx
    rw [hcomm, hdel] at h1
    exact phaseOneSigma_mem_of_map_ideal I _ hEq p hP ha ha' _ h1
  · intro hx
    have h1 : algebraMap (Localization.AtPrime q) (Localization.AtPrime p)
        (algebraMap st.algebra (Localization.AtPrime q) x) ∈ I.ideal (Localization.AtPrime p) a := by
      rw [hdel]; exact Ideal.mem_map_of_mem _ hx
    rw [← hcomm, he] at h1
    have h2 : algebraMap st.algebra _ x ∈ Ideal.comap e ((I.ideal _ a).map e) := h1
    rwa [Ideal.comap_map_of_bijective _ e.bijective] at h2

theorem phaseOneSigma_comap_ideal_eq (y q : Ideal st.algebra) [hy : y.IsPrime] [hq : q.IsPrime]
    (hyq : y ≤ q) (hEq : ExcLocal k d (Localization.AtPrime q))
    (hEy : ExcLocal k d (Localization.AtPrime y))
    (hP : I.centre (Localization.AtPrime q) ≤ y.map (algebraMap st.algebra (Localization.AtPrime q)))
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    (I.ideal (Localization.AtPrime y) a).comap (algebraMap st.algebra (Localization.AtPrime y)) =
      (I.ideal (Localization.AtPrime q) a).comap (algebraMap st.algebra (Localization.AtPrime q)) := by
  have hd : Disjoint (q.primeCompl : Set st.algebra) y :=
    Set.disjoint_left.2 fun x hx hxy => hx (hyq hxy)
  have hp : (y.map (algebraMap st.algebra (Localization.AtPrime q))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint q.primeCompl _ y hy hd
  have hc : (y.map (algebraMap st.algebra (Localization.AtPrime q))).comap
      (algebraMap st.algebra (Localization.AtPrime q)) = y :=
    IsLocalization.under_map_of_isPrime_disjoint q.primeCompl _ hy hd
  obtain ⟨-, -, h3⟩ := I.delta _ hEq (y.map (algebraMap st.algebra (Localization.AtPrime q)))
  exact phaseOneSigma_comap_ideal_aux I st q _ y hc hEy hEq hP ha ha' (h3 hP a ha ha')

variable (io₀ : Lex (ℕᵒᵈ × ℝ≥0∞)) (ep₀ : Fin r → ℝ)

section Setting

variable [Fact (ExcellentFiniteTypeStable k)] [IsNoetherianRing R] [Fact (IsExcellentRing R)]
    (hS1 : st.S1) (hS5 : st.S5)
    (heft : ∀ (q : Ideal st.algebra) [q.IsPrime], st.IsPoint q → ExcLocal k d (Localization.AtPrime q))
    (hle : ∀ (q : Ideal st.algebra) (hq : q.IsPrime), st.IsPoint q → io₀ ≤ AffineStage.ioAt I st q hq)

include hS1 hS5 heft hle

theorem phaseOneSigma_mem_centreIdeal_iff {a : ℝ} (x : st.algebra) :
    x ∈ AffineStage.phaseOneCentreIdeal I st io₀ ep₀ a ↔
      ∀ (n : Ideal st.algebra) [n.IsPrime], n ∈ (AffineStage.phaseOneSigmaIdeal I st io₀ ep₀).minimalPrimes →
        algebraMap st.algebra (Localization.AtPrime n) x ∈ I.ideal (Localization.AtPrime n) a := by
  simp only [AffineStage.phaseOneCentreIdeal, Submodule.mem_iInf, Ideal.mem_comap]
  exact ⟨fun h n _ hn => h n hn, fun h n hn => @h n hn.1.1 hn⟩

theorem phaseOneSigma_isHomogeneous_centreIdeal {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    IsHomogeneousIdealOf (AffineStage.phaseOneCentreIdeal I st io₀ ep₀ a) := by
  unfold AffineStage.phaseOneCentreIdeal
  refine gradedSub_iInf_isHomogeneous _ fun n => gradedSub_iInf_isHomogeneous _ fun hn => ?_
  obtain ⟨hnp, hnpt, -, -⟩ :=
    (phaseOneSigma_minimalPrimes_sigma I st io₀ ep₀ hS1 hS5 heft hle).1 hn
  exact phaseOne_isHomogeneous_comap_ideal I st n hnpt.2.1 (heft n hnpt) ha ha'

theorem phaseOneSigma_tau_mem_centreIdeal (j : Fin r) (hj : 0 < ep₀ j) :
    st.tauElem j ∈ AffineStage.phaseOneCentreIdeal I st io₀ ep₀ (ep₀ j) := by
  rw [phaseOneSigma_mem_centreIdeal_iff I st io₀ ep₀ hS1 hS5 heft hle]
  intro n _ hn
  obtain ⟨hnp, hnpt, -, hnep⟩ :=
    (phaseOneSigma_minimalPrimes_sigma I st io₀ ep₀ hS1 hS5 heft hle).1 hn
  have hEn := heft n hnpt
  obtain ⟨m, e, f, x, Y, u, w, hl⟩ := I.lift _ hEn
  have := (phaseOne_epAt_spec I st hS1 hS5 n hnpt hEn x Y u w hl j).2.1
  rw [hnep] at this
  exact this hj

theorem phaseOneSigma_pow_mem_of_minimal {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (n : Ideal st.algebra)
    [n.IsPrime] (hn : n ∈ (AffineStage.phaseOneSigmaIdeal I st io₀ ep₀).minimalPrimes) (x : st.algebra)
    (hx : x ∈ n) : ∃ K : ℕ,
      algebraMap st.algebra (Localization.AtPrime n) (x ^ K) ∈ I.ideal (Localization.AtPrime n) a := by
  have hnS := (phaseOneSigma_minimalPrimes_sigma I st io₀ ep₀ hS1 hS5 heft hle).1 hn
  have hEn := heft n hnS.2.1
  obtain ⟨-, -, huniq⟩ := phaseOneSigma_centre_comap_minimalPrime I st io₀ ep₀ hS1 hS5 heft hle n hnS
  have hPn := (huniq n hn le_rfl)
  have hxc : algebraMap st.algebra (Localization.AtPrime n) x ∈ I.centre (Localization.AtPrime n) := by
    have : x ∈ (I.centre (Localization.AtPrime n)).comap (algebraMap st.algebra _) := by
      rw [← hPn]; exact hx
    exact this
  obtain ⟨K, hK⟩ := (phaseOneSigma_ideal_le_centre I _ hEn ha ha').2 hxc
  exact ⟨K, by rw [map_pow]; exact hK⟩

theorem phaseOneSigma_exists_mem_notMem {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (n : Ideal st.algebra)
    [n.IsPrime] (hn : n ∈ (AffineStage.phaseOneSigmaIdeal I st io₀ ep₀).minimalPrimes) (q : Ideal st.algebra)
    [q.IsPrime] (hnq : ¬ n ≤ q) : ∃ u : st.algebra, u ∉ q ∧
      algebraMap st.algebra (Localization.AtPrime n) u ∈ I.ideal (Localization.AtPrime n) a := by
  obtain ⟨x, hxn, hxq⟩ := Set.not_subset.1 hnq
  obtain ⟨K, hK⟩ := phaseOneSigma_pow_mem_of_minimal I st io₀ ep₀ hS1 hS5 heft hle ha ha' n hn x hxn
  exact ⟨x ^ K, fun h => hxq (Ideal.IsPrime.mem_of_pow_mem ‹_› K h), hK⟩

theorem phaseOneSigma_map_centreIdeal (q : Ideal st.algebra) [q.IsPrime] (hq : st.IsPoint q) {a : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1) :
    (q ∈ AffineStage.phaseOneSigma I st io₀ ep₀ →
      (AffineStage.phaseOneCentreIdeal I st io₀ ep₀ a).map (algebraMap st.algebra (Localization.AtPrime q)) =
        I.ideal (Localization.AtPrime q) a) ∧
    (q ∉ AffineStage.phaseOneSigma I st io₀ ep₀ →
      (AffineStage.phaseOneCentreIdeal I st io₀ ep₀ a).map (algebraMap st.algebra (Localization.AtPrime q)) =
        ⊤) := by
  classical
  have := phaseOneSigma_isNoetherianRing st hS1
  set s := AffineStage.phaseOneSigmaIdeal I st io₀ ep₀ with hs
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing st.algebra s
  obtain ⟨hmin, hiffS⟩ := phaseOneSigma_minimalPrimes_sigma I st io₀ ep₀ hS1 hS5 heft hle
  refine ⟨fun hqS => ?_, fun hqS => ?_⟩
  · obtain ⟨hPS, hPmin, huniq⟩ :=
      phaseOneSigma_centre_comap_minimalPrime I st io₀ ep₀ hS1 hS5 heft hle q hqS
    set Pq := (I.centre (Localization.AtPrime q)).comap
      (algebraMap st.algebra (Localization.AtPrime q)) with hPqdef
    have hEq := heft q hq
    have hPp : Pq.IsPrime := hPS.1
    have hPq : Pq ≤ q := by
      intro x hx
      have hx' : algebraMap st.algebra (Localization.AtPrime q) x ∈
          IsLocalRing.maximalIdeal (Localization.AtPrime q) :=
        IsLocalRing.le_maximalIdeal (I.centre_isPrime _ hEq).ne_top hx
      rwa [IsLocalization.AtPrime.to_map_mem_maximal_iff _ q] at hx'
    have hEP := heft Pq hPS.2.1
    have hmap : I.centre (Localization.AtPrime q) ≤
        Pq.map (algebraMap st.algebra (Localization.AtPrime q)) := by
      rw [IsLocalization.map_under q.primeCompl]
    have hJP := phaseOneSigma_comap_ideal_eq I st Pq q hPq hEq hEP hmap ha ha'
    have hex : ∀ n, n ∈ s.minimalPrimes → n ≠ Pq → ∃ u : st.algebra, u ∉ q ∧
        ∀ _ : n.IsPrime,
        algebraMap st.algebra (Localization.AtPrime n) u ∈ I.ideal (Localization.AtPrime n) a := by
      intro n hn hne
      have := hn.1.1
      obtain ⟨u, hu1, hu2⟩ := phaseOneSigma_exists_mem_notMem I st io₀ ep₀ hS1 hS5 heft hle ha ha' n hn q
        fun hnq => hne (huniq n hn hnq)
      exact ⟨u, hu1, fun _ => hu2⟩
    choose! g hg using hex
    set u := ∏ n ∈ hfin.toFinset.erase Pq, g n with hu_def
    have hu : u ∉ q := by
      intro hmem
      obtain ⟨n, hnF, hn'⟩ := Ideal.IsPrime.prod_mem_iff.1 hmem
      obtain ⟨hne, hnm⟩ := Finset.mem_erase.1 hnF
      exact (hg n (hfin.mem_toFinset.1 hnm) hne).1 hn'
    have key : ∀ x : st.algebra, algebraMap st.algebra (Localization.AtPrime q) x ∈
        I.ideal (Localization.AtPrime q) a → u * x ∈ AffineStage.phaseOneCentreIdeal I st io₀ ep₀ a := by
      intro x hx
      rw [phaseOneSigma_mem_centreIdeal_iff I st io₀ ep₀ hS1 hS5 heft hle]
      intro n _ hn
      by_cases hnP : n = Pq
      · subst hnP
        have hx' : x ∈ (I.ideal (Localization.AtPrime Pq) a).comap
            (algebraMap st.algebra (Localization.AtPrime Pq)) := by
          rw [hJP]; exact hx
        rw [map_mul]
        exact Ideal.mul_mem_left _ _ hx'
      · have hmem : n ∈ hfin.toFinset.erase Pq := Finset.mem_erase.2 ⟨hnP, hfin.mem_toFinset.2 hn⟩
        rw [hu_def, ← Finset.mul_prod_erase _ _ hmem, mul_assoc, map_mul]
        exact Ideal.mul_mem_right _ _ ((hg n hn hnP).2 ‹_›)
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      have h1 := (phaseOneSigma_mem_centreIdeal_iff I st io₀ ep₀ hS1 hS5 heft hle x).1 hx Pq hPmin
      have h2 : x ∈ (I.ideal (Localization.AtPrime Pq) a).comap
          (algebraMap st.algebra (Localization.AtPrime Pq)) := h1
      rw [hJP] at h2
      exact h2
    · intro z hz
      obtain ⟨⟨x, t⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl z
      have hx : algebraMap st.algebra (Localization.AtPrime q) x ∈ I.ideal (Localization.AtPrime q) a := by
        rw [← IsLocalization.mk'_spec (Localization.AtPrime q) x t]
        exact Ideal.mul_mem_right _ _ hz
      have h1 := Ideal.mem_map_of_mem (algebraMap st.algebra (Localization.AtPrime q)) (key x hx)
      rw [map_mul] at h1
      have h2 := (Ideal.unit_mul_mem_iff_mem _
        (IsLocalization.map_units (Localization.AtPrime q) (⟨u, hu⟩ : q.primeCompl))).1 h1
      show IsLocalization.mk' (Localization.AtPrime q) x t ∈ _
      rw [IsLocalization.mk'_eq_mul_mk'_one]
      exact Ideal.mul_mem_right _ _ h2
  · have hall : ∀ n ∈ s.minimalPrimes, ¬ n ≤ q := fun n hn hnq =>
      hqS ((hiffS q).2 ⟨‹_›, hq, hn.1.2.trans hnq⟩)
    have hex : ∀ n, n ∈ s.minimalPrimes → ∃ u : st.algebra, u ∉ q ∧
        ∀ _ : n.IsPrime,
        algebraMap st.algebra (Localization.AtPrime n) u ∈ I.ideal (Localization.AtPrime n) a := by
      intro n hn
      have := hn.1.1
      obtain ⟨u, hu1, hu2⟩ :=
        phaseOneSigma_exists_mem_notMem I st io₀ ep₀ hS1 hS5 heft hle ha ha' n hn q (hall n hn)
      exact ⟨u, hu1, fun _ => hu2⟩
    choose! g hg using hex
    set u := ∏ n ∈ hfin.toFinset, g n with hu_def
    have hu : u ∉ q := by
      intro hmem
      obtain ⟨n, hnF, hn'⟩ := Ideal.IsPrime.prod_mem_iff.1 hmem
      exact (hg n (hfin.mem_toFinset.1 hnF)).1 hn'
    have huC : u ∈ AffineStage.phaseOneCentreIdeal I st io₀ ep₀ a := by
      rw [phaseOneSigma_mem_centreIdeal_iff I st io₀ ep₀ hS1 hS5 heft hle]
      intro n _ hn
      rw [hu_def, ← Finset.mul_prod_erase _ _ (hfin.mem_toFinset.2 hn), map_mul]
      exact Ideal.mul_mem_right _ _ ((hg n hn).2 ‹_›)
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ huC)
      (IsLocalization.map_units (Localization.AtPrime q) (⟨u, hu⟩ : q.primeCompl))

end Setting

end LargeCharacteristic.Excellent

end

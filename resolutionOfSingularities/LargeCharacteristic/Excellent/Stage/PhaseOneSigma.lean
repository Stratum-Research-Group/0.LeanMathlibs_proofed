import LargeCharacteristic.Stage.PhaseOneSigma
import LargeCharacteristic.Excellent.Stage.PhaseOneA

noncomputable section

universe u

open scoped ENNReal

namespace LargeCharacteristic.Excellent

variable {k : Type u} [Field k] {d : ℕ} (I : ExcStageInvariant k d)
variable {R : Type u} [CommRing R] [Algebra k R] {r : ℕ} (st : AffineStage R r)

theorem phaseOneSigma_isExcellentRing [Fact (IsExcellentRing R)] [Fact (ExcellentFiniteTypeStable k)]
    (hS1 : st.S1) : IsExcellentRing st.algebra := by
  have : Algebra.FiniteType R st.algebra := (Subalgebra.fg_iff_finiteType _).1 hS1
  exact (Fact.out : ExcellentFiniteTypeStable k) R st.algebra Fact.out

theorem phaseOneSigma_io_eq_of_under (q : Ideal st.algebra) [q.IsPrime]
    (p : Ideal (Localization.AtPrime q)) [p.IsPrime] (y : Ideal st.algebra) [y.IsPrime]
    (hpy : p.comap (algebraMap st.algebra (Localization.AtPrime q)) = y)
    (hEy : ExcLocal k d (Localization.AtPrime y)) :
    I.io (Localization.AtPrime p) = I.io (Localization.AtPrime y) := by
  subst hpy
  let e := (IsLocalization.localizationLocalizationAtPrimeIsoLocalization q.primeCompl p).restrictScalars k
  obtain ⟨h1, h2, -⟩ := I.map_algEquiv _ _ e hEy
  simp only [ExcStageInvariant.io, h1, h2]

theorem phaseOneSigma_io_le (y q : Ideal st.algebra) [hy : y.IsPrime] [hq : q.IsPrime] (hyq : y ≤ q)
    (hEq : ExcLocal k d (Localization.AtPrime q)) (hEy : ExcLocal k d (Localization.AtPrime y)) :
    AffineStage.ioAt I st q hq ≤ AffineStage.ioAt I st y hy ∧
      (AffineStage.ioAt I st y hy = AffineStage.ioAt I st q hq ↔
        I.centre (Localization.AtPrime q) ≤ y.map (algebraMap st.algebra (Localization.AtPrime q))) := by
  have hd : Disjoint (q.primeCompl : Set st.algebra) y :=
    Set.disjoint_left.2 fun x hx hxy => hx (hyq hxy)
  have hp : (y.map (algebraMap st.algebra (Localization.AtPrime q))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint q.primeCompl _ y hy hd
  have hc : (y.map (algebraMap st.algebra (Localization.AtPrime q))).comap
      (algebraMap st.algebra (Localization.AtPrime q)) = y :=
    IsLocalization.under_map_of_isPrime_disjoint q.primeCompl _ hy hd
  have he := phaseOneSigma_io_eq_of_under I st q _ y hc hEy
  obtain ⟨h1, h2, -⟩ := I.delta _ hEq (y.map (algebraMap st.algebra (Localization.AtPrime q)))
  simp only [ExcStageInvariant.io] at he
  simp only [AffineStage.ioAt, ExcStageInvariant.io]
  rw [← he]
  exact ⟨h1, h2⟩

variable (io₀ : Lex (ℕᵒᵈ × ℝ≥0∞)) (ep₀ : Fin r → ℝ)

theorem phaseOneSigma_sigmaIdeal_isHomogeneous :
    IsHomogeneousIdealOf (AffineStage.phaseOneSigmaIdeal I st io₀ ep₀) :=
  gradedSub_sInf_isHomogeneous _ fun _ ⟨_, hpt, _⟩ => hpt.2.1

theorem phaseOneSigma_mem_of_forall_sigma [IsNoetherianRing st.algebra] (n : Ideal st.algebra)
    (hn : n ∈ (AffineStage.phaseOneSigmaIdeal I st io₀ ep₀).minimalPrimes) (g : st.algebra)
    (hg : ∀ q ∈ AffineStage.phaseOneSigma I st io₀ ep₀, n ≤ q → g ∈ q) : g ∈ n := by
  classical
  have := hn.1.1
  set s := AffineStage.phaseOneSigmaIdeal I st io₀ ep₀
  have hfin := (Ideal.finite_minimalPrimes_of_isNoetherianRing st.algebra s)
  have hne : ∀ n' ∈ s.minimalPrimes, n' ≠ n → ∃ x, x ∈ n' ∧ x ∉ n := by
    intro n' hn' hne'
    by_contra hc
    push Not at hc
    exact hne' (le_antisymm hc (hn.2 hn'.1 hc))
  choose! x hx1 hx2 using hne
  let F := (hfin.toFinset.erase n)
  have hxn : ∏ n' ∈ F, x n' ∉ n := by
    intro hmem
    obtain ⟨n', hn'F, hn'⟩ := Ideal.IsPrime.prod_mem_iff.1 hmem
    obtain ⟨hne', hmem'⟩ := Finset.mem_erase.1 hn'F
    exact hx2 n' (hfin.mem_toFinset.1 hmem') hne' hn'
  have hgs : g * ∏ n' ∈ F, x n' ∈ s := by
    show _ ∈ sInf (AffineStage.phaseOneSigma I st io₀ ep₀)
    rw [Submodule.mem_sInf]
    intro q hq
    have := hq.1
    obtain ⟨n'', hn'', hn''q⟩ := Ideal.exists_minimalPrimes_le (sInf_le hq : s ≤ q)
    by_cases he : n'' = n
    · subst he
      exact Ideal.mul_mem_right _ _ (hg q hq hn''q)
    · refine Ideal.mul_mem_left _ _ (hn''q (Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ ?_)
        (hx1 n'' hn'' he)))
      exact Finset.mem_erase.2 ⟨he, hfin.mem_toFinset.2 hn''⟩
  exact ((hn.1.1.mem_or_mem (hn.1.2 hgs)).resolve_right hxn)

theorem phaseOneSigma_minimalPrimes_sigma [Fact (ExcellentFiniteTypeStable k)] [IsNoetherianRing R]
    [Fact (IsExcellentRing R)]
    (hS1 : st.S1) (hS5 : st.S5)
    (heft : ∀ (q : Ideal st.algebra) [q.IsPrime], st.IsPoint q → ExcLocal k d (Localization.AtPrime q))
    (hle : ∀ (q : Ideal st.algebra) (hq : q.IsPrime), st.IsPoint q → io₀ ≤ AffineStage.ioAt I st q hq) :
    (AffineStage.phaseOneSigmaIdeal I st io₀ ep₀).minimalPrimes ⊆ AffineStage.phaseOneSigma I st io₀ ep₀ ∧
      ∀ q : Ideal st.algebra, q ∈ AffineStage.phaseOneSigma I st io₀ ep₀ ↔
        (q.IsPrime ∧ st.IsPoint q ∧ AffineStage.phaseOneSigmaIdeal I st io₀ ep₀ ≤ q) := by
  classical
  have := phaseOneSigma_isNoetherianRing st hS1
  have hmin : ∀ n ∈ (AffineStage.phaseOneSigmaIdeal I st io₀ ep₀).minimalPrimes, n ∈ AffineStage.phaseOneSigma I st io₀ ep₀ := by
    intro n hn
    have hnp := hn.1.1
    have hhom := gradedSub_minimalPrime_isHomogeneous st.algebra_isGraded _
      (phaseOneSigma_sigmaIdeal_isHomogeneous I st io₀ ep₀) n hn
    obtain ⟨q0, hq0S, hnq0⟩ : ∃ q ∈ AffineStage.phaseOneSigma I st io₀ ep₀, n ≤ q := by
      by_contra hc
      push Not at hc
      exact hnp.ne_top ((Ideal.eq_top_iff_one _).2
        (phaseOneSigma_mem_of_forall_sigma I st io₀ ep₀ n hn 1 fun q hq hnq => absurd hnq (hc q hq)))
    have hpt : st.IsPoint n := ⟨hnp, hhom, degreeSet_antitone hnq0 hq0S.2.1.2.2⟩
    have hEn := heft n hpt
    obtain ⟨g, hgn, hg⟩ := I.gen st.algebra (phaseOneSigma_isExcellentRing (k := k) st hS1) n hEn
    obtain ⟨q, hqS, hnq, hgq⟩ : ∃ q ∈ AffineStage.phaseOneSigma I st io₀ ep₀, n ≤ q ∧ g ∉ q := by
      by_contra hc
      push Not at hc
      exact hgn (phaseOneSigma_mem_of_forall_sigma I st io₀ ep₀ n hn g hc)
    obtain ⟨hqp, hqpt, hqio, hqep⟩ := hqS
    have := hqp
    have hEq := heft q hqpt
    have hio : AffineStage.ioAt I st q hqp = AffineStage.ioAt I st n hnp := hg q hnq hgq hEq
    have hP := ((phaseOneSigma_io_le I st n q hnq hEq hEn).2).1 hio.symm
    have hep := (phaseOne_epAt_eq_of_centre_le I st hS1 hS5 n q hpt hqpt hnq hEn hEq hP)
    exact ⟨hnp, hpt, hio.symm.trans hqio, hep.2.trans hqep⟩
  refine ⟨hmin, fun q => ⟨fun hq => ⟨hq.1, hq.2.1, sInf_le hq⟩, fun ⟨hp, hpt, hsq⟩ => ?_⟩⟩
  have := hp
  obtain ⟨n, hn, hnq⟩ := Ideal.exists_minimalPrimes_le hsq
  obtain ⟨hnp, hnpt, hnio, hnep⟩ := hmin n hn
  have hEq := heft q hpt
  have hEn := heft n hnpt
  obtain ⟨hle', hiff⟩ := phaseOneSigma_io_le I st n q hnq hEq hEn
  have hqio : AffineStage.ioAt I st q hp = io₀ := le_antisymm (hle'.trans hnio.le) (hle q hp hpt)
  have hP := hiff.1 (hnio.trans hqio.symm)
  have hep := phaseOne_epAt_eq_of_centre_le I st hS1 hS5 n q hnpt hpt hnq hEn hEq hP
  exact ⟨hp, hpt, hqio, hep.2.symm.trans hnep⟩

theorem phaseOneSigma_centre_comap_minimalPrime [Fact (ExcellentFiniteTypeStable k)]
    [IsNoetherianRing R] [Fact (IsExcellentRing R)]
    (hS1 : st.S1) (hS5 : st.S5)
    (heft : ∀ (q : Ideal st.algebra) [q.IsPrime], st.IsPoint q → ExcLocal k d (Localization.AtPrime q))
    (hle : ∀ (q : Ideal st.algebra) (hq : q.IsPrime), st.IsPoint q → io₀ ≤ AffineStage.ioAt I st q hq)
    (q : Ideal st.algebra) [q.IsPrime] (hq : q ∈ AffineStage.phaseOneSigma I st io₀ ep₀) :
    let Pq := (I.centre (Localization.AtPrime q)).comap
      (algebraMap st.algebra (Localization.AtPrime q))
    Pq ∈ AffineStage.phaseOneSigma I st io₀ ep₀ ∧ Pq ∈ (AffineStage.phaseOneSigmaIdeal I st io₀ ep₀).minimalPrimes ∧
      ∀ n ∈ (AffineStage.phaseOneSigmaIdeal I st io₀ ep₀).minimalPrimes, n ≤ q → n = Pq := by
  intro Pq
  obtain ⟨hmin, hiffS⟩ := phaseOneSigma_minimalPrimes_sigma I st io₀ ep₀ hS1 hS5 heft hle
  obtain ⟨hqp, hqpt, hqio, hqep⟩ := hq
  have hEq := heft q hqpt
  have hcp := I.centre_isPrime _ hEq
  obtain ⟨hPh, hPp⟩ := phaseOne_isHomogeneous_comap_centre I st q hqpt.2.1 hEq
  have := hPp
  have hPq : Pq ≤ q := by
    intro x hx
    have hx' : algebraMap st.algebra (Localization.AtPrime q) x ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime q) :=
      IsLocalRing.le_maximalIdeal hcp.ne_top hx
    rwa [IsLocalization.AtPrime.to_map_mem_maximal_iff _ q] at hx'
  have hPpt : st.IsPoint Pq := ⟨hPp, hPh, degreeSet_antitone hPq hqpt.2.2⟩
  have hEP := heft Pq hPpt
  have hmap : I.centre (Localization.AtPrime q) ≤
      Pq.map (algebraMap st.algebra (Localization.AtPrime q)) := by
    rw [IsLocalization.map_under q.primeCompl]
  have hep := phaseOne_epAt_eq_of_centre_le I st hS1 hS5 Pq q hPpt hqpt hPq hEP hEq hmap
  have hPS : Pq ∈ AffineStage.phaseOneSigma I st io₀ ep₀ := ⟨hPp, hPpt, hep.1.trans hqio, hep.2.trans hqep⟩
  have huniq : ∀ n ∈ (AffineStage.phaseOneSigmaIdeal I st io₀ ep₀).minimalPrimes, n ≤ q → n = Pq := by
    intro n hn hnq
    obtain ⟨hnp, hnpt, hnio, hnep⟩ := hmin hn
    have := hnp
    have hEn := heft n hnpt
    have hcen := ((phaseOneSigma_io_le I st n q hnq hEq hEn).2).1 (hnio.trans hqio.symm)
    have hPn : Pq ≤ n := by
      intro x hx
      have hc : Ideal.comap (algebraMap st.algebra (Localization.AtPrime q))
          (n.map (algebraMap st.algebra (Localization.AtPrime q))) = n :=
        IsLocalization.under_map_of_isPrime_disjoint q.primeCompl _ hnp
          (Set.disjoint_left.2 fun y hy hyn => hy (hnq hyn))
      have := Ideal.mem_comap.2 (hcen hx)
      rwa [hc] at this
    exact le_antisymm (hn.2 ⟨hPp, sInf_le hPS⟩ hPn) hPn
  refine ⟨hPS, ?_, huniq⟩
  obtain ⟨n, hn, hnP⟩ := Ideal.exists_minimalPrimes_le (sInf_le hPS : AffineStage.phaseOneSigmaIdeal I st io₀ ep₀ ≤ Pq)
  rwa [huniq n hn (hnP.trans hPq)] at hn

end LargeCharacteristic.Excellent

end

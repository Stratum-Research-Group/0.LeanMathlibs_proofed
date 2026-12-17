import Desingularization.MathlibCompat.RingHom
import LargeCharacteristic.Mixed.LogStage.PhaseOne
import LargeCharacteristic.Stage.GeneralStepScheme
import LargeCharacteristic.Stage.PhaseTwoLocal
import LargeCharacteristic.Stage.RegularLocalCriteria
import LargeCharacteristic.Excellent.Stage.Localisation
import LargeCharacteristic.Stage.VertexFiltration
import LargeCharacteristic.Stage.LevelPolynomial
import LargeCharacteristic.Stage.LocalisationCriterion
import LargeCharacteristic.Stage.LevelSuccessorGood

noncomputable section

universe u

open scoped Classical ENNReal

open AlgebraicGeometry CategoryTheory Topology IsLocalRing

namespace LargeCharacteristic.Mixed

variable {p₀ d : ℕ} (LI : LogStageInvariant.{u} p₀ d)

section Affine

variable {R : Type u} [CommRing R] {r : ℕ} (st : AffineStage R r) (vert : Finset (Fin r))

def logIoAt (q : Ideal st.algebra) (hq : q.IsPrime) : Lex (ℕᵒᵈ × LogValue) :=
  haveI := hq
  LI.io (Localization.AtPrime q) (logVerticalFamily st vert q)

def logEpAt (q : Ideal st.algebra) (hq : q.IsPrime) (j : Fin r) : ℝ :=
  haveI := hq
  if h : j ∈ vert ∧ st.tauElem j ∈ q then
    (LI.weights (Localization.AtPrime q) (logVerticalFamily st vert q) ⟨j, h⟩ : ℝ)
  else if j ∈ vert then 0
  else
    sSup {a : ℝ | 0 < a ∧ a ≤ 1 ∧
      algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j) ∈
        LI.ideal (Localization.AtPrime q) (logVerticalFamily st vert q) a}

def logPhaseOneSigma (io₀ : Lex (ℕᵒᵈ × LogValue)) (ep₀ : Fin r → ℝ) : Set (Ideal st.algebra) :=
  {q | ∃ hq : q.IsPrime, st.IsPoint q ∧ (∃ j ∈ vert, st.tauElem j ∈ q) ∧
    logIoAt LI st vert q hq = io₀ ∧ logEpAt LI st vert q hq = ep₀}

def logPhaseOneSigmaIdeal (io₀ : Lex (ℕᵒᵈ × LogValue)) (ep₀ : Fin r → ℝ) : Ideal st.algebra :=
  sInf (logPhaseOneSigma LI st vert io₀ ep₀)

def logPhaseOneCentreIdeal (io₀ : Lex (ℕᵒᵈ × LogValue)) (ep₀ : Fin r → ℝ) (a : ℝ) :
    Ideal st.algebra :=
  ⨅ (n : Ideal st.algebra) (hn : n ∈ (logPhaseOneSigmaIdeal LI st vert io₀ ep₀).minimalPrimes),
    haveI : n.IsPrime := Ideal.IsMinimalPrime.isPrime hn
    (LI.ideal (Localization.AtPrime n) (logVerticalFamily st vert n) a).comap
      (algebraMap st.algebra (Localization.AtPrime n))

def logGeneratedFiltration {A : Type*} [CommRing A] (G : ℝ → Ideal A) (T : Fin r → A)
    (ε : Fin r → ℝ) (a : ℝ) : Ideal A :=
  ⨆ (m : ℕ) (b : Fin m → ℝ) (γ : Fin r → ℕ)
    (_ : (∀ i, 0 < b i ∧ b i ≤ 1) ∧ (∀ j, γ j ≠ 0 → j ∈ vert) ∧
      a ≤ ∑ i, b i + ∑ j, (γ j : ℝ) * ε j),
    (∏ i, G (b i)) * Ideal.span {∏ j, T j ^ γ j}

def logPhaseOneFiltration (io₀ : Lex (ℕᵒᵈ × LogValue)) (ep₀ : Fin r → ℝ) (N : ℕ) (i : ℤ) :
    Ideal st.algebra :=
  logGeneratedFiltration vert (logPhaseOneCentreIdeal LI st vert io₀ ep₀) st.tauElem ep₀
    ((i : ℝ) / N)

structure LogPhaseOneSetting (io₀ : Lex (ℕᵒᵈ × LogValue)) : Prop where
  noetherian : IsNoetherianRing R
  excellent : IsExcellentRing R
  s1 : st.S1
  s2 : st.S2
  s3 : st.S3
  s5 : st.S5
  v12 : logV12 p₀ d st vert
  v3 : logV3 st vert
  le_io : ∀ (q : Ideal st.algebra) (hq : q.IsPrime), st.IsPoint q →
    (∃ j ∈ vert, st.tauElem j ∈ q) → io₀ ≤ logIoAt LI st vert q hq
  one_lt_mu : 1 < logIoMu io₀

structure LogPhaseOneStepData (io₀ : Lex (ℕᵒᵈ × LogValue)) (ep₀ : Fin r → ℝ) (N Nbig : ℕ)
    (e : Fin r → ℕ) : Prop where
  even_N : Even N
  pos_N : 0 < N
  le_Nbig : N ≤ Nbig
  e_eq : ∀ j, (e j : ℝ) = N * ep₀ j
  even_e : ∀ j, Even (e j)
  e_le : ∀ j, e j ≤ Nbig
  const : ∀ q ∈ logPhaseOneSigma LI st vert io₀ ep₀, ∀ (hq : q.IsPrime) (i : ℤ) (a : ℝ),
    0 ≤ i → 2 * i + 2 ≤ (N : ℤ) → 2 * i / (N : ℝ) < a → a ≤ (2 * i + 2) / N →
      haveI := hq
      LI.ideal (Localization.AtPrime q) (logVerticalFamily st vert q) a =
        LI.ideal (Localization.AtPrime q) (logVerticalFamily st vert q) ((2 * i + 2) / N)

variable (io₀ : Lex (ℕᵒᵈ × LogValue)) (ep₀ : Fin r → ℝ)

private theorem logPhaseOneQs1_weights_ne_zero [IsNoetherianRing R] (hS1 : st.S1)
    (h12 : logV12 p₀ d st vert) (hV3 : logV3 st vert)
    (q : Ideal st.algebra) [q.IsPrime] (hpt : st.IsPoint q) (hact : ∃ j ∈ vert, st.tauElem j ∈ q)
    (hmu : 1 < LI.mu (Localization.AtPrime q) (logVerticalFamily st vert q)) :
    LI.weights (Localization.AtPrime q) (logVerticalFamily st vert q) ≠ 0 := by
  intro hw
  obtain ⟨hLL, -⟩ := h12 q hpt hact
  obtain ⟨y', hy', hy'e, hnreg⟩ := LI.supp _ _ hLL hmu hw
  have _ : Algebra.FiniteType R st.algebra := (Subalgebra.fg_iff_finiteType _).1 hS1
  have _ : IsNoetherianRing st.algebra := Algebra.FiniteType.isNoetherianRing R st.algebra
  have hS := st.algebra_isGraded
  have hyq : y'.comap (algebraMap st.algebra (Localization.AtPrime q)) ≤ q := fun x hx =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q) q x).1
      (IsLocalRing.le_maximalIdeal hy'.ne_top hx)
  have hnoτ : ∀ j ∈ vert, st.tauElem j ∉
      y'.comap (algebraMap st.algebra (Localization.AtPrime q)) := fun j hj hjy =>
    hy'e ⟨j, hj, hyq hjy⟩ hjy
  obtain ⟨hcp, hch, hcdeg⟩ :=
    homogeneousCore_isPrime hS (y'.comap (algebraMap st.algebra (Localization.AtPrime q)))
  have hcpt : st.IsPoint
      (homogeneousCore (y'.comap (algebraMap st.algebra (Localization.AtPrime q)))) := by
    refine ⟨hcp, hch, ?_⟩
    show st.lam ∈ degreeSet _
    rw [hcdeg]
    exact degreeSet_antitone hyq hpt.2.2
  have hreg := (hV3 _ hcpt fun j hj h => hnoτ j hj (homogeneousCore_le _ h)).1
  have hregy := phaseOneSupport_isRegularLocalRing hS
    (y'.comap (algebraMap st.algebra (Localization.AtPrime q))) hreg
  exact hnreg (IsRegularLocalRing.of_ringEquiv
    (IsLocalization.localizationLocalizationAtPrimeIsoLocalization q.primeCompl y').toRingEquiv)

private theorem logPhaseOneQs1_comap_le (q : Ideal st.algebra) [q.IsPrime]
    (p : Ideal (Localization.AtPrime q)) [hp : p.IsPrime] :
    p.comap (algebraMap st.algebra (Localization.AtPrime q)) ≤ q := fun x hx =>
  (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q) q x).1
    (IsLocalRing.le_maximalIdeal hp.ne_top hx)

set_option maxHeartbeats 2000000 in
private theorem logPhaseOneQs1_transfer (q : Ideal st.algebra) [q.IsPrime]
    (p : Ideal (Localization.AtPrime q)) [p.IsPrime] (y : Ideal st.algebra) [y.IsPrime]
    (hpy : p.comap (algebraMap st.algebra (Localization.AtPrime q)) = y)
    (hLq : LogLocal p₀ d (Localization.AtPrime q) (logVerticalFamily st vert q))
    (hLy : LogLocal p₀ d (Localization.AtPrime y) (logVerticalFamily st vert y))
    (hact : ∃ j ∈ vert, st.tauElem j ∈ y) :
    LogLocal p₀ d (Localization.AtPrime p) (logSub (logVerticalFamily st vert q) p) ∧
    LI.io (Localization.AtPrime y) (logVerticalFamily st vert y) =
      LI.io (Localization.AtPrime p) (logSub (logVerticalFamily st vert q) p) ∧
    (∀ a : ℝ, 0 < a → a ≤ 1 →
      (LI.ideal (Localization.AtPrime y) (logVerticalFamily st vert y) a).comap
          (algebraMap st.algebra (Localization.AtPrime y)) =
        ((LI.ideal (Localization.AtPrime p) (logSub (logVerticalFamily st vert q) p) a).comap
          (algebraMap (Localization.AtPrime q) (Localization.AtPrime p))).comap
            (algebraMap st.algebra (Localization.AtPrime q))) ∧
    ∀ (j : Fin r) (h1 : j ∈ vert ∧ st.tauElem j ∈ y) (h2 : j ∈ vert ∧ st.tauElem j ∈ q)
      (h3 : logVerticalFamily st vert q ⟨j, h2⟩ ∈ p),
      LI.weights (Localization.AtPrime y) (logVerticalFamily st vert y) ⟨j, h1⟩ =
        LI.weights (Localization.AtPrime p) (logSub (logVerticalFamily st vert q) p) ⟨⟨j, h2⟩, h3⟩ := by
  have hyq : y ≤ q := hpy ▸ logPhaseOneQs1_comap_le st q p
  have hmemy : ∀ x : st.algebra, x ∈ y ↔ algebraMap st.algebra (Localization.AtPrime q) x ∈ p := by
    intro x
    rw [← hpy, Ideal.mem_comap]
  have hLp : LogLocal p₀ d (Localization.AtPrime p) (logSub (logVerticalFamily st vert q) p) := by
    obtain ⟨j, hj, hjy⟩ := hact
    exact (LI.ineq _ _ hLq p ⟨⟨j, hj, hyq hjy⟩, (hmemy _).1 hjy⟩).1
  have hloc : IsLocalization y.primeCompl (Localization.AtPrime p) := by
    have h := IsLocalization.isLocalization_atPrime_localization_atPrime q.primeCompl p
    subst hpy
    exact h
  let σ : {i : {j : Fin r // j ∈ vert ∧ st.tauElem j ∈ q} // logVerticalFamily st vert q i ∈ p} ≃
      {j : Fin r // j ∈ vert ∧ st.tauElem j ∈ y} :=
    { toFun := fun i => ⟨i.1.1, i.1.2.1, (hmemy _).2 i.2⟩
      invFun := fun j => ⟨⟨j.1, j.2.1, hyq j.2.2⟩, (hmemy _).1 j.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  obtain ⟨φ, hφ⟩ : ∃ φ : Localization.AtPrime y ≃+* Localization.AtPrime p,
      ∀ x : st.algebra, φ (algebraMap st.algebra (Localization.AtPrime y) x) =
        algebraMap (Localization.AtPrime q) (Localization.AtPrime p)
          (algebraMap st.algebra (Localization.AtPrime q) x) :=
    ⟨(IsLocalization.algEquiv y.primeCompl (Localization.AtPrime y)
      (Localization.AtPrime p)).toRingEquiv, fun x =>
      ((IsLocalization.algEquiv y.primeCompl (Localization.AtPrime y)
        (Localization.AtPrime p)).commutes x).trans
        (IsScalarTower.algebraMap_apply st.algebra (Localization.AtPrime q)
          (Localization.AtPrime p) x)⟩
  have hfun : (fun i => φ.symm (logSub (logVerticalFamily st vert q) p i)) =
      logVerticalFamily st vert y ∘ σ := by
    funext i
    rw [RingEquiv.symm_apply_eq]
    exact (hφ _).symm
  obtain ⟨hmu1, hval1, hid1, -, hw1⟩ := LI.map_ringEquiv _ _ _ φ.symm hLp
  obtain ⟨hmu2, hval2, hid2, -, hw2⟩ := LI.reindex _ _ σ hLy
  rw [hfun] at hmu1 hval1 hid1 hw1
  refine ⟨hLp, ?_, ?_, ?_⟩
  · simp only [LogStageInvariant.io]
    rw [← hmu2, ← hval2, hmu1, hval1]
  · intro a ha ha'
    have h1 := hid1 a ha ha'
    rw [hid2 a ha ha', Ideal.map_symm φ] at h1
    rw [h1]
    ext x
    rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_comap, hφ]
  · intro j h1 h2 h3
    exact (congrFun hw2 ⟨⟨j, h2⟩, h3⟩).symm.trans (congrFun hw1 ⟨⟨j, h2⟩, h3⟩)

private theorem logPhaseOneQs1_sum_single {κ : Type} [Fintype κ] [DecidableEq κ] (j : κ) (n : ℕ)
    (v : κ → ℝ) : ∑ i, (((Pi.single j n : κ → ℕ) i : ℕ) : ℝ) * v i = n * v j := by
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp)]
  simp

private theorem logPhaseOneQs1_sum_zero {κ : Type} [Fintype κ] (v : κ → ℝ) :
    ∑ i, (((0 : κ → ℕ) i : ℕ) : ℝ) * v i = 0 := by
  simp

private theorem logPhaseOneQs1_prod_single {O : Type u} [CommRing O] {κ : Type} [Fintype κ]
    [DecidableEq κ] (Y : κ → O) (j : κ) (n : ℕ) : ∏ i, Y i ^ (Pi.single j n : κ → ℕ) i = Y j ^ n := by
  rw [Finset.prod_eq_single j (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp)]
  simp

private theorem logPhaseOneQs1_ideal_le_centre {O : Type u} [CommRing O] [IsLocalRing O] {ι : Type}
    [Fintype ι] (e : ι → O) (hL : LogLocal p₀ d O e) (hmu : 1 < LI.mu O e)
    (hw : LI.weights O e ≠ 0) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    LI.ideal O e a ≤ LI.centre O e ∧ LI.centre O e ≤ (LI.ideal O e a).radical := by
  obtain ⟨m, na, f, x, Y, u, w, ⟨hw01, -, -, hid, hcen, -⟩, -⟩ := LI.lift O e hL hmu hw
  have hε : ∀ j, (0 : ℝ) ≤ (LI.weights O e j : ℝ) := fun j => by
    exact_mod_cast (LI.weights_nonneg_le O e hL j).1
  rw [hid a ha ha', hcen]
  constructor
  · refine sup_le (Ideal.span_mono (fun g hg => Or.inl (Or.inl hg))) ?_
    unfold logMonomialIdeal
    refine Ideal.span_le.2 ?_
    rintro g ⟨b, c, hbc, rfl⟩
    by_cases hb : ∃ j, b j ≠ 0
    · obtain ⟨j, hj⟩ := hb
      have hY : Y j ∈ Ideal.span (Set.range x ∪ Set.range Y ∪
          {g | ∃ j, 0 < LI.weights O e j ∧ g = e j}) :=
        Ideal.subset_span (Or.inl (Or.inr ⟨j, rfl⟩))
      rw [← Finset.mul_prod_erase Finset.univ (fun i => Y i ^ b i) (Finset.mem_univ j), mul_assoc]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hY _ (Nat.pos_of_ne_zero hj))
    · push Not at hb
      have h0 : ∑ j, (b j : ℝ) * (w j : ℝ) = 0 := by simp [hb]
      obtain ⟨j, hcj, hj⟩ : ∃ j, c j ≠ 0 ∧ 0 < LI.weights O e j := by
        by_contra hc
        push Not at hc
        have h1 : ∑ j, (c j : ℝ) * (LI.weights O e j : ℝ) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          by_cases hcj : c j = 0
          · simp [hcj]
          · have h2 : (LI.weights O e j : ℝ) ≤ 0 := by exact_mod_cast hc j hcj
            have h3 : (LI.weights O e j : ℝ) = 0 := le_antisymm h2 (hε j)
            simp [h3]
        linarith
      have hE : e j ∈ Ideal.span (Set.range x ∪ Set.range Y ∪
          {g | ∃ j, 0 < LI.weights O e j ∧ g = e j}) :=
        Ideal.subset_span (Or.inr ⟨j, hj, rfl⟩)
      rw [← Finset.mul_prod_erase Finset.univ (fun i => e i ^ c i) (Finset.mem_univ j)]
      exact Ideal.mul_mem_left _ _
        (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hE _ (Nat.pos_of_ne_zero hcj)))
  · rw [Ideal.span_le]
    rintro g ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨j, hj, rfl⟩)
    · exact Ideal.le_radical (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))
    · have hwj : (0 : ℝ) < (w j : ℝ) := by exact_mod_cast (hw01 j).1
      refine ⟨⌈a / (w j : ℝ)⌉₊, Ideal.mem_sup_right (Ideal.subset_span
        ⟨Pi.single j ⌈a / (w j : ℝ)⌉₊, 0, ?_, ?_⟩)⟩
      · rw [logPhaseOneQs1_sum_single, logPhaseOneQs1_sum_zero, add_zero]
        have := Nat.le_ceil (a / (w j : ℝ))
        rwa [div_le_iff₀ hwj] at this
      · rw [logPhaseOneQs1_prod_single]
        simp
    · have hej : (0 : ℝ) < (LI.weights O e j : ℝ) := by exact_mod_cast hj
      refine ⟨⌈a / (LI.weights O e j : ℝ)⌉₊, Ideal.mem_sup_right (Ideal.subset_span
        ⟨0, Pi.single j ⌈a / (LI.weights O e j : ℝ)⌉₊, ?_, ?_⟩)⟩
      · rw [logPhaseOneQs1_sum_single, logPhaseOneQs1_sum_zero, zero_add]
        have := Nat.le_ceil (a / (LI.weights O e j : ℝ))
        rwa [div_le_iff₀ hej] at this
      · rw [logPhaseOneQs1_prod_single]
        simp

private theorem logPhaseOneQs1_mem_of_map {O : Type u} [CommRing O] (J P : Ideal O)
    (p : Ideal O) [p.IsPrime] (hPp : P ≤ p) (hJ : ∀ s g : O, s ∉ P → s * g ∈ J → g ∈ J) (z : O)
    (hz : algebraMap O (Localization.AtPrime p) z ∈ J.map (algebraMap O (Localization.AtPrime p))) :
    z ∈ J := by
  obtain ⟨⟨x, s⟩, hxs⟩ := (IsLocalization.mem_map_algebraMap_iff p.primeCompl
    (Localization.AtPrime p)).1 hz
  simp only at hxs
  rw [← map_mul] at hxs
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists p.primeCompl (Localization.AtPrime p)).1 hxs
  have hmem : ((c : O) * (s : O)) * z ∈ J := by
    rw [show ((c : O) * (s : O)) * z = (c : O) * (z * (s : O)) by ring, hc]
    exact Ideal.mul_mem_left _ _ x.2
  exact hJ _ _ (fun hcs => (p.primeCompl.mul_mem c.2 s.2) (hPp hcs)) hmem

set_option maxHeartbeats 2000000 in

private theorem logPhaseOneQs1_compare (y q : Ideal st.algebra) [hy : y.IsPrime] [hq : q.IsPrime]
    (hyq : y ≤ q) (hLq : LogLocal p₀ d (Localization.AtPrime q) (logVerticalFamily st vert q))
    (hLy : LogLocal p₀ d (Localization.AtPrime y) (logVerticalFamily st vert y))
    (hact : ∃ j ∈ vert, st.tauElem j ∈ y) :
    LI.io (Localization.AtPrime q) (logVerticalFamily st vert q) ≤
      LI.io (Localization.AtPrime y) (logVerticalFamily st vert y) ∧
    (1 < LI.mu (Localization.AtPrime q) (logVerticalFamily st vert q) →
      LI.weights (Localization.AtPrime q) (logVerticalFamily st vert q) ≠ 0 →
      (LI.io (Localization.AtPrime y) (logVerticalFamily st vert y) =
          LI.io (Localization.AtPrime q) (logVerticalFamily st vert q) ↔
        LI.centre (Localization.AtPrime q) (logVerticalFamily st vert q) ≤
          y.map (algebraMap st.algebra (Localization.AtPrime q))) ∧
      (LI.centre (Localization.AtPrime q) (logVerticalFamily st vert q) ≤
          y.map (algebraMap st.algebra (Localization.AtPrime q)) →
        (∀ a : ℝ, 0 < a → a ≤ 1 →
          (LI.ideal (Localization.AtPrime y) (logVerticalFamily st vert y) a).comap
              (algebraMap st.algebra (Localization.AtPrime y)) =
            (LI.ideal (Localization.AtPrime q) (logVerticalFamily st vert q) a).comap
              (algebraMap st.algebra (Localization.AtPrime q))) ∧
        logEpAt LI st vert y hy = logEpAt LI st vert q hq)) := by
  have hd : Disjoint (q.primeCompl : Set st.algebra) y :=
    Set.disjoint_left.2 fun x hx hxy => hx (hyq hxy)
  have hpp : (y.map (algebraMap st.algebra (Localization.AtPrime q))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint q.primeCompl _ y hy hd
  have hc : (y.map (algebraMap st.algebra (Localization.AtPrime q))).comap
      (algebraMap st.algebra (Localization.AtPrime q)) = y :=
    IsLocalization.under_map_of_isPrime_disjoint q.primeCompl _ hy hd
  obtain ⟨hLp, hio, hid, hwt⟩ := logPhaseOneQs1_transfer LI st vert q
    (y.map (algebraMap st.algebra (Localization.AtPrime q))) y hc hLq hLy hact
  have hex : ∃ j, logVerticalFamily st vert q j ∈
      y.map (algebraMap st.algebra (Localization.AtPrime q)) := by
    obtain ⟨j, hj, hjy⟩ := hact
    exact ⟨⟨j, hj, hyq hjy⟩, Ideal.mem_map_of_mem _ hjy⟩
  have hineq := (LI.ineq _ _ hLq (y.map (algebraMap st.algebra (Localization.AtPrime q))) hex).2
  refine ⟨?_, fun hmu hw => ?_⟩
  · rw [hio]
    exact hineq
  obtain ⟨-, hcent, hprim, hloc⟩ := LI.delta _ _ hLq hmu hw
  obtain ⟨hiff, hres⟩ := hloc (y.map (algebraMap st.algebra (Localization.AtPrime q))) hex
  refine ⟨by rw [hio]; exact hiff, fun hP => ?_⟩
  obtain ⟨hidp, -, hwp⟩ := hres hP
  have hcomap : ∀ a : ℝ, 0 < a → a ≤ 1 →
      (LI.ideal (Localization.AtPrime y) (logVerticalFamily st vert y) a).comap
          (algebraMap st.algebra (Localization.AtPrime y)) =
        (LI.ideal (Localization.AtPrime q) (logVerticalFamily st vert q) a).comap
          (algebraMap st.algebra (Localization.AtPrime q)) := by
    intro a ha ha'
    rw [hid a ha ha', hidp a ha ha']
    ext z
    rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_comap]
    constructor
    · intro hz
      exact logPhaseOneQs1_mem_of_map _ _ _ hP (hprim a ha ha') _ hz
    · intro hz
      exact Ideal.mem_map_of_mem _ hz
  refine ⟨hcomap, ?_⟩
  funext j
  unfold logEpAt
  by_cases hjy : j ∈ vert ∧ st.tauElem j ∈ y
  · have hjq : j ∈ vert ∧ st.tauElem j ∈ q := ⟨hjy.1, hyq hjy.2⟩
    rw [dif_pos hjy, dif_pos hjq]
    have h3 : logVerticalFamily st vert q ⟨j, hjq⟩ ∈
        y.map (algebraMap st.algebra (Localization.AtPrime q)) := Ideal.mem_map_of_mem _ hjy.2
    rw [hwt j hjy hjq h3, hwp ⟨⟨j, hjq⟩, h3⟩]
  · rw [dif_neg hjy]
    by_cases hv : j ∈ vert
    · rw [if_pos hv]
      by_cases hjq : j ∈ vert ∧ st.tauElem j ∈ q
      · rw [dif_pos hjq]
        have hnn := (LI.weights_nonneg_le _ _ hLq ⟨j, hjq⟩).1
        rcases hnn.lt_or_eq with hlt | heq
        · exfalso
          apply hjy
          refine ⟨hv, ?_⟩
          have hmemP := hP ((hcent ⟨j, hjq⟩).2 hlt)
          rw [← hc]
          exact hmemP
        · rw [← heq]
          simp
      · rw [dif_neg hjq, if_pos hv]
    · have hjq : ¬ (j ∈ vert ∧ st.tauElem j ∈ q) := fun h => hv h.1
      rw [if_neg hv, dif_neg hjq, if_neg hv]
      congr 1
      ext a
      refine and_congr_right fun ha => and_congr_right fun ha' => ?_
      have hh := congrArg (fun I : Ideal st.algebra => st.tauElem j ∈ I) (hcomap a ha ha')
      exact Iff.of_eq hh

set_option maxHeartbeats 3000000 in

private theorem logPhaseOneQs1_isHomogeneous_comap_ideal (q : Ideal st.algebra) [q.IsPrime]
    (hq : IsHomogeneousIdealOf q)
    (hL : LogLocal p₀ d (Localization.AtPrime q) (logVerticalFamily st vert q))
    (hmu : 1 < LI.mu (Localization.AtPrime q) (logVerticalFamily st vert q))
    (hw : LI.weights (Localization.AtPrime q) (logVerticalFamily st vert q) ≠ 0)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    IsHomogeneousIdealOf ((LI.ideal (Localization.AtPrime q) (logVerticalFamily st vert q) a).comap
      (algebraMap st.algebra (Localization.AtPrime q))) := by
  have hS := st.algebra_isGraded
  apply phaseOneTwist_isHomogeneous_of_forall_coeff hS
  intro x hx i c
  have hsep := LI.sep (Localization.AtPrime q) (logVerticalFamily st vert q) hL
    (phaseOneTwist_prime q) rfl
  have hL' := hsep.1
  have hid' := hsep.2.2.2 hmu hw a ha ha'
  let φ : (Fin r → ℤ) →+ ℤ := Pi.evalAddMonoidHom (fun _ => ℤ) i
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : phaseOneTwist_ring q ≃+* phaseOneTwist_ring q,
      ∀ z, Ψ z = phaseOneTwist_psiRing hS q hq φ z :=
    ⟨RingEquiv.ofRingHom (phaseOneTwist_psiRing hS q hq φ) (phaseOneTwist_psiRing hS q hq (-φ))
      (RingHom.ext fun z => by
        have := phaseOneTwist_psiRing_psiRing hS q hq (-φ) z
        rwa [neg_neg] at this)
      (RingHom.ext fun z => phaseOneTwist_psiRing_psiRing hS q hq φ z), fun _ => rfl⟩
  let cu : {j : Fin r // j ∈ vert ∧ st.tauElem j ∈ q} → (phaseOneTwist_ring q)ˣ :=
    fun j => phaseOneTwist_xUnit q ^ (φ (Pi.single j.1 1))
  have hΨe : (fun j => Ψ (algebraMap (Localization.AtPrime q) (phaseOneTwist_ring q)
        (logVerticalFamily st vert q j))) =
      fun j => (cu j : phaseOneTwist_ring q) *
        algebraMap (Localization.AtPrime q) (phaseOneTwist_ring q) (logVerticalFamily st vert q j) := by
    funext j
    rw [hΨ]
    show phaseOneTwist_psiRing hS q hq φ (algebraMap (Localization.AtPrime q) (phaseOneTwist_ring q)
      (algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j.1))) = _
    rw [← phaseOneTwist_toRing_eq, phaseOneTwist_psiRing_toRing,
      phaseOneTwist_theta_homogeneous hS φ (phaseOneA_tau_isHomogeneousOfDegree j.1)]
    simp only [phaseOneTwist_ev, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T]
    rw [phaseOneTwist_toRing_eq, mul_comm]
    rfl
  obtain ⟨-, -, hidΨ, -, -⟩ := LI.map_ringEquiv (phaseOneTwist_ring q) (phaseOneTwist_ring q) _ Ψ hL'
  obtain ⟨-, -, hidc, -, -⟩ := LI.unit_mul _ _ cu hL'
  rw [hΨe] at hidΨ
  have hstab : (LI.ideal (phaseOneTwist_ring q) (fun j => algebraMap (Localization.AtPrime q)
      (phaseOneTwist_ring q) (logVerticalFamily st vert q j)) a).map Ψ =
      LI.ideal (phaseOneTwist_ring q) (fun j => algebraMap (Localization.AtPrime q)
        (phaseOneTwist_ring q) (logVerticalFamily st vert q j)) a := by
    rw [← hidΨ a ha ha', hidc a ha ha']
  rw [Ideal.mem_comap]
  apply phaseOneTwist_descent q (LI.ideal (Localization.AtPrime q) (logVerticalFamily st vert q) a)
  rw [← hid']
  have h1 : algebraMap (Localization.AtPrime q) (phaseOneTwist_ring q)
      (algebraMap st.algebra (Localization.AtPrime q) x) ∈
        LI.ideal (phaseOneTwist_ring q) (fun j => algebraMap (Localization.AtPrime q)
          (phaseOneTwist_ring q) (logVerticalFamily st vert q j)) a := by
    rw [hid']
    exact Ideal.mem_map_of_mem _ hx
  have h2 := Ideal.mem_map_of_mem Ψ h1
  rw [hstab, hΨ, ← phaseOneTwist_toRing_eq, phaseOneTwist_psiRing_toRing] at h2
  exact h2

private theorem logPhaseOneQs1_mem_of_forall {B : Type*} [CommRing B] [IsNoetherianRing B]
    (F : Set (Ideal B)) (hF : ∀ q ∈ F, q.IsPrime) (n : Ideal B) (hn : n ∈ (sInf F).minimalPrimes)
    (g : B) (hg : ∀ q ∈ F, n ≤ q → g ∈ q) : g ∈ n := by
  classical
  have := hn.1.1
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing B (sInf F)
  have hne : ∀ n' ∈ (sInf F).minimalPrimes, n' ≠ n → ∃ x, x ∈ n' ∧ x ∉ n := by
    intro n' hn' hne'
    by_contra hc
    push Not at hc
    exact hne' (le_antisymm hc (hn.2 hn'.1 hc))
  choose! x hx1 hx2 using hne
  let E := hfin.toFinset.erase n
  have hxn : ∏ n' ∈ E, x n' ∉ n := by
    intro hmem
    obtain ⟨n', hn'F, hn'⟩ := Ideal.IsPrime.prod_mem_iff.1 hmem
    obtain ⟨hne', hmem'⟩ := Finset.mem_erase.1 hn'F
    exact hx2 n' (hfin.mem_toFinset.1 hmem') hne' hn'
  have hgs : g * ∏ n' ∈ E, x n' ∈ sInf F := by
    rw [Submodule.mem_sInf]
    intro q hq
    have := hF q hq
    obtain ⟨n'', hn'', hn''q⟩ := Ideal.exists_minimalPrimes_le (sInf_le hq : sInf F ≤ q)
    by_cases he : n'' = n
    · subst he
      exact Ideal.mul_mem_right _ _ (hg q hq hn''q)
    · refine Ideal.mul_mem_left _ _ (hn''q (Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ ?_)
        (hx1 n'' hn'' he)))
      exact Finset.mem_erase.2 ⟨he, hfin.mem_toFinset.2 hn''⟩
  exact ((hn.1.1.mem_or_mem (hn.1.2 hgs)).resolve_right hxn)

private theorem logPhaseOneQs1_mu_of_io (h : LogPhaseOneSetting LI st vert io₀) (q : Ideal st.algebra)
    (hq : q.IsPrime) (hio : logIoAt LI st vert q hq = io₀) :
    1 < LI.mu (Localization.AtPrime q) (logVerticalFamily st vert q) := by
  have : logIoMu io₀ = LI.mu (Localization.AtPrime q) (logVerticalFamily st vert q) := by
    rw [← hio]
    rfl
  rw [← this]
  exact h.one_lt_mu

private theorem logPhaseOneQs1_structure (h : LogPhaseOneSetting LI st vert io₀) :
    (logPhaseOneSigmaIdeal LI st vert io₀ ep₀).minimalPrimes ⊆ logPhaseOneSigma LI st vert io₀ ep₀ ∧
      (∀ q : Ideal st.algebra, q ∈ logPhaseOneSigma LI st vert io₀ ep₀ ↔
        (q.IsPrime ∧ st.IsPoint q ∧ (∃ j ∈ vert, st.tauElem j ∈ q) ∧
          logPhaseOneSigmaIdeal LI st vert io₀ ep₀ ≤ q)) := by
  classical
  have _ := h.noetherian
  have _ : Algebra.FiniteType R st.algebra := (Subalgebra.fg_iff_finiteType _).1 h.s1
  have hB : IsExcellentRing st.algebra := excellentFiniteType_isExcellentRing h.excellent
  have _ : IsNoetherianRing st.algebra := hB.1
  have hS := st.algebra_isGraded
  have hprimes : ∀ q ∈ logPhaseOneSigma LI st vert io₀ ep₀, q.IsPrime := fun q hq => hq.1
  have hmin : ∀ n ∈ (logPhaseOneSigmaIdeal LI st vert io₀ ep₀).minimalPrimes,
      n ∈ logPhaseOneSigma LI st vert io₀ ep₀ := by
    intro n hn
    have hnp : n.IsPrime := hn.1.1
    have hsh : IsHomogeneousIdealOf (logPhaseOneSigmaIdeal LI st vert io₀ ep₀) :=
      gradedSub_sInf_isHomogeneous _ fun _ hq => hq.2.1.2.1
    have hnh := gradedSub_minimalPrime_isHomogeneous hS _ hsh n hn
    obtain ⟨q0, hq0S, hnq0⟩ : ∃ q ∈ logPhaseOneSigma LI st vert io₀ ep₀, n ≤ q := by
      by_contra hc
      push Not at hc
      exact hnp.ne_top ((Ideal.eq_top_iff_one _).2
        (logPhaseOneQs1_mem_of_forall _ hprimes n hn 1 fun q hq hnq => absurd hnq (hc q hq)))
    have hpt : st.IsPoint n := ⟨hnp, hnh, degreeSet_antitone hnq0 hq0S.2.1.2.2⟩
    have hact : ∃ j ∈ vert, st.tauElem j ∈ n := by
      have hprod : ∏ j ∈ vert, st.tauElem j ∈ logPhaseOneSigmaIdeal LI st vert io₀ ep₀ := by
        show _ ∈ sInf _
        rw [Submodule.mem_sInf]
        rintro q ⟨hq, -, ⟨j, hj, hjq⟩, -⟩
        exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ hj) hjq
      exact Ideal.IsPrime.prod_mem_iff.1 (hn.1.2 hprod)
    obtain ⟨hLn, -⟩ := h.v12 n hpt hact
    have hor : LI.mu (Localization.AtPrime n) (logVerticalFamily st vert n) = 1 ∨
        LI.weights (Localization.AtPrime n) (logVerticalFamily st vert n) ≠ 0 := by
      rcases (LI.one_le_mu _ _ hLn).eq_or_lt with h1 | h1
      · exact Or.inl h1.symm
      · exact Or.inr (logPhaseOneQs1_weights_ne_zero LI st vert h.s1 h.v12 h.v3 n hpt hact h1)
    obtain ⟨g, hgn, hg⟩ := LI.gen st.algebra hB
      (fun j : {j : Fin r // j ∈ vert ∧ st.tauElem j ∈ n} => st.tauElem j.1) n (fun j => j.2.2)
      hLn hor
    obtain ⟨g', hg'⟩ : ∃ g' : st.algebra, g' = g *
        ∏ j ∈ vert.filter (fun j => st.tauElem j ∉ n), st.tauElem j := ⟨_, rfl⟩
    have hg'n : g' ∉ n := by
      have : g' ∈ n.primeCompl := hg' ▸ n.primeCompl.mul_mem hgn
        (n.primeCompl.prod_mem fun j hj => (Finset.mem_filter.1 hj).2)
      exact this
    obtain ⟨q, hqS, hnq, hg'q⟩ : ∃ q ∈ logPhaseOneSigma LI st vert io₀ ep₀, n ≤ q ∧ g' ∉ q := by
      by_contra hc
      push Not at hc
      exact hg'n (logPhaseOneQs1_mem_of_forall _ hprimes n hn g' hc)
    obtain ⟨hqp, hqpt, hqact, hqio, hqep⟩ := hqS
    have hgq : g ∉ q := fun hm => hg'q (by rw [hg']; exact Ideal.mul_mem_right _ _ hm)
    have hτ : ∀ j ∈ vert, st.tauElem j ∈ q → st.tauElem j ∈ n := by
      intro j hj hjq
      by_contra hjn
      have hmem : j ∈ vert.filter (fun j => st.tauElem j ∉ n) := Finset.mem_filter.2 ⟨hj, hjn⟩
      obtain ⟨c, hc⟩ : st.tauElem j ∣
          ∏ i ∈ vert.filter (fun j => st.tauElem j ∉ n), st.tauElem i :=
        Finset.dvd_prod_of_mem _ hmem
      apply hg'q
      rw [hg', hc]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hjq)
    have hiff : ∀ j, (j ∈ vert ∧ st.tauElem j ∈ q) ↔ (j ∈ vert ∧ st.tauElem j ∈ n) :=
      fun j => ⟨fun h => ⟨h.1, hτ j h.1 h.2⟩, fun h => ⟨h.1, hnq h.2⟩⟩
    obtain ⟨hLq, -⟩ := h.v12 q hqpt hqact
    have hLLqE : LogLocal p₀ d (Localization.AtPrime q)
        (fun j : {j : Fin r // j ∈ vert ∧ st.tauElem j ∈ n} =>
          algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j.1)) :=
      logPhaseOneFinite_logLocal_equiv _ _ (Equiv.subtypeEquivRight fun j => (hiff j).symm)
        (fun _ => rfl) hLq
    have heq := hg q hnq hgq hLLqE
    obtain ⟨hmu, hval⟩ := logPhaseOneFinite_io_equiv LI _
      (fun j : {j : Fin r // j ∈ vert ∧ st.tauElem j ∈ n} =>
          algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j.1))
      (Equiv.subtypeEquivRight fun j => (hiff j).symm) (fun _ => rfl) hLq
    have hioqn : LI.io (Localization.AtPrime q) (logVerticalFamily st vert q) =
        LI.io (Localization.AtPrime n) (logVerticalFamily st vert n) := by
      show logIoValue (LI.mu _ (logVerticalFamily st vert q)) (LI.val _ (logVerticalFamily st vert q)) =
        logIoValue (LI.mu _ (logVerticalFamily st vert n)) (LI.val _ (logVerticalFamily st vert n))
      rw [← hmu, ← hval]
      exact heq
    have hmq := logPhaseOneQs1_mu_of_io LI st vert io₀ h q hqp hqio
    have hwq := logPhaseOneQs1_weights_ne_zero LI st vert h.s1 h.v12 h.v3 q hqpt hqact hmq
    obtain ⟨-, hcmp⟩ := logPhaseOneQs1_compare LI st vert n q hnq hLq hLn hact
    obtain ⟨hI, hE⟩ := hcmp hmq hwq
    obtain ⟨-, hep⟩ := hE (hI.1 hioqn.symm)
    exact ⟨hnp, hpt, hact, hioqn.symm.trans hqio, hep.trans hqep⟩
  refine ⟨hmin, fun q => ⟨fun hq => ⟨hq.1, hq.2.1, hq.2.2.1, sInf_le hq⟩, ?_⟩⟩
  rintro ⟨hp, hpt, hact, hsq⟩
  obtain ⟨n, hn, hnq⟩ := Ideal.exists_minimalPrimes_le hsq
  obtain ⟨hnp, hnpt, hnact, hnio, hnep⟩ := hmin n hn
  obtain ⟨hLq, -⟩ := h.v12 q hpt hact
  obtain ⟨hLn, -⟩ := h.v12 n hnpt hnact
  obtain ⟨hle, hcmp⟩ := logPhaseOneQs1_compare LI st vert n q hnq hLq hLn hnact
  have hqio : logIoAt LI st vert q hp = io₀ :=
    le_antisymm (hle.trans (le_of_eq hnio)) (h.le_io q hp hpt hact)
  have hmq := logPhaseOneQs1_mu_of_io LI st vert io₀ h q hp hqio
  have hwq := logPhaseOneQs1_weights_ne_zero LI st vert h.s1 h.v12 h.v3 q hpt hact hmq
  obtain ⟨hI, hE⟩ := hcmp hmq hwq
  obtain ⟨-, hep⟩ := hE (hI.1 (hnio.trans hqio.symm))
  exact ⟨hp, hpt, hact, hqio, hep.symm.trans hnep⟩

private theorem logPhaseOneQs1_isHomogeneous_centreIdeal (h : LogPhaseOneSetting LI st vert io₀)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    IsHomogeneousIdealOf (logPhaseOneCentreIdeal LI st vert io₀ ep₀ a) := by
  have _ := h.noetherian
  unfold logPhaseOneCentreIdeal
  refine gradedSub_iInf_isHomogeneous _ fun n => gradedSub_iInf_isHomogeneous _ fun hn => ?_
  obtain ⟨hnp, hnpt, hnact, hnio, -⟩ := (logPhaseOneQs1_structure LI st vert io₀ ep₀ h).1 hn
  obtain ⟨hLn, -⟩ := h.v12 n hnpt hnact
  have hmn := logPhaseOneQs1_mu_of_io LI st vert io₀ h n hnp hnio
  exact logPhaseOneQs1_isHomogeneous_comap_ideal LI st vert n hnpt.2.1 hLn hmn
    (logPhaseOneQs1_weights_ne_zero LI st vert h.s1 h.v12 h.v3 n hnpt hnact hmn) ha ha'

theorem logPhaseOne_sigma (h : LogPhaseOneSetting LI st vert io₀) :
    (logPhaseOneSigmaIdeal LI st vert io₀ ep₀).minimalPrimes ⊆ logPhaseOneSigma LI st vert io₀ ep₀ ∧
      (∀ q : Ideal st.algebra, q ∈ logPhaseOneSigma LI st vert io₀ ep₀ ↔
        (q.IsPrime ∧ st.IsPoint q ∧ (∃ j ∈ vert, st.tauElem j ∈ q) ∧
          logPhaseOneSigmaIdeal LI st vert io₀ ep₀ ≤ q)) ∧
      ∀ a : ℝ, 0 < a → a ≤ 1 → IsHomogeneousIdealOf (logPhaseOneCentreIdeal LI st vert io₀ ep₀ a) := by
  obtain ⟨h1, h2⟩ := logPhaseOneQs1_structure LI st vert io₀ ep₀ h
  exact ⟨h1, h2, fun a ha ha' => logPhaseOneQs1_isHomogeneous_centreIdeal LI st vert io₀ ep₀ h ha ha'⟩

private theorem logPhaseOneQs1_mem_centreIdeal_iff {a : ℝ} (x : st.algebra) :
    x ∈ logPhaseOneCentreIdeal LI st vert io₀ ep₀ a ↔
      ∀ (n : Ideal st.algebra) [n.IsPrime],
        n ∈ (logPhaseOneSigmaIdeal LI st vert io₀ ep₀).minimalPrimes →
        algebraMap st.algebra (Localization.AtPrime n) x ∈
          LI.ideal (Localization.AtPrime n) (logVerticalFamily st vert n) a := by
  simp only [logPhaseOneCentreIdeal, Submodule.mem_iInf, Ideal.mem_comap]
  exact ⟨fun h n _ hn => h n hn, fun h n hn => @h n hn.1.1 hn⟩

set_option maxHeartbeats 1000000 in
private theorem logPhaseOneQs1_centre_comap (h : LogPhaseOneSetting LI st vert io₀)
    (q : Ideal st.algebra) [hq : q.IsPrime] (hqS : q ∈ logPhaseOneSigma LI st vert io₀ ep₀) :
    (LI.centre (Localization.AtPrime q) (logVerticalFamily st vert q)).comap
        (algebraMap st.algebra (Localization.AtPrime q)) ∈ logPhaseOneSigma LI st vert io₀ ep₀ ∧
    (LI.centre (Localization.AtPrime q) (logVerticalFamily st vert q)).comap
        (algebraMap st.algebra (Localization.AtPrime q)) ∈
          (logPhaseOneSigmaIdeal LI st vert io₀ ep₀).minimalPrimes ∧
    (∀ n ∈ (logPhaseOneSigmaIdeal LI st vert io₀ ep₀).minimalPrimes, n ≤ q →
      n = (LI.centre (Localization.AtPrime q) (logVerticalFamily st vert q)).comap
        (algebraMap st.algebra (Localization.AtPrime q))) ∧
    ∀ (hP : ((LI.centre (Localization.AtPrime q) (logVerticalFamily st vert q)).comap
        (algebraMap st.algebra (Localization.AtPrime q))).IsPrime) (a : ℝ), 0 < a → a ≤ 1 →
      haveI := hP
      (LI.ideal (Localization.AtPrime ((LI.centre (Localization.AtPrime q)
          (logVerticalFamily st vert q)).comap (algebraMap st.algebra (Localization.AtPrime q))))
          (logVerticalFamily st vert ((LI.centre (Localization.AtPrime q)
            (logVerticalFamily st vert q)).comap (algebraMap st.algebra (Localization.AtPrime q))))
            a).comap (algebraMap st.algebra _) =
        (LI.ideal (Localization.AtPrime q) (logVerticalFamily st vert q) a).comap
          (algebraMap st.algebra (Localization.AtPrime q)) := by
  have _ := h.noetherian
  have _ : Algebra.FiniteType R st.algebra := (Subalgebra.fg_iff_finiteType _).1 h.s1
  have _ : IsNoetherianRing st.algebra := Algebra.FiniteType.isNoetherianRing R st.algebra
  obtain ⟨hmin, -⟩ := logPhaseOneQs1_structure LI st vert io₀ ep₀ h
  have hqS' := hqS
  obtain ⟨hqp, hqpt, hqact, hqio, hqep⟩ := hqS'
  obtain ⟨hLq, -⟩ := h.v12 q hqpt hqact
  have hmq := logPhaseOneQs1_mu_of_io LI st vert io₀ h q hqp hqio
  have hwq := logPhaseOneQs1_weights_ne_zero LI st vert h.s1 h.v12 h.v3 q hqpt hqact hmq
  obtain ⟨hcp, hcent, -, -⟩ := LI.delta _ _ hLq hmq hwq
  set Pq := (LI.centre (Localization.AtPrime q) (logVerticalFamily st vert q)).comap
    (algebraMap st.algebra (Localization.AtPrime q)) with hPqdef
  have hPp : Pq.IsPrime := Ideal.comap_isPrime _ _
  have hPh : IsHomogeneousIdealOf Pq := by
    obtain ⟨h1, h2⟩ := logPhaseOneQs1_ideal_le_centre LI _ hLq hmq hwq one_pos le_rfl
    have hrad : LI.centre (Localization.AtPrime q) (logVerticalFamily st vert q) =
        (LI.ideal (Localization.AtPrime q) (logVerticalFamily st vert q) 1).radical :=
      le_antisymm h2 ((Ideal.IsPrime.radical_le_iff hcp).2 h1)
    rw [hPqdef, hrad, Ideal.comap_radical]
    exact phaseOneA_isHomogeneous_radical st.algebra_isGraded
      (logPhaseOneQs1_isHomogeneous_comap_ideal LI st vert q hqpt.2.1 hLq hmq hwq one_pos le_rfl)
  have hPq : Pq ≤ q := logPhaseOneQs1_comap_le st q _
  have hPpt : st.IsPoint Pq := ⟨hPp, hPh, degreeSet_antitone hPq hqpt.2.2⟩
  have hPact : ∃ j ∈ vert, st.tauElem j ∈ Pq := by
    obtain ⟨i, hi⟩ : ∃ i, LI.weights (Localization.AtPrime q) (logVerticalFamily st vert q) i ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hwq (funext hc)
    have hpos : 0 < LI.weights (Localization.AtPrime q) (logVerticalFamily st vert q) i :=
      lt_of_le_of_ne (LI.weights_nonneg_le _ _ hLq i).1 (Ne.symm hi)
    exact ⟨i.1, i.2.1, (hcent i).2 hpos⟩
  obtain ⟨hLP, -⟩ := h.v12 Pq hPpt hPact
  have hmap : LI.centre (Localization.AtPrime q) (logVerticalFamily st vert q) ≤
      Pq.map (algebraMap st.algebra (Localization.AtPrime q)) :=
    (IsLocalization.map_under q.primeCompl (Localization.AtPrime q) _).symm.le
  obtain ⟨-, hcmp⟩ := logPhaseOneQs1_compare LI st vert Pq q hPq hLq hLP hPact
  obtain ⟨hI, hE⟩ := hcmp hmq hwq
  obtain ⟨hJP, hep⟩ := hE hmap
  have hPS : Pq ∈ logPhaseOneSigma LI st vert io₀ ep₀ :=
    ⟨hPp, hPpt, hPact, (hI.2 hmap).trans hqio, hep.trans hqep⟩
  have huniq : ∀ n ∈ (logPhaseOneSigmaIdeal LI st vert io₀ ep₀).minimalPrimes, n ≤ q → n = Pq := by
    intro n hn hnq
    obtain ⟨hnp, hnpt, hnact, hnio, -⟩ := hmin hn
    obtain ⟨hLn, -⟩ := h.v12 n hnpt hnact
    obtain ⟨-, hcmpn⟩ := logPhaseOneQs1_compare LI st vert n q hnq hLq hLn hnact
    have hcen := ((hcmpn hmq hwq).1).1 (hnio.trans hqio.symm)
    have hPn : Pq ≤ n := by
      intro x hx
      have hc : (n.map (algebraMap st.algebra (Localization.AtPrime q))).comap
          (algebraMap st.algebra (Localization.AtPrime q)) = n :=
        IsLocalization.under_map_of_isPrime_disjoint q.primeCompl _ hnp
          (Set.disjoint_left.2 fun y hy hyn => hy (hnq hyn))
      have := Ideal.mem_comap.2 (hcen hx)
      rwa [hc] at this
    exact le_antisymm (hn.2 ⟨hPp, sInf_le hPS⟩ hPn) hPn
  refine ⟨hPS, ?_, huniq, fun _ a ha ha' => hJP a ha ha'⟩
  obtain ⟨n, hn, hnP⟩ := Ideal.exists_minimalPrimes_le
    (sInf_le hPS : logPhaseOneSigmaIdeal LI st vert io₀ ep₀ ≤ Pq)
  rwa [huniq n hn (hnP.trans hPq)] at hn

private theorem logPhaseOneQs1_pow_mem (h : LogPhaseOneSetting LI st vert io₀) {a : ℝ} (ha : 0 < a)
    (ha' : a ≤ 1) (n : Ideal st.algebra) [n.IsPrime]
    (hn : n ∈ (logPhaseOneSigmaIdeal LI st vert io₀ ep₀).minimalPrimes) (x : st.algebra)
    (hx : x ∈ n) : ∃ K : ℕ, algebraMap st.algebra (Localization.AtPrime n) (x ^ K) ∈
      LI.ideal (Localization.AtPrime n) (logVerticalFamily st vert n) a := by
  have _ := h.noetherian
  have hnS := (logPhaseOneQs1_structure LI st vert io₀ ep₀ h).1 hn
  obtain ⟨-, -, huniq, -⟩ := logPhaseOneQs1_centre_comap LI st vert io₀ ep₀ h n hnS
  have hPn := huniq n hn le_rfl
  obtain ⟨hnp, hnpt, hnact, hnio, -⟩ := hnS
  obtain ⟨hLn, -⟩ := h.v12 n hnpt hnact
  have hmn := logPhaseOneQs1_mu_of_io LI st vert io₀ h n hnp hnio
  have hwn := logPhaseOneQs1_weights_ne_zero LI st vert h.s1 h.v12 h.v3 n hnpt hnact hmn
  have hxc : algebraMap st.algebra (Localization.AtPrime n) x ∈
      LI.centre (Localization.AtPrime n) (logVerticalFamily st vert n) := by
    have : x ∈ (LI.centre (Localization.AtPrime n) (logVerticalFamily st vert n)).comap
        (algebraMap st.algebra _) := by
      rw [← hPn]
      exact hx
    exact this
  obtain ⟨K, hK⟩ := (logPhaseOneQs1_ideal_le_centre LI _ hLn hmn hwn ha ha').2 hxc
  exact ⟨K, by rw [map_pow]; exact hK⟩

private theorem logPhaseOneQs1_exists_mem_notMem (h : LogPhaseOneSetting LI st vert io₀) {a : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1) (n : Ideal st.algebra) [n.IsPrime]
    (hn : n ∈ (logPhaseOneSigmaIdeal LI st vert io₀ ep₀).minimalPrimes) (q : Ideal st.algebra)
    [q.IsPrime] (hnq : ¬ n ≤ q) : ∃ u : st.algebra, u ∉ q ∧
      algebraMap st.algebra (Localization.AtPrime n) u ∈
        LI.ideal (Localization.AtPrime n) (logVerticalFamily st vert n) a := by
  obtain ⟨x, hxn, hxq⟩ := Set.not_subset.1 hnq
  obtain ⟨K, hK⟩ := logPhaseOneQs1_pow_mem LI st vert io₀ ep₀ h ha ha' n hn x hxn
  exact ⟨x ^ K, fun h => hxq (Ideal.IsPrime.mem_of_pow_mem ‹_› K h), hK⟩

set_option maxHeartbeats 1000000 in
private theorem logPhaseOneQs1_map_points (h : LogPhaseOneSetting LI st vert io₀)
    (q : Ideal st.algebra) [q.IsPrime] (hq : st.IsPoint q) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    (q ∈ logPhaseOneSigma LI st vert io₀ ep₀ →
      (logPhaseOneCentreIdeal LI st vert io₀ ep₀ a).map
          (algebraMap st.algebra (Localization.AtPrime q)) =
        LI.ideal (Localization.AtPrime q) (logVerticalFamily st vert q) a) ∧
    (q ∉ logPhaseOneSigma LI st vert io₀ ep₀ →
      (logPhaseOneCentreIdeal LI st vert io₀ ep₀ a).map
          (algebraMap st.algebra (Localization.AtPrime q)) = ⊤) := by
  classical
  have _ := h.noetherian
  have _ : Algebra.FiniteType R st.algebra := (Subalgebra.fg_iff_finiteType _).1 h.s1
  have _ : IsNoetherianRing st.algebra := Algebra.FiniteType.isNoetherianRing R st.algebra
  set s := logPhaseOneSigmaIdeal LI st vert io₀ ep₀ with hs
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing st.algebra s
  obtain ⟨hmin, hiffS⟩ := logPhaseOneQs1_structure LI st vert io₀ ep₀ h
  refine ⟨fun hqS => ?_, fun hqS => ?_⟩
  · obtain ⟨hPS, hPmin, huniq, hJPall⟩ := logPhaseOneQs1_centre_comap LI st vert io₀ ep₀ h q hqS
    set Pq := (LI.centre (Localization.AtPrime q) (logVerticalFamily st vert q)).comap
      (algebraMap st.algebra (Localization.AtPrime q)) with hPqdef
    have hPp : Pq.IsPrime := hPS.1
    have hJP := hJPall hPp a ha ha'
    have hex : ∀ n, n ∈ s.minimalPrimes → n ≠ Pq → ∃ u : st.algebra, u ∉ q ∧
        ∀ _ : n.IsPrime, algebraMap st.algebra (Localization.AtPrime n) u ∈
          LI.ideal (Localization.AtPrime n) (logVerticalFamily st vert n) a := by
      intro n hn hne
      have := hn.1.1
      obtain ⟨u, hu1, hu2⟩ := logPhaseOneQs1_exists_mem_notMem LI st vert io₀ ep₀ h ha ha' n hn q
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
        LI.ideal (Localization.AtPrime q) (logVerticalFamily st vert q) a →
        u * x ∈ logPhaseOneCentreIdeal LI st vert io₀ ep₀ a := by
      intro x hx
      rw [logPhaseOneQs1_mem_centreIdeal_iff]
      intro n _ hn
      by_cases hnP : n = Pq
      · subst hnP
        have hx' : x ∈ (LI.ideal (Localization.AtPrime Pq) (logVerticalFamily st vert Pq) a).comap
            (algebraMap st.algebra (Localization.AtPrime Pq)) := by
          rw [hJP]
          exact hx
        rw [map_mul]
        exact Ideal.mul_mem_left _ _ hx'
      · have hmem : n ∈ hfin.toFinset.erase Pq :=
          Finset.mem_erase.2 ⟨hnP, hfin.mem_toFinset.2 hn⟩
        rw [hu_def, ← Finset.mul_prod_erase _ _ hmem, mul_assoc, map_mul]
        exact Ideal.mul_mem_right _ _ ((hg n hn hnP).2 ‹_›)
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      have h1 := (logPhaseOneQs1_mem_centreIdeal_iff LI st vert io₀ ep₀ x).1 hx Pq hPmin
      have h2 : x ∈ (LI.ideal (Localization.AtPrime Pq) (logVerticalFamily st vert Pq) a).comap
          (algebraMap st.algebra (Localization.AtPrime Pq)) := h1
      rw [hJP] at h2
      exact h2
    · intro z hz
      obtain ⟨⟨x, t⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl z
      have hx : algebraMap st.algebra (Localization.AtPrime q) x ∈
          LI.ideal (Localization.AtPrime q) (logVerticalFamily st vert q) a := by
        rw [← IsLocalization.mk'_spec (Localization.AtPrime q) x t]
        exact Ideal.mul_mem_right _ _ hz
      have h1 := Ideal.mem_map_of_mem (algebraMap st.algebra (Localization.AtPrime q)) (key x hx)
      rw [map_mul] at h1
      have h2 := (Ideal.unit_mul_mem_iff_mem _
        (IsLocalization.map_units (Localization.AtPrime q) (⟨u, hu⟩ : q.primeCompl))).1 h1
      show IsLocalization.mk' (Localization.AtPrime q) x t ∈ _
      rw [IsLocalization.mk'_eq_mul_mk'_one]
      exact Ideal.mul_mem_right _ _ h2
  · have hall : ∀ n ∈ s.minimalPrimes, ¬ n ≤ q := by
      intro n hn hnq
      obtain ⟨-, -, ⟨j, hj, hjn⟩, -, -⟩ := hmin hn
      exact hqS ((hiffS q).2 ⟨‹_›, hq, ⟨j, hj, hnq hjn⟩, hn.1.2.trans hnq⟩)
    have hex : ∀ n, n ∈ s.minimalPrimes → ∃ u : st.algebra, u ∉ q ∧
        ∀ _ : n.IsPrime, algebraMap st.algebra (Localization.AtPrime n) u ∈
          LI.ideal (Localization.AtPrime n) (logVerticalFamily st vert n) a := by
      intro n hn
      have := hn.1.1
      obtain ⟨u, hu1, hu2⟩ :=
        logPhaseOneQs1_exists_mem_notMem LI st vert io₀ ep₀ h ha ha' n hn q (hall n hn)
      exact ⟨u, hu1, fun _ => hu2⟩
    choose! g hg using hex
    set u := ∏ n ∈ hfin.toFinset, g n with hu_def
    have hu : u ∉ q := by
      intro hmem
      obtain ⟨n, hnF, hn'⟩ := Ideal.IsPrime.prod_mem_iff.1 hmem
      exact (hg n (hfin.mem_toFinset.1 hnF)).1 hn'
    have huC : u ∈ logPhaseOneCentreIdeal LI st vert io₀ ep₀ a := by
      rw [logPhaseOneQs1_mem_centreIdeal_iff]
      intro n _ hn
      rw [hu_def, ← Finset.mul_prod_erase _ _ (hfin.mem_toFinset.2 hn), map_mul]
      exact Ideal.mul_mem_right _ _ ((hg n hn).2 ‹_›)
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ huC)
      (IsLocalization.map_units (Localization.AtPrime q) (⟨u, hu⟩ : q.primeCompl))

private theorem logPhaseOneQs1_not_le (h : LogPhaseOneSetting LI st vert io₀) (Z : Set (Ideal R))
    (hS4 : st.S4 Z) (hZ : ∀ x ∈ Z, ∀ y : Ideal R, y.IsPrime → y ≤ x → y ∈ Z)
    (hreg : ∀ x ∈ Z, ∃ _ : x.IsPrime, IsRegularLocalRing (Localization.AtPrime x)) {a : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1) :
    ∀ x ∈ Z, ¬ (logPhaseOneCentreIdeal LI st vert io₀ ep₀ a).comap (algebraMap R st.algebra) ≤ x := by
  classical
  intro x hx
  obtain ⟨hxp, -⟩ := hreg x hx
  have _ := h.noetherian
  have _ : Algebra.FiniteType R st.algebra := (Subalgebra.fg_iff_finiteType _).1 h.s1
  have _ : IsNoetherianRing st.algebra := Algebra.FiniteType.isNoetherianRing R st.algebra
  set s := logPhaseOneSigmaIdeal LI st vert io₀ ep₀ with hs
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing st.algebra s
  obtain ⟨hmin, -⟩ := logPhaseOneQs1_structure LI st vert io₀ ep₀ h
  have hex : ∀ n, n ∈ s.minimalPrimes → ∃ b : R, b ∉ x ∧ ∃ K : ℕ, ∀ _ : n.IsPrime,
      algebraMap st.algebra (Localization.AtPrime n) (algebraMap R st.algebra (b ^ K)) ∈
        LI.ideal (Localization.AtPrime n) (logVerticalFamily st vert n) a := by
    intro n hn
    have : n.IsPrime := hn.1.1
    obtain ⟨-, -, ⟨j, -, hjn⟩, -, -⟩ := hmin hn
    have hnot : ¬ n.comap (algebraMap R st.algebra) ≤ x := by
      intro hyx
      have hyZ := hZ x hx _ inferInstance hyx
      obtain ⟨c, hcJ, hcy⟩ := Set.not_subset.1 (hS4 _ hyZ (-(Pi.single j 1)))
      have hm : Laurent.monomial (-(Pi.single j 1)) c ∈ st.algebra := trivialFibre_monomial_mem st hcJ
      apply hcy
      have heq : algebraMap R st.algebra c = st.tauElem j * ⟨_, hm⟩ := by
        apply Subtype.ext
        show algebraMap R (Laurent R r) c = Laurent.tau j * Laurent.monomial (-(Pi.single j 1)) c
        simp only [Laurent.tau, Laurent.monomial, AddMonoidAlgebra.single_mul_single,
          add_neg_cancel, one_mul, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
          Algebra.algebraMap_self, RingHom.id_apply]
      show algebraMap R st.algebra c ∈ n
      rw [heq]
      exact Ideal.mul_mem_right _ _ hjn
    obtain ⟨b, hbn, hbx⟩ := Set.not_subset.1 hnot
    obtain ⟨K, hK⟩ := logPhaseOneQs1_pow_mem LI st vert io₀ ep₀ h ha ha' n hn _ hbn
    exact ⟨b, hbx, K, fun _ => by rw [map_pow]; exact hK⟩
  choose! b hb K hK using hex
  set u := ∏ n ∈ hfin.toFinset, b n ^ K n with hu
  have hux : u ∉ x := by
    intro hmem
    obtain ⟨n, hnF, hn'⟩ := Ideal.IsPrime.prod_mem_iff.1 hmem
    exact hb n (hfin.mem_toFinset.1 hnF) (hxp.mem_of_pow_mem _ hn')
  have huC : algebraMap R st.algebra u ∈ logPhaseOneCentreIdeal LI st vert io₀ ep₀ a := by
    rw [logPhaseOneQs1_mem_centreIdeal_iff]
    intro n _ hn
    rw [hu, ← Finset.mul_prod_erase _ _ (hfin.mem_toFinset.2 hn), map_mul, map_mul]
    exact Ideal.mul_mem_right _ _ (hK n hn ‹_›)
  exact fun hle' => hux (hle' huC)

private theorem logPhaseOneQs1_mem_ideal_sSup {O : Type u} [CommRing O] [IsLocalRing O] {ι : Type}
    [Fintype ι] (e : ι → O) (hL : LogLocal p₀ d O e) (hmu : 1 < LI.mu O e)
    (hw : LI.weights O e ≠ 0) (t : O)
    (hpos : 0 < sSup {a : ℝ | 0 < a ∧ a ≤ 1 ∧ t ∈ LI.ideal O e a}) :
    t ∈ LI.ideal O e (sSup {a : ℝ | 0 < a ∧ a ≤ 1 ∧ t ∈ LI.ideal O e a}) := by
  obtain ⟨m, na, f, x, Y, u, w, hlift, hind⟩ := LI.lift O e hL hmu hw
  have hlift' := hlift
  obtain ⟨-, -, -, hid, -, -⟩ := hlift'
  obtain ⟨hdε, hdw⟩ := LI.den_spec O e hL hmu hw
  have hDpos : 0 < LI.den (LI.val O e) := LI.den_pos _
  have hDR : (0 : ℝ) < LI.den (LI.val O e) := by exact_mod_cast hDpos
  have hI : ∀ r : ℝ, 0 < r → r ≤ 1 → LI.ideal O e r =
      LI.ideal O e (((⌈r * LI.den (LI.val O e)⌉ : ℤ) : ℝ) / LI.den (LI.val O e)) := by
    intro r hr hr1
    obtain ⟨k, hk0, hkD, hk⟩ := logPhaseOneFinite_ceil _ hDpos r hr hr1
    have hk' : (0 : ℝ) < ((⌈r * LI.den (LI.val O e)⌉ : ℤ) : ℝ) / LI.den (LI.val O e) := by
      rw [hk]
      exact div_pos (by exact_mod_cast hk0) hDR
    have hk1 : ((⌈r * LI.den (LI.val O e)⌉ : ℤ) : ℝ) / LI.den (LI.val O e) ≤ 1 := by
      rw [hk, div_le_one hDR]
      exact_mod_cast hkD
    rw [hid r hr hr1, hid _ hk' hk1, logPhaseOneFinite_monomialIdeal_ceil Y w e (LI.weights O e)
      _ hDpos (hdw m na f x Y u w hlift hind) hdε r]
  obtain ⟨k, hkD, hσ⟩ := logPhaseOneFinite_sSup (LI.ideal O e) t _ hDpos hI
  have hne : {a : ℝ | 0 < a ∧ a ≤ 1 ∧ t ∈ LI.ideal O e a}.Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty] at hc
    rw [hc, Real.sSup_empty] at hpos
    exact lt_irrefl _ hpos
  have hbdd : BddAbove {a : ℝ | 0 < a ∧ a ≤ 1 ∧ t ∈ LI.ideal O e a} := ⟨1, fun a ha => ha.2.1⟩
  have hlt : ((k : ℝ) - 1) / LI.den (LI.val O e) <
      sSup {a : ℝ | 0 < a ∧ a ≤ 1 ∧ t ∈ LI.ideal O e a} := by
    rw [hσ]
    exact (div_lt_div_iff_of_pos_right hDR).2 (by linarith)
  obtain ⟨a, haS, hal⟩ := exists_lt_of_lt_csSup hne hlt
  have hale : a ≤ (k : ℝ) / LI.den (LI.val O e) := hσ ▸ le_csSup hbdd haS
  have hceil : ⌈a * LI.den (LI.val O e)⌉ = (k : ℤ) := by
    rw [Int.ceil_eq_iff]
    rw [div_lt_iff₀ hDR] at hal
    rw [le_div_iff₀ hDR] at hale
    push_cast
    constructor <;> linarith
  obtain ⟨ha0, ha1, hta⟩ := haS
  rw [hσ]
  have := hI a ha0 ha1
  rw [hceil] at this
  push_cast at this
  rw [← this]
  exact hta

private theorem logPhaseOneQs1_tau_mem (h : LogPhaseOneSetting LI st vert io₀) (j : Fin r)
    (hjv : j ∉ vert) (hj : 0 < ep₀ j) :
    st.tauElem j ∈ logPhaseOneCentreIdeal LI st vert io₀ ep₀ (ep₀ j) := by
  have _ := h.noetherian
  obtain ⟨hmin, -⟩ := logPhaseOneQs1_structure LI st vert io₀ ep₀ h
  rw [logPhaseOneQs1_mem_centreIdeal_iff]
  intro n _ hn
  obtain ⟨hnp, hnpt, hnact, hnio, hnep⟩ := hmin hn
  obtain ⟨hLn, -⟩ := h.v12 n hnpt hnact
  have hmn := logPhaseOneQs1_mu_of_io LI st vert io₀ h n hnp hnio
  have hwn := logPhaseOneQs1_weights_ne_zero LI st vert h.s1 h.v12 h.v3 n hnpt hnact hmn
  have hep : logEpAt LI st vert n hnp j = ep₀ j := congrFun hnep j
  have hsup : logEpAt LI st vert n hnp j = sSup {a : ℝ | 0 < a ∧ a ≤ 1 ∧
      algebraMap st.algebra (Localization.AtPrime n) (st.tauElem j) ∈
        LI.ideal (Localization.AtPrime n) (logVerticalFamily st vert n) a} := by
    unfold logEpAt
    rw [dif_neg (fun h => hjv h.1), if_neg hjv]
  rw [← hep, hsup]
  refine logPhaseOneQs1_mem_ideal_sSup LI _ hLn hmn hwn _ ?_
  rw [← hsup, hep]
  exact hj

theorem logPhaseOne_map_centreIdeal (h : LogPhaseOneSetting LI st vert io₀)
    (hne : (logPhaseOneSigma LI st vert io₀ ep₀).Nonempty) :
    (∀ (q : Ideal st.algebra) [q.IsPrime], st.IsPoint q → ∀ a : ℝ, 0 < a → a ≤ 1 →
      (q ∈ logPhaseOneSigma LI st vert io₀ ep₀ →
        (logPhaseOneCentreIdeal LI st vert io₀ ep₀ a).map
            (algebraMap st.algebra (Localization.AtPrime q)) =
          LI.ideal (Localization.AtPrime q) (logVerticalFamily st vert q) a) ∧
      (q ∉ logPhaseOneSigma LI st vert io₀ ep₀ →
        (logPhaseOneCentreIdeal LI st vert io₀ ep₀ a).map
            (algebraMap st.algebra (Localization.AtPrime q)) = ⊤)) ∧
    (∀ (Z : Set (Ideal R)), st.S4 Z → (∀ x ∈ Z, ∀ y : Ideal R, y.IsPrime → y ≤ x → y ∈ Z) →
      (∀ x ∈ Z, ∃ _ : x.IsPrime, IsRegularLocalRing (Localization.AtPrime x)) →
      ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ x ∈ Z,
        ¬ (logPhaseOneCentreIdeal LI st vert io₀ ep₀ a).comap (algebraMap R st.algebra) ≤ x) ∧
    ∀ j, j ∉ vert → 0 < ep₀ j → st.tauElem j ∈ logPhaseOneCentreIdeal LI st vert io₀ ep₀ (ep₀ j) := by
  exact ⟨fun q _ hq _ ha ha' => logPhaseOneQs1_map_points LI st vert io₀ ep₀ h q hq ha ha',
    fun Z hS4 hZ hreg _ ha ha' => logPhaseOneQs1_not_le LI st vert io₀ ep₀ h Z hS4 hZ hreg ha ha',
    fun j hjv hj => logPhaseOneQs1_tau_mem LI st vert io₀ ep₀ h j hjv hj⟩

section LogFiltrationQs2

variable {A : Type*} [CommRing A] {nQ : ℕ} (vQ : Finset (Fin nQ)) (G : ℝ → Ideal A) (T : Fin nQ → A)
  (ε : Fin nQ → ℝ)

private theorem logPhaseOneQs2_term_le {a : ℝ} {m : ℕ} (b : Fin m → ℝ) (γ : Fin nQ → ℕ)
    (hb : ∀ i, 0 < b i ∧ b i ≤ 1) (hγ : ∀ j, γ j ≠ 0 → j ∈ vQ)
    (ha : a ≤ ∑ i, b i + ∑ j, (γ j : ℝ) * ε j) :
    (∏ i, G (b i)) * Ideal.span {∏ j, T j ^ γ j} ≤ logGeneratedFiltration vQ G T ε a :=
  le_iSup_of_le m (le_iSup_of_le b (le_iSup_of_le γ (le_iSup_of_le ⟨hb, hγ, ha⟩ le_rfl)))

private theorem logPhaseOneQs2_le_iff (a : ℝ) (J : Ideal A) :
    logGeneratedFiltration vQ G T ε a ≤ J ↔
      ∀ (m : ℕ) (b : Fin m → ℝ) (γ : Fin nQ → ℕ), (∀ i, 0 < b i ∧ b i ≤ 1) →
        (∀ j, γ j ≠ 0 → j ∈ vQ) → a ≤ ∑ i, b i + ∑ j, (γ j : ℝ) * ε j →
          (∏ i, G (b i)) * Ideal.span {∏ j, T j ^ γ j} ≤ J := by
  simp only [logGeneratedFiltration, iSup_le_iff, and_imp]

private theorem logPhaseOneQs2_eq_top {a : ℝ} (ha : a ≤ 0) :
    logGeneratedFiltration vQ G T ε a = ⊤ := by
  refine eq_top_iff.2 ?_
  have := logPhaseOneQs2_term_le vQ G T ε (m := 0) (a := a) Fin.elim0 0 (fun i => i.elim0)
    (fun j h => absurd rfl h) (by simpa using ha)
  simpa using this

private theorem logPhaseOneQs2_antitone {a a' : ℝ} (h : a ≤ a') :
    logGeneratedFiltration vQ G T ε a' ≤ logGeneratedFiltration vQ G T ε a := by
  rw [logPhaseOneQs2_le_iff]
  intro m b γ hb hγ hs
  exact logPhaseOneQs2_term_le vQ G T ε b γ hb hγ (h.trans hs)

private theorem logPhaseOneQs2_mul (a a' : ℝ) :
    logGeneratedFiltration vQ G T ε a * logGeneratedFiltration vQ G T ε a' ≤
      logGeneratedFiltration vQ G T ε (a + a') := by
  have hR := fun (m : ℕ) (b : Fin m → ℝ) (γ : Fin nQ → ℕ) (hb : ∀ i, 0 < b i ∧ b i ≤ 1)
      (hγ : ∀ j, γ j ≠ 0 → j ∈ vQ) (ha : a + a' ≤ ∑ i, b i + ∑ j, (γ j : ℝ) * ε j) =>
    logPhaseOneQs2_term_le vQ G T ε (a := a + a') b γ hb hγ ha
  simp only [logGeneratedFiltration, Ideal.iSup_mul, Ideal.mul_iSup]
  refine iSup_le fun m => iSup_le fun b => iSup_le fun γ => iSup_le fun hc => ?_
  refine iSup_le fun m' => iSup_le fun b' => iSup_le fun γ' => iSup_le fun hc' => ?_
  have key := hR _ (Fin.append b b') (γ + γ')
    (fun i => by refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hc.1, hc'.1])
    (fun j hj => by
      by_cases h0 : γ j = 0
      · exact hc'.2.1 j (by simpa [h0] using hj)
      · exact hc.2.1 j h0)
    (by
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, Pi.add_apply, Nat.cast_add, add_mul,
        Finset.sum_add_distrib]
      linarith [hc.2.2, hc'.2.2])
  rw [Fin.prod_univ_add] at key
  simp only [Fin.append_left, Fin.append_right, Pi.add_apply, pow_add,
    Finset.prod_mul_distrib] at key
  refine le_trans (le_of_eq ?_) key
  rw [← Ideal.span_singleton_mul_span_singleton]
  ring

private theorem logPhaseOneQs2_mem_mul {x y : A} {a a' : ℝ}
    (hx : x ∈ logGeneratedFiltration vQ G T ε a) (hy : y ∈ logGeneratedFiltration vQ G T ε a') :
    x * y ∈ logGeneratedFiltration vQ G T ε (a + a') :=
  logPhaseOneQs2_mul vQ G T ε a a' (Ideal.mul_mem_mul hx hy)

private theorem logPhaseOneQs2_pow_mem {x : A} {c : ℝ} (k : ℕ)
    (hx : k ≠ 0 → x ∈ logGeneratedFiltration vQ G T ε c) :
    x ^ k ∈ logGeneratedFiltration vQ G T ε (k * c) := by
  induction k with
  | zero => simp [logPhaseOneQs2_eq_top vQ G T ε (le_refl (0 : ℝ))]
  | succ k ih =>
    rw [pow_succ]
    have hx' := hx (Nat.succ_ne_zero k)
    have := logPhaseOneQs2_mem_mul vQ G T ε (ih fun _ => hx') hx'
    convert this using 2
    push_cast
    ring

private theorem logPhaseOneQs2_prod_mem {ι : Type*} (s : Finset ι) (y : ι → A) (c : ι → ℝ)
    (k : ι → ℕ) (hy : ∀ i ∈ s, k i ≠ 0 → y i ∈ logGeneratedFiltration vQ G T ε (c i)) :
    ∏ i ∈ s, y i ^ k i ∈ logGeneratedFiltration vQ G T ε (∑ i ∈ s, (k i : ℝ) * c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [logPhaseOneQs2_eq_top vQ G T ε (le_refl (0 : ℝ))]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact logPhaseOneQs2_mem_mul vQ G T ε
      (logPhaseOneQs2_pow_mem vQ G T ε _ (hy i (Finset.mem_insert_self _ _)))
      (ih fun i' hi' => hy i' (Finset.mem_insert_of_mem hi'))

private theorem logPhaseOneQs2_G_le {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    G b ≤ logGeneratedFiltration vQ G T ε b := by
  have := logPhaseOneQs2_term_le vQ G T ε (m := 1) (a := b) (fun _ => b) 0
    (fun _ => ⟨hb, hb1⟩) (fun j h => absurd rfl h) (by simp)
  simpa using this

private theorem logPhaseOneQs2_T_mem {j : Fin nQ} (hj : j ∈ vQ) :
    T j ∈ logGeneratedFiltration vQ G T ε (ε j) := by
  classical
  have hp : ∏ j', T j' ^ (Pi.single j 1 : Fin nQ → ℕ) j' = T j := by
    rw [Finset.prod_eq_single j (fun j' _ h => by simp [h]) (by simp)]
    simp
  have := logPhaseOneQs2_term_le vQ G T ε (m := 0) (a := ε j) Fin.elim0 (Pi.single j 1)
    (fun i => i.elim0) (fun j' h => by
      by_cases hjj : j' = j
      · exact hjj ▸ hj
      · simp [hjj] at h) (by simp [Pi.single_apply])
  refine this ?_
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, hp]
  exact Ideal.mem_span_singleton_self _

end LogFiltrationQs2

section LocalQs2

variable {O : Type*} [CommRing O] [IsLocalRing O]

private theorem logPhaseOneQs2_prod_single {κ : Type*} [Fintype κ] [DecidableEq κ] (Z : κ → O)
    (t : κ) : ∏ s, Z s ^ (Pi.single t 1 : κ → ℕ) s = Z t := by
  rw [Finset.prod_eq_single t (fun s _ hs => by simp [hs]) (by simp)]
  simp

private theorem logPhaseOneQs2_wt_single {κ : Type*} [Fintype κ] [DecidableEq κ] (W : κ → ℝ)
    (t : κ) : ∑ s, ((Pi.single t 1 : κ → ℕ) s : ℝ) * W s = W t := by
  rw [Finset.sum_eq_single t (fun s _ hs => by simp [hs]) (by simp)]
  simp

private theorem logPhaseOneQs2_split {κ : Type*} [Fintype κ] [DecidableEq κ] (Z : κ → O)
    (W : κ → ℝ) (E : κ → ℕ) (hE : E ≠ 0) :
    ∃ (t : κ) (E' : κ → ℕ), E = E' + Pi.single t 1 ∧ ∏ s, Z s ^ E s = Z t * ∏ s, Z s ^ E' s ∧
      ∑ s, (E s : ℝ) * W s = W t + ∑ s, (E' s : ℝ) * W s := by
  obtain ⟨t, ht⟩ : ∃ t, E t ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hE (funext hc)
  set E' : κ → ℕ := E - Pi.single t 1 with hE'
  have hEq : E = E' + Pi.single t 1 := by
    funext s
    simp only [hE', Pi.add_apply, Pi.sub_apply, Pi.single_apply]
    split_ifs with hs
    · subst hs; omega
    · omega
  refine ⟨t, E', hEq, ?_, ?_⟩
  · conv_lhs => rw [hEq]
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, logPhaseOneQs2_prod_single]
    ring
  · conv_lhs => rw [hEq]
    simp only [Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib,
      logPhaseOneQs2_wt_single]
    ring

private theorem logPhaseOneQs2_prod_mem_max {κ : Type*} [Fintype κ] (Z : κ → O)
    (hZ : ∀ t, Z t ∈ maximalIdeal O) (E : κ → ℕ) (hE : E ≠ 0) :
    ∏ s, Z s ^ E s ∈ maximalIdeal O := by
  classical
  obtain ⟨t, ht⟩ : ∃ t, E t ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hE (funext hc)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t)]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (hZ t) _ (Nat.pos_of_ne_zero ht))

private theorem logPhaseOneQs2_monoEq {a₀ : ℕ} {ι : Type} [Fintype ι] (Y : Fin a₀ → O)
    (w : Fin a₀ → ℚ) (e : ι → O) (ε : ι → ℚ) (r : ℝ) :
    logMonomialIdeal Y w e ε r = Ideal.span {g | ∃ E : Fin a₀ ⊕ ι → ℕ,
      r ≤ ∑ t, (E t : ℝ) * Sum.elim (fun k => (w k : ℝ)) (fun j => (ε j : ℝ)) t ∧
      g = ∏ t, Sum.elim Y e t ^ E t} := by
  unfold logMonomialIdeal
  congr 1
  ext g
  constructor
  · rintro ⟨b, c, hr, rfl⟩
    refine ⟨Sum.elim b c, ?_, ?_⟩
    · simpa [Fintype.sum_sum_type] using hr
    · simp [Fintype.prod_sum_type]
  · rintro ⟨E, hr, rfl⟩
    refine ⟨fun k => E (Sum.inl k), fun j => E (Sum.inr j), ?_, ?_⟩
    · simpa [Fintype.sum_sum_type] using hr
    · simp [Fintype.prod_sum_type]

private theorem logPhaseOneQs2_A_le_max {m₀ a₀ : ℕ} {ι : Type} [Fintype ι]
    (x : Fin m₀ → O) (Y : Fin a₀ → O) (w : Fin a₀ → ℚ) (e : ι → O) (ε : ι → ℚ)
    (hx : ∀ i, x i ∈ maximalIdeal O) (hY : ∀ k, Y k ∈ maximalIdeal O)
    (he : ∀ j, e j ∈ maximalIdeal O) {b : ℝ} (hb : 0 < b) :
    Ideal.span (Set.range x) ⊔ logMonomialIdeal Y w e ε b ≤ maximalIdeal O := by
  classical
  refine sup_le (Ideal.span_le.2 ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact hx i
  · rw [logPhaseOneQs2_monoEq]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨E, hE, rfl⟩
    refine logPhaseOneQs2_prod_mem_max _ (by rintro (k | j); exacts [hY k, he j]) E ?_
    rintro rfl
    simp at hE
    linarith

end LocalQs2

section KeyQs2

variable {O : Type*} [CommRing O] [IsLocalRing O]

private theorem logPhaseOneQs2_key [IsNoetherianRing O] {m₀ a₀ f₀ : ℕ} {ι : Type} [Fintype ι]
    (x : Fin m₀ → O) (Y : Fin a₀ → O) (u : Fin f₀ → O) (w : Fin a₀ → ℚ) (e : ι → O) (ε : ι → ℚ)
    (A M Sp : ℝ → Ideal O)
    (hA : ∀ b : ℝ, 0 < b → b ≤ 1 → A b = Ideal.span (Set.range x) ⊔ logMonomialIdeal Y w e ε b)
    (hw : ∀ k, 0 < w k ∧ w k ≤ 1) (hε : ∀ j, 0 ≤ ε j)
    (hY : ∀ k, Y k ∈ maximalIdeal O) (he : ∀ j, e j ∈ maximalIdeal O)
    (hind : IsIndependentModulo e x Y u)
    (D : ℕ) (hD : 0 < D) (hDw : ∀ k, ∃ n : ℕ, (D : ℝ) * (w k : ℝ) = n)
    (hDε : ∀ j, ∃ n : ℕ, (D : ℝ) * (ε j : ℝ) = n)
    (hManti : ∀ b b', b ≤ b' → M b' ≤ M b) (hMmul : ∀ b b', M b * M b' ≤ M (b + b'))
    (hMe : ∀ j, e j ∈ M (ε j))
    (hSp : ∀ c b, 0 < b → b ≤ c → c ≤ 1 → Sp c ≤ A b ⊓ M b)
    (hB3 : ∀ c, (c = 1 ∨ ∃ k, c = (w k : ℝ)) → ∀ y ∈ A c, y ∈ Sp c ⊔ maximalIdeal O ^ 2) :
    ∀ b, 0 < b → b ≤ 1 → A b ≤ M b := by
  classical
  set Z : Fin a₀ ⊕ ι → O := Sum.elim Y e with hZdef
  set W : Fin a₀ ⊕ ι → ℝ := Sum.elim (fun k => (w k : ℝ)) (fun j => (ε j : ℝ)) with hWdef
  have hZm : ∀ t, Z t ∈ maximalIdeal O := by
    rintro (k | j)
    exacts [hY k, he j]
  have hW0 : ∀ t, 0 ≤ W t := by
    rintro (k | j)
    · show (0 : ℝ) ≤ (w k : ℝ)
      exact_mod_cast (hw k).1.le
    · show (0 : ℝ) ≤ (ε j : ℝ)
      exact_mod_cast hε j
  have hDW : ∀ t, ∃ n : ℕ, (D : ℝ) * W t = n := by
    rintro (k | j)
    exacts [hDw k, hDε j]
  have hmono : ∀ r, logMonomialIdeal Y w e ε r = Ideal.span {g | ∃ E : Fin a₀ ⊕ ι → ℕ,
      r ≤ ∑ t, (E t : ℝ) * W t ∧ g = ∏ t, Z t ^ E t} := logPhaseOneQs2_monoEq Y w e ε
  have hDwt : ∀ E : Fin a₀ ⊕ ι → ℕ, ∃ n : ℕ, (∑ t, (E t : ℝ) * W t) * D = n := by
    intro E
    choose nn hnn using hDW
    refine ⟨∑ t, E t * nn t, ?_⟩
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← hnn t]
    ring
  have hmonoA : ∀ (E : Fin a₀ ⊕ ι → ℕ) (r : ℝ), 0 < r → r ≤ 1 → r ≤ ∑ t, (E t : ℝ) * W t →
      ∏ t, Z t ^ E t ∈ A r := by
    intro E r hr hr1 hE
    rw [hA r hr hr1, hmono]
    exact Submodule.mem_sup_right (Ideal.subset_span ⟨E, hE, rfl⟩)
  have hsingleA : ∀ t (r : ℝ), 0 < r → r ≤ 1 → r ≤ W t → Z t ∈ A r := by
    intro t r hr hr1 ht
    have := hmonoA (Pi.single t 1) r hr hr1 (by rw [logPhaseOneQs2_wt_single]; exact ht)
    rwa [logPhaseOneQs2_prod_single] at this
  have hxA : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ i, x i ∈ A r := fun r hr hr1 i => by
    rw [hA r hr hr1]
    exact Submodule.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)
  have hAanti : ∀ b c : ℝ, 0 < b → b ≤ c → c ≤ 1 → A c ≤ A b := by
    intro b c hb hbc hc1
    rw [hA b hb (hbc.trans hc1), hA c (hb.trans_le hbc) hc1, hmono, hmono]
    refine sup_le_sup_left (Ideal.span_mono ?_) _
    rintro g ⟨E, hE, rfl⟩
    exact ⟨E, hbc.trans hE, rfl⟩
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  suffices H : ∀ n : ℕ, ∀ b : ℝ, 0 < b → b ≤ 1 → ⌈b * D⌉₊ ≤ n → A b ≤ M b from
    fun b hb hb1 => H _ b hb hb1 le_rfl
  intro n
  induction n with
  | zero =>
    intro b hb _ hbn
    have : 0 < ⌈b * D⌉₊ := Nat.ceil_pos.2 (mul_pos hb hDr)
    omega
  | succ n ih =>
    intro b hb hb1 hbn
    have IH : ∀ E : Fin a₀ ⊕ ι → ℕ, 0 < ∑ t, (E t : ℝ) * W t → ∑ t, (E t : ℝ) * W t < b →
        ∏ t, Z t ^ E t ∈ M (∑ t, (E t : ℝ) * W t) := by
      intro E h0 hlt
      have hle1 : ∑ t, (E t : ℝ) * W t ≤ 1 := by linarith
      refine ih _ h0 hle1 ?_ (hmonoA E _ h0 hle1 le_rfl)
      obtain ⟨k, hk⟩ := hDwt E
      rw [hk, Nat.ceil_natCast]
      have hlt' : (k : ℝ) < b * D := by
        rw [← hk]
        exact mul_lt_mul_of_pos_right hlt hDr
      have := Nat.lt_ceil.2 hlt'
      omega
    set K := M b ⊔ maximalIdeal O * A b with hK
    have GM : ∀ E : Fin a₀ ⊕ ι → ℕ, b ≤ ∑ t, (E t : ℝ) * W t →
        (∃ t, E = Pi.single t 1 ∧ b ≤ W t) ∨
          (∏ t, Z t ^ E t ∈ maximalIdeal O ^ 2 ∧ ∏ t, Z t ^ E t ∈ K) := by
      intro E hE
      have hne : E ≠ 0 := by
        rintro rfl
        simp at hE
        linarith
      obtain ⟨t, E', hEq, hprod, hwt⟩ := logPhaseOneQs2_split Z W E hne
      by_cases hE'0 : E' = 0
      · left
        refine ⟨t, by rw [hEq, hE'0, zero_add], ?_⟩
        rw [hwt, hE'0] at hE
        simpa using hE
      · right
        have hE'm := logPhaseOneQs2_prod_mem_max Z hZm E' hE'0
        refine ⟨by rw [hprod, pow_two]; exact Ideal.mul_mem_mul (hZm t) hE'm, ?_⟩
        by_cases h1 : b ≤ W t
        · rw [hprod, mul_comm]
          exact Submodule.mem_sup_right (Ideal.mul_mem_mul hE'm (hsingleA t b hb hb1 h1))
        · by_cases h2 : b ≤ ∑ s, (E' s : ℝ) * W s
          · rw [hprod]
            exact Submodule.mem_sup_right (Ideal.mul_mem_mul (hZm t) (hmonoA E' b hb hb1 h2))
          · push Not at h1 h2
            have hWt : 0 < W t := by linarith
            have hwt' : 0 < ∑ s, (E' s : ℝ) * W s := by linarith
            have m1 := IH (Pi.single t 1) (by rw [logPhaseOneQs2_wt_single]; exact hWt)
              (by rw [logPhaseOneQs2_wt_single]; exact h1)
            rw [logPhaseOneQs2_prod_single, logPhaseOneQs2_wt_single] at m1
            have m2 := IH E' hwt' h2
            rw [hprod]
            exact Submodule.mem_sup_left
              (hManti _ _ (by linarith) (hMmul _ _ (Ideal.mul_mem_mul m1 m2)))
    have G1' : ∀ ρ ∈ A b, ρ ∈ maximalIdeal O ^ 2 → ρ ∈ K := by
      intro ρ hρA hρm
      rw [hA b hb hb1, hmono] at hρA
      obtain ⟨ρx, hρx, ρy, hρy, rfl⟩ := Submodule.mem_sup.1 hρA
      have hsplit : ρy ∈ Ideal.span (Set.range fun k => if b ≤ (w k : ℝ) then Y k else 0) ⊔
          (Ideal.span (Set.range fun j => if b ≤ (ε j : ℝ) then e j else 0) ⊔
            (maximalIdeal O ^ 2 ⊓ K)) := by
        refine (Ideal.span_le.2 ?_) hρy
        rintro g ⟨E, hE, rfl⟩
        rcases GM E hE with ⟨t, rfl, ht⟩ | ⟨h1, h2⟩
        · rw [logPhaseOneQs2_prod_single]
          rcases t with k | j
          · refine Submodule.mem_sup_left (Ideal.subset_span ⟨k, ?_⟩)
            have ht' : b ≤ (w k : ℝ) := ht
            simp [ht', hZdef]
          · refine Submodule.mem_sup_right (Submodule.mem_sup_left (Ideal.subset_span ⟨j, ?_⟩))
            have ht' : b ≤ (ε j : ℝ) := ht
            simp [ht', hZdef]
        · exact Submodule.mem_sup_right (Submodule.mem_sup_right ⟨h1, h2⟩)
      obtain ⟨y1, hy1, yr, hyr, rfl⟩ := Submodule.mem_sup.1 hsplit
      obtain ⟨y2, hy2, y3, hy3, rfl⟩ := Submodule.mem_sup.1 hyr
      obtain ⟨rr, hrr⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hρx
      obtain ⟨ss, hss⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hy1
      set ss' : Fin a₀ → O := fun k => if b ≤ (w k : ℝ) then ss k else 0 with hss'def
      have hss' : ∑ k, ss' k * Y k = y1 := by
        rw [← hss]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [hss'def, smul_eq_mul]
        split_ifs <;> simp
      have hy2e : y2 ∈ Ideal.span (Set.range e) := by
        refine (Ideal.span_le.2 ?_) hy2
        rintro _ ⟨j, rfl⟩
        dsimp only
        split_ifs
        · exact Ideal.subset_span ⟨j, rfl⟩
        · exact zero_mem _
      have hmem : ∑ i, rr i * x i + ∑ k, ss' k * Y k + ∑ l, (fun _ => (0 : O)) l * u l ∈
          maximalIdeal O ^ 2 ⊔ Ideal.span (Set.range e) := by
        have h0 : ∑ l, (fun _ => (0 : O)) l * u l = 0 := by simp
        have h1 : ∑ i, rr i * x i + ∑ k, ss' k * Y k = (ρx + (y1 + (y2 + y3))) - y3 - y2 := by
          rw [hss', ← hrr]
          simp only [smul_eq_mul]
          ring
        rw [h0, add_zero, h1]
        exact sub_mem (sub_mem (Submodule.mem_sup_left hρm) (Submodule.mem_sup_left hy3.1))
          (Submodule.mem_sup_right hy2e)
      obtain ⟨hrrm, hssm, -⟩ := hind rr ss' (fun _ => 0) hmem
      have e1 : ρx ∈ maximalIdeal O * A b := by
        rw [← hrr]
        simp only [smul_eq_mul]
        exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul (hrrm i) (hxA b hb hb1 i)
      have e2 : y1 ∈ maximalIdeal O * A b := by
        rw [← hss']
        refine Ideal.sum_mem _ fun k _ => ?_
        by_cases hk : b ≤ (w k : ℝ)
        · exact Ideal.mul_mem_mul (hssm k) (hsingleA (Sum.inl k) b hb hb1 hk)
        · simp [hss'def, hk]
      have e3 : y2 ∈ M b := by
        refine (Ideal.span_le.2 ?_) hy2
        rintro _ ⟨j, rfl⟩
        dsimp only
        split_ifs with hj
        · exact hManti _ _ hj (hMe j)
        · exact zero_mem _
      exact add_mem (Submodule.mem_sup_right e1)
        (add_mem (Submodule.mem_sup_right e2) (add_mem (Submodule.mem_sup_left e3) hy3.2))
    have G1 : ∀ c, (c = 1 ∨ ∃ k, c = (w k : ℝ)) → b ≤ c → c ≤ 1 → ∀ y ∈ A c, y ∈ K := by
      intro c hc hbc hc1 y hy
      obtain ⟨t, ht, ρ, hρ, rfl⟩ := Submodule.mem_sup.1 (hB3 c hc y hy)
      have htAM := hSp c b hb hbc hc1 ht
      have hyA : t + ρ ∈ A b := hAanti b c hb hbc hc1 hy
      have hρA : ρ ∈ A b := by
        have := sub_mem hyA htAM.1
        rwa [add_sub_cancel_left] at this
      exact add_mem (Submodule.mem_sup_left htAM.2) (G1' ρ hρA hρ)
    have key : A b ≤ M b ⊔ maximalIdeal O • A b := by
      intro y hy
      rw [Ideal.smul_eq_mul]
      have hy' := hy
      rw [hA b hb hb1] at hy'
      obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.mem_sup.1 hy'
      refine add_mem ((Ideal.span_le.2 ?_) hy1) ?_
      · rintro _ ⟨i, rfl⟩
        exact G1 1 (Or.inl rfl) hb1 le_rfl _ (hxA 1 one_pos le_rfl i)
      · rw [hmono] at hy2
        refine (Ideal.span_le.2 ?_) hy2
        rintro _ ⟨E, hE, rfl⟩
        rcases GM E hE with ⟨t, rfl, ht⟩ | ⟨-, h2⟩
        · rw [logPhaseOneQs2_prod_single]
          rcases t with k | j
          · have ht' : b ≤ (w k : ℝ) := ht
            have hk1 : ((w k : ℚ) : ℝ) ≤ 1 := by exact_mod_cast (hw k).2
            have hk0 : (0 : ℝ) < (w k : ℝ) := by exact_mod_cast (hw k).1
            exact G1 (w k) (Or.inr ⟨k, rfl⟩) ht' hk1 _ (hsingleA (Sum.inl k) _ hk0 hk1 le_rfl)
          · exact Submodule.mem_sup_left (hManti _ _ ht (hMe j))
        · exact h2
    exact Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
      (IsLocalRing.maximalIdeal_le_jacobson ⊥) key

end KeyQs2

section VertQs2

variable {O : Type*} [CommRing O] [IsLocalRing O]

private theorem logPhaseOneQs2_vert_le {m₀ a₀ f₀ : ℕ} {ι : Type} [Fintype ι]
    (x : Fin m₀ → O) (Y : Fin a₀ → O) (u : Fin f₀ → O) (w : Fin a₀ → ℚ) (e : ι → O) (ε : ι → ℚ)
    (hx : ∀ i, x i ∈ maximalIdeal O) (hY : ∀ k, Y k ∈ maximalIdeal O)
    (he : ∀ j, e j ∈ maximalIdeal O) (hind : IsIndependentModulo e x Y u)
    (heind : ∀ t : ι → O, ∑ j, t j * e j ∈ maximalIdeal O ^ 2 → ∀ j, t j ∈ maximalIdeal O)
    (j₀ : ι) {c : ℝ} (hc : 0 < c)
    (h : e j₀ ∈ Ideal.span (Set.range x) ⊔ logMonomialIdeal Y w e ε c) : c ≤ ε j₀ := by
  classical
  by_contra hlt
  push Not at hlt
  set Z : Fin a₀ ⊕ ι → O := Sum.elim Y e with hZdef
  set W : Fin a₀ ⊕ ι → ℝ := Sum.elim (fun k => (w k : ℝ)) (fun j => (ε j : ℝ)) with hWdef
  have hZm : ∀ t, Z t ∈ maximalIdeal O := by
    rintro (k | j)
    exacts [hY k, he j]
  rw [logPhaseOneQs2_monoEq] at h
  obtain ⟨ρx, hρx, ρy, hρy, hsum⟩ := Submodule.mem_sup.1 h
  have hsplit : ρy ∈ Ideal.span (Set.range fun k => if c ≤ (w k : ℝ) then Y k else 0) ⊔
      (Ideal.span (Set.range fun j => if c ≤ (ε j : ℝ) then e j else 0) ⊔
        maximalIdeal O ^ 2) := by
    refine (Ideal.span_le.2 ?_) hρy
    rintro g ⟨E, hE, rfl⟩
    have hne : E ≠ 0 := by
      rintro rfl
      simp at hE
      linarith
    obtain ⟨t, E', hEq, hprod, hwt⟩ := logPhaseOneQs2_split Z W E hne
    by_cases hE'0 : E' = 0
    · subst hE'0
      rw [hwt] at hE
      rw [hEq, zero_add, logPhaseOneQs2_prod_single]
      rcases t with k | j
      · have hE' : c ≤ (w k : ℝ) := by simpa [hWdef] using hE
        exact Submodule.mem_sup_left (Ideal.subset_span ⟨k, by simp [hE']⟩)
      · have hE' : c ≤ (ε j : ℝ) := by simpa [hWdef] using hE
        exact Submodule.mem_sup_right
          (Submodule.mem_sup_left (Ideal.subset_span ⟨j, by simp [hE']⟩))
    · refine Submodule.mem_sup_right (Submodule.mem_sup_right ?_)
      rw [hprod, pow_two]
      exact Ideal.mul_mem_mul (hZm t) (logPhaseOneQs2_prod_mem_max Z hZm E' hE'0)
  obtain ⟨y1, hy1, yr, hyr, rfl⟩ := Submodule.mem_sup.1 hsplit
  obtain ⟨y2, hy2, y3, hy3, rfl⟩ := Submodule.mem_sup.1 hyr
  obtain ⟨rr, hrr⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hρx
  obtain ⟨ss, hss⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hy1
  obtain ⟨tt, htt⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hy2
  set ss' : Fin a₀ → O := fun k => if c ≤ (w k : ℝ) then ss k else 0 with hss'def
  set tt' : ι → O := fun j => if c ≤ (ε j : ℝ) then tt j else 0 with htt'def
  have hss' : ∑ k, ss' k * Y k = y1 := by
    rw [← hss]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hss'def, smul_eq_mul]
    split_ifs <;> simp
  have htt' : ∑ j, tt' j * e j = y2 := by
    rw [← htt]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [htt'def, smul_eq_mul]
    split_ifs <;> simp
  have hxy : ∑ i, rr i * x i + ∑ k, ss' k * Y k = e j₀ - y2 - y3 := by
    rw [← hsum, hss', ← hrr]
    simp only [smul_eq_mul]
    ring
  have hmem : ∑ i, rr i * x i + ∑ k, ss' k * Y k + ∑ l, (fun _ => (0 : O)) l * u l ∈
      maximalIdeal O ^ 2 ⊔ Ideal.span (Set.range e) := by
    have h0 : ∑ l, (fun _ => (0 : O)) l * u l = 0 := by simp
    rw [h0, add_zero, hxy]
    refine sub_mem (sub_mem (Submodule.mem_sup_right (Ideal.subset_span ⟨j₀, rfl⟩))
      (Submodule.mem_sup_right ?_)) (Submodule.mem_sup_left hy3)
    rw [← htt']
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  obtain ⟨hrrm, hssm, -⟩ := hind rr ss' (fun _ => 0) hmem
  have hxy2 : ∑ i, rr i * x i + ∑ k, ss' k * Y k ∈ maximalIdeal O ^ 2 := by
    rw [pow_two]
    exact add_mem (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul (hrrm i) (hx i))
      (Ideal.sum_mem _ fun k _ => Ideal.mul_mem_mul (hssm k) (hY k))
  have hsingle : ∑ j, (Pi.single j₀ (1 : O) : ι → O) j * e j = e j₀ := by
    rw [Finset.sum_eq_single j₀ (fun j _ hj => by simp [hj]) (by simp)]
    simp
  have hfin : ∑ j, ((Pi.single j₀ (1 : O) : ι → O) - tt') j * e j ∈ maximalIdeal O ^ 2 := by
    have : ∑ j, ((Pi.single j₀ (1 : O) : ι → O) - tt') j * e j =
        (∑ i, rr i * x i + ∑ k, ss' k * Y k) + y3 := by
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      rw [htt', hsingle, hxy]
      ring
    rw [this]
    exact add_mem hxy2 hy3
  have h1 := heind _ hfin j₀
  have htj : tt' j₀ = 0 := by simp [htt'def, not_le.2 hlt]
  simp [htj] at h1

end VertQs2

section BasisQs2

private def logPhaseOneQs2_lvl (C : ℝ → Ideal st.algebra) (q : Ideal st.algebra) (c : ℝ)
    (z : st.algebra) : Prop :=
  (c = 0 ∧ z ∈ q) ∨ (0 < c ∧ c ≤ 1 ∧ z ∈ C c)

private def logPhaseOneQs2_Gu (C : ℝ → Ideal st.algebra) (q : Ideal st.algebra) [q.IsPrime]
    (c : ℝ) : Set (CotangentSpace (Localization.AtPrime q)) :=
  {v | ∃ c' z, c ≤ c' ∧ phaseOneGen_even st q z ∧ logPhaseOneQs2_lvl st C q c' z ∧
    v = cotClass (algebraMap st.algebra (Localization.AtPrime q) z)}

private def logPhaseOneQs2_T (ep₀ : Fin r → ℝ) (q : Ideal st.algebra) [q.IsPrime] (c : ℝ) :
    Set (CotangentSpace (Localization.AtPrime q)) :=
  {v | ∃ j, st.tauElem j ∈ q ∧ c ≤ ep₀ j ∧
    v = cotClass (algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j))}

open Classical in
private theorem logPhaseOneQs2_basis [IsNoetherianRing R] (hS1 : st.S1) (hS5 : st.S5)
    (q : Ideal st.algebra) [q.IsPrime] (hpt : st.IsPoint q) [IsDomain (Localization.AtPrime q)]
    [IsNoetherianRing (Localization.AtPrime q)]
    (C : ℝ → Ideal st.algebra) (Aq : ℝ → Ideal (Localization.AtPrime q)) (ep₀ : Fin r → ℝ)
    (hCmap : ∀ c, 0 < c → c ≤ 1 →
      (C c).map (algebraMap st.algebra (Localization.AtPrime q)) = Aq c)
    (hChom : ∀ c, 0 < c → c ≤ 1 → IsHomogeneousIdealOf (C c))
    (hAm : ∀ c, 0 < c → c ≤ 1 → Aq c ≤ maximalIdeal (Localization.AtPrime q))
    (hτlev : ∀ j, st.tauElem j ∈ q → ∀ c, 0 < c → c ≤ 1 →
      algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j) ∈ Aq c → c ≤ ep₀ j)
    (hep0 : ∀ j, st.tauElem j ∈ q → 0 ≤ ep₀ j)
    (s : Finset ℝ) (hs0 : 0 ∈ s) (hs : ∀ c ∈ s, 0 ≤ c ∧ c ≤ 1) :
    ∃ (e : ℕ) (z : Fin e → st.algebra) (α : Fin e → ℝ),
      (∀ i, phaseOneGen_even st q (z i) ∧ 0 ≤ α i ∧ α i ≤ 1 ∧ (α i = 0 → z i ∈ q) ∧
        (0 < α i → z i ∈ C (α i))) ∧
      LinearIndependent (ResidueField (Localization.AtPrime q))
        (Sum.elim (fun i => cotClass (algebraMap st.algebra (Localization.AtPrime q) (z i)))
          (fun j : {j // st.tauElem j ∈ q} =>
            cotClass (algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j.1)))) ∧
      Submodule.span (ResidueField (Localization.AtPrime q)) (Set.range
        (Sum.elim (fun i => cotClass (algebraMap st.algebra (Localization.AtPrime q) (z i)))
          (fun j : {j // st.tauElem j ∈ q} =>
            cotClass (algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j.1))))) = ⊤ ∧
      ∀ c ∈ s, 0 < c → c ≤ 1 → ∀ y ∈ Aq c,
        y ∈ Ideal.span ((fun i => algebraMap st.algebra (Localization.AtPrime q) (z i)) ''
            {i | c ≤ α i} ∪
          (fun j => algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j)) ''
            {j | st.tauElem j ∈ q ∧ c ≤ ep₀ j}) ⊔ maximalIdeal (Localization.AtPrime q) ^ 2 := by
  classical
  set Gu := logPhaseOneQs2_Gu st C q with hGudef
  set T := logPhaseOneQs2_T st ep₀ q with hTdef
  have hlvlq : ∀ c z, logPhaseOneQs2_lvl st C q c z → z ∈ q := by
    rintro c z (⟨-, h⟩ | ⟨hc, hc1, h⟩)
    · exact h
    · have := hAm c hc hc1 (by rw [← hCmap c hc hc1]; exact Ideal.mem_map_of_mem _ h)
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q _).1 this
  have hcot : ∀ c (z : st.algebra), (z : Laurent R r).IsHomogeneous → logPhaseOneQs2_lvl st C q c z →
      cotClass (algebraMap st.algebra (Localization.AtPrime q) z) ∈ Submodule.span (ResidueField (Localization.AtPrime q)) (Gu c ∪ T c) := by
    intro c z hzh hz
    by_cases hev : ∀ l, (z : Laurent R r).IsHomogeneousOfDegree l → ∀ j, st.tauElem j ∈ q →
        Even (l j)
    · exact Submodule.subset_span (Or.inl ⟨c, z, le_rfl, ⟨hzh, hev⟩, hz, rfl⟩)
    · push Not at hev
      obtain ⟨l, hl, j, hj, hodd⟩ := hev
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (hS5 q hpt j hj l z hl hodd)
      rw [← hy, cotClass_mul (phaseOneGen_tau_mem_maximalIdeal st q j hj)]
      by_cases hym : y ∈ maximalIdeal (Localization.AtPrime q)
      · rw [(residue_eq_zero_iff y).2 hym, zero_smul]
        exact zero_mem _
      · refine Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨j, hj, ?_, rfl⟩))
        rcases hz with ⟨rfl, -⟩ | ⟨hc0, hc1, hzC⟩
        · exact hep0 j hj
        · have hu : IsUnit y := (IsLocalRing.mem_maximalIdeal _ |>.not.1 hym) |> not_not.1
          obtain ⟨v, rfl⟩ := hu
          have hzA : algebraMap st.algebra (Localization.AtPrime q) z ∈ Aq c := by
            rw [← hCmap c hc0 hc1]
            exact Ideal.mem_map_of_mem _ hzC
          have ht : algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j) =
              ↑v⁻¹ * algebraMap st.algebra (Localization.AtPrime q) z := by
            rw [← hy, ← mul_assoc, Units.inv_mul, one_mul]
          exact hτlev j hj c hc0 hc1 (ht ▸ Ideal.mul_mem_left _ _ hzA)
  have hcotA : ∀ c, 0 < c → c ≤ 1 → ∀ y ∈ Aq c,
      cotClass y ∈ Submodule.span (ResidueField (Localization.AtPrime q)) (Gu c ∪ T c) := by
    intro c hc hc1 y hy
    let H : Set st.algebra := {x | x ∈ C c ∧ (x : Laurent R r).IsHomogeneous}
    have hC : C c ≤ Ideal.span H :=
      gradedSub_le_homogeneousCore st.algebra_isGraded _ (hChom c hc hc1)
    have hA : Aq c ≤ Ideal.span (algebraMap st.algebra (Localization.AtPrime q) '' H) := by
      rw [← hCmap c hc hc1, ← Ideal.map_span]
      exact Ideal.map_mono hC
    have hHm : algebraMap st.algebra (Localization.AtPrime q) '' H ⊆ maximalIdeal (Localization.AtPrime q) := by
      rintro _ ⟨z, hz, rfl⟩
      exact hAm c hc hc1 (by rw [← hCmap c hc hc1]; exact Ideal.mem_map_of_mem _ hz.1)
    have hym := hAm c hc hc1 hy
    have h1 := (cotClass_mem_span_iff hHm hym).2 (Submodule.mem_sup_left (hA hy))
    refine (Submodule.span_le.2 ?_) h1
    rintro _ ⟨_, ⟨z, ⟨hzC, hzh⟩, rfl⟩, rfl⟩
    exact hcot c z hzh (Or.inr ⟨hc, hc1, hzC⟩)
  have hcotM : ∀ y ∈ maximalIdeal (Localization.AtPrime q),
      cotClass y ∈ Submodule.span (ResidueField (Localization.AtPrime q)) (Gu 0 ∪ T 0) := by
    intro y hy
    let S : Set (Localization.AtPrime q) := {a | ∃ h : st.algebra, h ∈ q ∧ (h : Laurent R r).IsHomogeneous ∧
      algebraMap st.algebra (Localization.AtPrime q) h = a}
    have hS : Ideal.span S = maximalIdeal (Localization.AtPrime q) :=
      span_homogeneous_eq_maximalIdeal st.algebra_isGraded q hpt.2.1
    have hSm : S ⊆ maximalIdeal (Localization.AtPrime q) := by
      rw [← hS]
      exact Ideal.subset_span
    have hy' : y ∈ Ideal.span S := by rw [hS]; exact hy
    have h1 := (cotClass_mem_span_iff hSm hy).2 (Submodule.mem_sup_left hy')
    refine (Submodule.span_le.2 ?_) h1
    rintro _ ⟨_, ⟨z, hzq, hzh, rfl⟩, rfl⟩
    exact hcot 0 z hzh (Or.inl ⟨rfl, hzq⟩)
  have hGanti : ∀ a b, a ≤ b → Gu b ⊆ Submodule.span (ResidueField (Localization.AtPrime q)) (Gu a) := by
    rintro a b hab v ⟨c', z, hbc, hze, hzl, rfl⟩
    exact Submodule.subset_span ⟨c', z, hab.trans hbc, hze, hzl, rfl⟩
  obtain ⟨B, lev, hli, hB, hspan⟩ := flag_exists_adapted (K := ResidueField (Localization.AtPrime q)) Gu hGanti s
  have hZ : ∀ v ∈ B, ∃ c' z, lev v ≤ c' ∧ phaseOneGen_even st q z ∧
      logPhaseOneQs2_lvl st C q c' z ∧ v = cotClass (algebraMap st.algebra (Localization.AtPrime q) z) :=
    fun v hv => (hB v hv).2
  choose! cc Z hZ using hZ
  have hfinB : Finite B := LinearIndependent.finite_of_isNoetherian hli
  have hBfin : B.Finite := B.toFinite
  let σ : Fin hBfin.toFinset.card ≃ hBfin.toFinset := hBfin.toFinset.equivFin.symm
  have hσB : ∀ i, (σ i : CotangentSpace (Localization.AtPrime q)) ∈ B := fun i => hBfin.mem_toFinset.1 (σ i).2
  have hvec : ∀ i, cotClass (algebraMap st.algebra (Localization.AtPrime q) (Z (σ i))) = σ i :=
    fun i => ((hZ _ (hσB i)).2.2.2).symm
  have hzq : ∀ i, Z (σ i) ∈ q := fun i => hlvlq _ _ (hZ _ (hσB i)).2.2.1
  have hzm : ∀ i, algebraMap st.algebra (Localization.AtPrime q) (Z (σ i)) ∈ maximalIdeal (Localization.AtPrime q) :=
    fun i => (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q _).2 (hzq i)
  have hli_z : LinearIndependent (ResidueField (Localization.AtPrime q))
      (fun i => cotClass (algebraMap st.algebra (Localization.AtPrime q) (Z (σ i)))) := by
    simp_rw [hvec]
    have h1 : LinearIndependent (ResidueField (Localization.AtPrime q)) (fun x : B => (x : CotangentSpace (Localization.AtPrime q))) := hli
    refine h1.comp (fun i => ⟨σ i, hσB i⟩) fun i i' h => ?_
    have h2 : (σ i : CotangentSpace (Localization.AtPrime q)) = σ i' := by
      simpa using congrArg (fun x : B => (x : CotangentSpace (Localization.AtPrime q))) h
    exact σ.injective (Subtype.ext h2)
  have hback : ∀ v ∈ B, ∃ i, (σ i : CotangentSpace (Localization.AtPrime q)) = v := fun v hv =>
    ⟨σ.symm ⟨v, hBfin.mem_toFinset.2 hv⟩, by simp⟩
  have hlevcc : ∀ i, lev (σ i) ≤ cc (σ i) := fun i => (hZ _ (hσB i)).1
  refine ⟨hBfin.toFinset.card, fun i => Z (σ i), fun i => cc (σ i), fun i => ?_, ?_, ?_, ?_⟩
  · dsimp only
    have h0 : 0 ≤ lev (σ i) := (hs _ (hB _ (hσB i)).1).1
    obtain ⟨-, hze, hzl, -⟩ := hZ _ (hσB i)
    rcases hzl with ⟨hc, hzq'⟩ | ⟨hc, hc1, hzC⟩
    · refine ⟨hze, by rw [hc], by rw [hc]; norm_num, fun _ => hzq', fun h => ?_⟩
      rw [hc] at h
      exact absurd h (lt_irrefl 0)
    · exact ⟨hze, hc.le, hc1, fun h => absurd h hc.ne', fun _ => hzC⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_sum_type] at hg
    choose c hc using fun i => residue_surjective (g (Sum.inl i))
    choose dd hdd using fun j => residue_surjective (g (Sum.inr j))
    have htm : ∀ j : {j // st.tauElem j ∈ q}, algebraMap st.algebra (Localization.AtPrime q)
        (st.tauElem j.1) ∈ maximalIdeal (Localization.AtPrime q) :=
      fun j => phaseOneGen_tau_mem_maximalIdeal st q j.1 j.2
    have hm : ∑ i, c i * algebraMap st.algebra (Localization.AtPrime q) (Z (σ i)) +
        ∑ j, dd j * algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j.1) ∈ maximalIdeal (Localization.AtPrime q) ^ 2 := by
      rw [← cotClass_eq_zero_iff (add_mem
          (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hzm i))
          (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (htm j))),
        cotClass_add (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hzm i))
          (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (htm j)),
        cotClass_sum _ _ _ fun i _ => hzm i, cotClass_sum _ _ _ fun j _ => htm j]
      simp only [hc, hdd]
      exact hg
    obtain ⟨hA, hBj⟩ := phaseOneGen_parity st hS5 q hpt (fun i => Z (σ i))
      (fun i => ⟨(hZ _ (hσB i)).2.1, hzq i⟩) c dd hm
    intro x
    cases x with
    | inl i =>
      rw [← hc i]
      exact (residue_eq_zero_iff _).2
        (mem_maximalIdeal_of_cotClass_linearIndependent _ hzm hli_z c hA i)
    | inr j =>
      rw [← hdd j]
      refine (residue_eq_zero_iff _).2 ?_
      by_contra hnot
      have hu : IsUnit (dd j) := (IsLocalRing.mem_maximalIdeal _ |>.not.1 hnot) |> not_not.1
      obtain ⟨v, hv⟩ := hu
      apply phaseOne_tau_notMem_sq st hS1 hS5 q hpt j.1 j.2
      have : algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j.1) =
          (↑v⁻¹ : (Localization.AtPrime q)) * (dd j * algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j.1)) := by
        rw [← hv, ← mul_assoc, Units.inv_mul, one_mul]
      rw [this]
      exact Ideal.mul_mem_left _ _ (hBj j)
  · rw [eq_top_iff]
    intro v _
    obtain ⟨⟨y, hy⟩, rfl⟩ := (maximalIdeal (Localization.AtPrime q)).toCotangent_surjective v
    rw [← cotClass_of_mem hy]
    have h1 := hcotM y hy
    refine (Submodule.span_le.2 ?_) h1
    rintro w (hw | ⟨j, hj, -, rfl⟩)
    · have hw' : w ∈ Submodule.span (ResidueField (Localization.AtPrime q)) {v | v ∈ B ∧ 0 ≤ lev v} := by
        rw [← hspan 0 hs0]
        exact Submodule.subset_span hw
      refine (Submodule.span_le.2 ?_) hw'
      rintro v ⟨hv, -⟩
      obtain ⟨i, rfl⟩ := hback v hv
      exact Submodule.subset_span ⟨Sum.inl i, hvec i⟩
    · exact Submodule.subset_span ⟨Sum.inr ⟨j, hj⟩, rfl⟩
  · intro c hc hc0 hc1 y hy
    have hym := hAm c hc0 hc1 hy
    have hTm : (fun i => algebraMap st.algebra (Localization.AtPrime q) (Z (σ i))) '' {i | c ≤ cc (σ i)} ∪
        (fun j => algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j)) ''
          {j | st.tauElem j ∈ q ∧ c ≤ ep₀ j} ⊆ maximalIdeal (Localization.AtPrime q) := by
      rintro _ (⟨i, -, rfl⟩ | ⟨j, ⟨hj, -⟩, rfl⟩)
      · exact hzm i
      · exact phaseOneGen_tau_mem_maximalIdeal st q j hj
    refine (cotClass_mem_span_iff hTm hym).1 ?_
    have h1 := hcotA c hc0 hc1 y hy
    refine (Submodule.span_le.2 ?_) h1
    rintro w (hw | ⟨j, hj, hjc, rfl⟩)
    · have hw' : w ∈ Submodule.span (ResidueField (Localization.AtPrime q)) {v | v ∈ B ∧ c ≤ lev v} := by
        rw [← hspan c hc]
        exact Submodule.subset_span hw
      refine (Submodule.span_le.2 ?_) hw'
      rintro v ⟨hv, hcv⟩
      obtain ⟨i, rfl⟩ := hback v hv
      exact Submodule.subset_span ⟨_, Or.inl ⟨i, hcv.trans (hlevcc i), rfl⟩, hvec i⟩
    · exact Submodule.subset_span ⟨_, Or.inr ⟨j, ⟨hj, hjc⟩, rfl⟩, rfl⟩

end BasisQs2

private theorem logPhaseOneQs2_weights_ne_zero (h : LogPhaseOneSetting LI st vert io₀)
    (q : Ideal st.algebra) [q.IsPrime] (hpt : st.IsPoint q) (hact : ∃ j ∈ vert, st.tauElem j ∈ q)
    (hmu : 1 < LI.mu (Localization.AtPrime q) (logVerticalFamily st vert q)) :
    LI.weights (Localization.AtPrime q) (logVerticalFamily st vert q) ≠ 0 := by
  intro hw
  have _ := h.noetherian
  obtain ⟨hLL, -⟩ := h.v12 q hpt hact
  obtain ⟨y', hy', hy'e, hnreg⟩ := LI.supp _ _ hLL hmu hw
  have _ : Algebra.FiniteType R st.algebra := (Subalgebra.fg_iff_finiteType _).1 h.s1
  have _ : IsNoetherianRing st.algebra := Algebra.FiniteType.isNoetherianRing R st.algebra
  have hS := st.algebra_isGraded
  have hyq : y'.comap (algebraMap st.algebra (Localization.AtPrime q)) ≤ q := fun x hx =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q) q x).1
      (IsLocalRing.le_maximalIdeal hy'.ne_top hx)
  have hnoτ : ∀ j ∈ vert, st.tauElem j ∉
      y'.comap (algebraMap st.algebra (Localization.AtPrime q)) := fun j hj hjy =>
    hy'e ⟨j, hj, hyq hjy⟩ hjy
  obtain ⟨hcp, hch, hcdeg⟩ :=
    homogeneousCore_isPrime hS (y'.comap (algebraMap st.algebra (Localization.AtPrime q)))
  have hcpt : st.IsPoint
      (homogeneousCore (y'.comap (algebraMap st.algebra (Localization.AtPrime q)))) := by
    refine ⟨hcp, hch, ?_⟩
    show st.lam ∈ degreeSet _
    rw [hcdeg]
    exact degreeSet_antitone hyq hpt.2.2
  have hreg := (h.v3 _ hcpt fun j hj h' => hnoτ j hj (homogeneousCore_le _ h')).1
  have hregy := phaseOneSupport_isRegularLocalRing hS
    (y'.comap (algebraMap st.algebra (Localization.AtPrime q))) hreg
  exact hnreg (IsRegularLocalRing.of_ringEquiv
    (IsLocalization.localizationLocalizationAtPrimeIsoLocalization q.primeCompl y').toRingEquiv)

theorem logPhaseOne_generation (h : LogPhaseOneSetting LI st vert io₀) (q : Ideal st.algebra)
    [q.IsPrime] (hq : q ∈ logPhaseOneSigma LI st vert io₀ ep₀) :
    ∃ (e : ℕ) (z : Fin e → st.algebra) (α : Fin e → ℝ),
      (∀ i, ((z i : st.algebra) : Laurent R r).IsHomogeneous ∧
        (∀ l, ((z i : st.algebra) : Laurent R r).IsHomogeneousOfDegree l →
          ∀ j, st.tauElem j ∈ q → Even (l j)) ∧
        0 ≤ α i ∧ α i ≤ 1 ∧ (α i = 0 → z i ∈ q) ∧
        (0 < α i → z i ∈ logPhaseOneCentreIdeal LI st vert io₀ ep₀ (α i))) ∧
      Ideal.span (Set.range (fun i => algebraMap st.algebra (Localization.AtPrime q) (z i)) ∪
          (fun j => algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j)) ''
            {j | st.tauElem j ∈ q}) =
        maximalIdeal (Localization.AtPrime q) ∧
      Module.finrank (ResidueField (Localization.AtPrime q))
          (CotangentSpace (Localization.AtPrime q)) = e + {j | st.tauElem j ∈ q}.ncard ∧
      ∀ a : ℝ,
        (logGeneratedFiltration vert (logPhaseOneCentreIdeal LI st vert io₀ ep₀) st.tauElem ep₀
            a).map (algebraMap st.algebra (Localization.AtPrime q)) =
          Ideal.span {g | ∃ (β : Fin e →₀ ℕ) (γ : Fin r →₀ ℕ),
            (∀ j, γ j ≠ 0 → st.tauElem j ∈ q) ∧
            a ≤ ∑ i, (β i : ℝ) * α i + ∑ j, (γ j : ℝ) * ep₀ j ∧
            g = algebraMap st.algebra (Localization.AtPrime q)
              ((∏ i, z i ^ β i) * ∏ j, st.tauElem j ^ γ j)} := by
  classical
  have hqS := hq
  obtain ⟨hqp, hpt, hact, hio, hep⟩ := hq
  have _ := h.noetherian
  have _ : Algebra.FiniteType R st.algebra := (Subalgebra.fg_iff_finiteType _).1 h.s1
  have _ : IsNoetherianRing st.algebra := Algebra.FiniteType.isNoetherianRing R st.algebra
  have _ : IsNoetherianRing (Localization.AtPrime q) :=
    IsLocalization.isNoetherianRing q.primeCompl _ inferInstance
  obtain ⟨hLL, -⟩ := h.v12 q hpt hact
  have _ : IsDomain (Localization.AtPrime q) := hLL.isDomain
  have hmu : 1 < LI.mu (Localization.AtPrime q) (logVerticalFamily st vert q) := by
    have h1 := h.one_lt_mu
    rw [← hio] at h1
    exact h1
  have hwne := logPhaseOneQs2_weights_ne_zero LI st vert io₀ h q hpt hact hmu
  obtain ⟨m₀, a₀, f₀, x, Y, u, w, hl, hind⟩ := LI.lift _ _ hLL hmu hwne
  obtain ⟨hdenε, hdenw⟩ := LI.den_spec _ _ hLL hmu hwne
  have hD := LI.den_pos (LI.val (Localization.AtPrime q) (logVerticalFamily st vert q))
  have hnat : ∀ t : ℚ, 0 ≤ t →
      (∃ zz : ℤ, (LI.den (LI.val (Localization.AtPrime q) (logVerticalFamily st vert q)) : ℚ) * t = zz) →
      ∃ n : ℕ, ((LI.den (LI.val (Localization.AtPrime q) (logVerticalFamily st vert q)) : ℕ) : ℝ) *
        (t : ℝ) = n := by
    rintro t ht ⟨zz, hzz⟩
    have hzz0 : 0 ≤ zz := by
      have h0 : (0 : ℚ) ≤ (LI.den (LI.val (Localization.AtPrime q)
          (logVerticalFamily st vert q)) : ℚ) * t := mul_nonneg (Nat.cast_nonneg _) ht
      rw [hzz] at h0
      exact_mod_cast h0
    refine ⟨zz.toNat, ?_⟩
    have h1 : ((LI.den (LI.val (Localization.AtPrime q) (logVerticalFamily st vert q)) : ℚ) * t : ℚ) =
        (zz.toNat : ℚ) := by
      rw [hzz]
      exact_mod_cast (Int.toNat_of_nonneg hzz0).symm
    exact_mod_cast h1
  have hε0 : ∀ j, 0 ≤ LI.weights (Localization.AtPrime q) (logVerticalFamily st vert q) j :=
    fun j => (LI.weights_nonneg_le _ _ hLL j).1
  have hDw := fun k => hnat _ (hl.1 k).1.le (hdenw m₀ a₀ f₀ x Y u w hl hind k)
  have hDε := fun j => hnat _ (hε0 j) (hdenε j)
  have hA := hl.2.2.2.1
  have hx : ∀ i, x i ∈ maximalIdeal (Localization.AtPrime q) := fun i => by
    rw [← hl.2.1]; exact Ideal.subset_span (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
  have hY : ∀ k, Y k ∈ maximalIdeal (Localization.AtPrime q) := fun k => by
    rw [← hl.2.1]; exact Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨k, rfl⟩)))
  have he : ∀ j, logVerticalFamily st vert q j ∈ maximalIdeal (Localization.AtPrime q) := fun j => by
    rw [← hl.2.1]; exact Ideal.subset_span (Or.inr ⟨j, rfl⟩)
  have hAm : ∀ c : ℝ, 0 < c → c ≤ 1 →
      LI.ideal (Localization.AtPrime q) (logVerticalFamily st vert q) c ≤
        maximalIdeal (Localization.AtPrime q) := fun c hc hc1 => by
    rw [hA c hc hc1]
    exact logPhaseOneQs2_A_le_max x Y w _ _ hx hY he hc
  have hAanti : ∀ b c : ℝ, 0 < b → b ≤ c → c ≤ 1 →
      LI.ideal (Localization.AtPrime q) (logVerticalFamily st vert q) c ≤
        LI.ideal (Localization.AtPrime q) (logVerticalFamily st vert q) b := by
    intro b c hb hbc hc1
    rw [hA b hb (hbc.trans hc1), hA c (hb.trans_le hbc) hc1]
    refine sup_le_sup_left (Ideal.span_mono ?_) _
    rintro g ⟨bb, cc, hr, rfl⟩
    exact ⟨bb, cc, hbc.trans hr, rfl⟩
  have heind : ∀ t : {j : Fin r // j ∈ vert ∧ st.tauElem j ∈ q} → Localization.AtPrime q,
      ∑ j, t j * logVerticalFamily st vert q j ∈ maximalIdeal (Localization.AtPrime q) ^ 2 →
        ∀ j, t j ∈ maximalIdeal (Localization.AtPrime q) := by
    intro t ht j
    let a : Fin r → Localization.AtPrime q := fun i =>
      if hi : i ∈ vert ∧ st.tauElem i ∈ q then t ⟨i, hi⟩ else 0
    have hzero : ∀ i, ¬ (i ∈ vert ∧ st.tauElem i ∈ q) → a i = 0 := fun i hi => dif_neg hi
    have e1 : ∑ i ∈ Finset.univ.filter (fun i => st.tauElem i ∈ q),
          a i * algebraMap st.algebra (Localization.AtPrime q) (st.tauElem i) =
        ∑ i ∈ Finset.univ.filter (fun i => i ∈ vert ∧ st.tauElem i ∈ q),
          a i * algebraMap st.algebra (Localization.AtPrime q) (st.tauElem i) := by
      refine (Finset.sum_subset (fun i hi => ?_) (fun i hi hni => ?_)).symm
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi.2
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hni
        rw [hzero i hni, zero_mul]
    have e2 : ∑ i ∈ Finset.univ.filter (fun i => st.tauElem i ∈ q),
          a i * algebraMap st.algebra (Localization.AtPrime q) (st.tauElem i) =
        ∑ j, t j * logVerticalFamily st vert q j := by
      rw [e1, Finset.sum_subtype (p := fun i => i ∈ vert ∧ st.tauElem i ∈ q) _ (fun i => by simp)
        (fun i => a i * algebraMap st.algebra (Localization.AtPrime q) (st.tauElem i))]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [a, dif_pos y.2, logVerticalFamily]
    have := logPhaseOneEnd_tau_independent st h.s1 h.s5 q hpt a (e2 ▸ ht) j.1 j.2.2
    simpa only [a, dif_pos j.2] using this
  have hepv : ∀ j (hj : j ∈ vert ∧ st.tauElem j ∈ q), ep₀ j =
      (LI.weights (Localization.AtPrime q) (logVerticalFamily st vert q) ⟨j, hj⟩ : ℝ) := by
    intro j hj
    rw [← hep]
    unfold logEpAt
    rw [dif_pos hj]
  have hepnv : ∀ j, j ∉ vert → ep₀ j = sSup {a : ℝ | 0 < a ∧ a ≤ 1 ∧
      algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j) ∈
        LI.ideal (Localization.AtPrime q) (logVerticalFamily st vert q) a} := by
    intro j hj
    rw [← hep]
    unfold logEpAt
    rw [dif_neg (fun h' => hj h'.1), if_neg hj]
  have hep0 : ∀ j, st.tauElem j ∈ q → 0 ≤ ep₀ j := by
    intro j hj
    by_cases hjv : j ∈ vert
    · rw [hepv j ⟨hjv, hj⟩]
      exact_mod_cast hε0 _
    · rw [hepnv j hjv]
      exact Real.sSup_nonneg fun c hc => hc.1.le
  have hep1 : ∀ j, j ∉ vert → ep₀ j ≤ 1 := by
    intro j hj
    rw [hepnv j hj]
    exact Real.sSup_le (fun c hc => hc.2.1) zero_le_one
  have hτlev : ∀ j, st.tauElem j ∈ q → ∀ c : ℝ, 0 < c → c ≤ 1 →
      algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j) ∈
        LI.ideal (Localization.AtPrime q) (logVerticalFamily st vert q) c → c ≤ ep₀ j := by
    intro j hj c hc hc1 hmem
    by_cases hjv : j ∈ vert
    · rw [hepv j ⟨hjv, hj⟩]
      rw [hA c hc hc1] at hmem
      exact logPhaseOneQs2_vert_le x Y u w _ _ hx hY he hind heind ⟨j, hjv, hj⟩ hc hmem
    · rw [hepnv j hjv]
      exact le_csSup ⟨1, fun _ ha => ha.2.1⟩ ⟨hc, hc1, hmem⟩
  have hMC := logPhaseOne_map_centreIdeal LI st vert io₀ ep₀ h ⟨q, hqS⟩
  have hCmap : ∀ c : ℝ, 0 < c → c ≤ 1 →
      (logPhaseOneCentreIdeal LI st vert io₀ ep₀ c).map
          (algebraMap st.algebra (Localization.AtPrime q)) =
        LI.ideal (Localization.AtPrime q) (logVerticalFamily st vert q) c :=
    fun c hc hc1 => (hMC.1 q hpt c hc hc1).1 hqS
  have hChom : ∀ c : ℝ, 0 < c → c ≤ 1 →
      IsHomogeneousIdealOf (logPhaseOneCentreIdeal LI st vert io₀ ep₀ c) :=
    fun c hc hc1 => (logPhaseOne_sigma LI st vert io₀ ep₀ h).2.2 c hc hc1
  obtain ⟨e, z, α, hz, hli, hspan, hB3⟩ := logPhaseOneQs2_basis st h.s1 h.s5 q hpt
    (logPhaseOneCentreIdeal LI st vert io₀ ep₀)
    (LI.ideal (Localization.AtPrime q) (logVerticalFamily st vert q)) ep₀ hCmap hChom hAm hτlev hep0
    (insert (0 : ℝ) (insert 1 (Finset.univ.image fun k => (w k : ℝ))))
    (Finset.mem_insert_self _ _) (by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hc
      rcases hc with rfl | rfl | ⟨k, rfl⟩
      · norm_num
      · norm_num
      · exact ⟨by exact_mod_cast (hl.1 k).1.le, by exact_mod_cast (hl.1 k).2⟩)
  have hzq : ∀ i, z i ∈ q := by
    intro i
    rcases (hz i).2.1.lt_or_eq with hpos | hzero
    · have hm := hAm _ hpos (hz i).2.2.1 (by
        rw [← hCmap _ hpos (hz i).2.2.1]
        exact Ideal.mem_map_of_mem _ ((hz i).2.2.2.2 hpos))
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q _).1 hm
    · exact (hz i).2.2.2.1 hzero.symm
  have hτC : ∀ j, j ∉ vert → 0 < ep₀ j →
      st.tauElem j ∈ logPhaseOneCentreIdeal LI st vert io₀ ep₀ (ep₀ j) := hMC.2.2
  have hMe : ∀ j : {j : Fin r // j ∈ vert ∧ st.tauElem j ∈ q}, logVerticalFamily st vert q j ∈
      phaseOneGen_M st ep₀ q z α
        (LI.weights (Localization.AtPrime q) (logVerticalFamily st vert q) j : ℝ) := by
    intro j
    have := phaseOneGen_tau_mem_M st ep₀ z α j.1 j.2.2
    rw [hepv j.1 j.2] at this
    exact this
  have hSp : ∀ c b : ℝ, 0 < b → b ≤ c → c ≤ 1 →
      Ideal.span ((fun i => algebraMap st.algebra (Localization.AtPrime q) (z i)) '' {i | c ≤ α i} ∪
        (fun j => algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j)) ''
          {j | st.tauElem j ∈ q ∧ c ≤ ep₀ j}) ≤
        LI.ideal (Localization.AtPrime q) (logVerticalFamily st vert q) b ⊓
          phaseOneGen_M st ep₀ q z α b := by
    intro c b hb hbc hc1
    refine Ideal.span_le.2 ?_
    rintro _ (⟨i, hi, rfl⟩ | ⟨j, ⟨hj, hjc⟩, rfl⟩)
    · have hi' : c ≤ α i := hi
      have hαpos : 0 < α i := lt_of_lt_of_le hb (hbc.trans hi')
      refine ⟨hAanti b (α i) hb (hbc.trans hi') (hz i).2.2.1 ?_,
        phaseOneGen_M_antitone st ep₀ z α (hbc.trans hi') (phaseOneGen_z_mem_M st ep₀ z α i)⟩
      rw [← hCmap _ hαpos (hz i).2.2.1]
      exact Ideal.mem_map_of_mem _ ((hz i).2.2.2.2 hαpos)
    · refine ⟨?_, phaseOneGen_M_antitone st ep₀ z α (hbc.trans hjc)
        (phaseOneGen_tau_mem_M st ep₀ z α j hj)⟩
      by_cases hjv : j ∈ vert
      · set jj : {j : Fin r // j ∈ vert ∧ st.tauElem j ∈ q} := ⟨j, hjv, hj⟩ with hjj
        rw [hA b hb (hbc.trans hc1)]
        refine Submodule.mem_sup_right (Ideal.subset_span ⟨0, Pi.single jj 1, ?_, ?_⟩)
        · simp only [Pi.zero_apply, Nat.cast_zero, zero_mul, Finset.sum_const_zero, zero_add]
          rw [logPhaseOneQs2_wt_single (fun j' => (LI.weights (Localization.AtPrime q)
            (logVerticalFamily st vert q) j' : ℝ)) jj, ← hepv j ⟨hjv, hj⟩]
          exact hbc.trans hjc
        · simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul]
          rw [logPhaseOneQs2_prod_single]
          rfl
      · have hle1 := hep1 j hjv
        have hpos : 0 < ep₀ j := by linarith
        refine hAanti b (ep₀ j) hb (hbc.trans hjc) hle1 ?_
        rw [← hCmap _ hpos hle1]
        exact Ideal.mem_map_of_mem _ (hτC j hjv hpos)
  have hB3' : ∀ c : ℝ, (c = 1 ∨ ∃ k, c = (w k : ℝ)) →
      ∀ y ∈ LI.ideal (Localization.AtPrime q) (logVerticalFamily st vert q) c,
        y ∈ Ideal.span ((fun i => algebraMap st.algebra (Localization.AtPrime q) (z i)) ''
            {i | c ≤ α i} ∪
          (fun j => algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j)) ''
            {j | st.tauElem j ∈ q ∧ c ≤ ep₀ j}) ⊔ maximalIdeal (Localization.AtPrime q) ^ 2 := by
    intro c hc y hy
    rcases hc with rfl | ⟨k, rfl⟩
    · exact hB3 1 (by simp) one_pos le_rfl y hy
    · exact hB3 _ (by simp) (by exact_mod_cast (hl.1 k).1) (by exact_mod_cast (hl.1 k).2) y hy
  have hAM := logPhaseOneQs2_key x Y u w (logVerticalFamily st vert q)
    (LI.weights (Localization.AtPrime q) (logVerticalFamily st vert q))
    (LI.ideal (Localization.AtPrime q) (logVerticalFamily st vert q)) (phaseOneGen_M st ep₀ q z α)
    (fun c => Ideal.span ((fun i => algebraMap st.algebra (Localization.AtPrime q) (z i)) ''
        {i | c ≤ α i} ∪
      (fun j => algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j)) ''
        {j | st.tauElem j ∈ q ∧ c ≤ ep₀ j}))
    hA hl.1 hε0 hY he hind _ hD hDw hDε
    (fun b b' hbb => phaseOneGen_M_antitone st ep₀ z α hbb)
    (fun b b' => phaseOneGen_M_mul st ep₀ z α b b') hMe hSp hB3'
  have hMpow : ∀ (y : Localization.AtPrime q) (c : ℝ) (k : ℕ), y ∈ phaseOneGen_M st ep₀ q z α c →
      y ^ k ∈ phaseOneGen_M st ep₀ q z α (k * c) := by
    intro y c k hy
    induction k with
    | zero => simp [phaseOneGen_M_eq_top st ep₀ (q := q) z α (le_refl (0 : ℝ))]
    | succ k ih =>
      rw [pow_succ]
      have := phaseOneGen_M_mul st ep₀ z α _ _ (Ideal.mul_mem_mul ih hy)
      convert this using 2
      push_cast
      ring
  refine ⟨e, z, α, fun i => ⟨(hz i).1.1, (hz i).1.2, (hz i).2.1, (hz i).2.2.1, (hz i).2.2.2.1,
    (hz i).2.2.2.2⟩, ?_, ?_, fun a => ?_⟩
  · have hT : Set.range (fun i => algebraMap st.algebra (Localization.AtPrime q) (z i)) ∪
        (fun j => algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j)) ''
          {j | st.tauElem j ∈ q} ⊆ maximalIdeal (Localization.AtPrime q) := by
      rintro _ (⟨i, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q _).2 (hzq i)
      · exact phaseOneGen_tau_mem_maximalIdeal st q j hj
    refine span_eq_maximalIdeal_of_cotClass hT ?_
    rw [eq_top_iff, ← hspan]
    refine Submodule.span_mono ?_
    rintro _ ⟨t, rfl⟩
    cases t with
    | inl i => exact ⟨_, Or.inl ⟨i, rfl⟩, rfl⟩
    | inr j => exact ⟨_, Or.inr ⟨j.1, j.2, rfl⟩, rfl⟩
  · have h1 := finrank_span_eq_card hli
    rw [hspan, finrank_top] at h1
    rw [h1, Fintype.card_sum, Fintype.card_fin, ← Nat.card_eq_fintype_card]
    congr 1
  · change _ = phaseOneGen_M st ep₀ q z α a
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap, logPhaseOneQs2_le_iff]
      intro m b γ hb hγ hs
      rw [← Ideal.map_le_iff_le_comap, Ideal.map_mul, Ideal.map_span, Set.image_singleton]
      have hmp : Ideal.map (algebraMap st.algebra (Localization.AtPrime q))
          (∏ i, logPhaseOneCentreIdeal LI st vert io₀ ep₀ (b i)) =
          ∏ i, Ideal.map (algebraMap st.algebra (Localization.AtPrime q))
            (logPhaseOneCentreIdeal LI st vert io₀ ep₀ (b i)) :=
        map_prod (Ideal.mapHom (algebraMap st.algebra (Localization.AtPrime q))) _ _
      rw [hmp]
      refine le_trans (Ideal.mul_mono ?_ ?_) ((phaseOneGen_M_mul st ep₀ z α _ _).trans
        (phaseOneGen_M_antitone st ep₀ z α hs))
      · refine le_trans (Finset.prod_le_prod' fun i _ => ?_)
          (phaseOneGeneration_prod_le st ep₀ q z α b Finset.univ)
        rw [hCmap _ (hb i).1 (hb i).2]
        exact hAM _ (hb i).1 (hb i).2
      · rw [Ideal.span_le, Set.singleton_subset_iff, map_prod]
        refine phaseOneGeneration_prod_le st ep₀ q z α (fun j => (γ j : ℝ) * ep₀ j) Finset.univ
          (Ideal.prod_mem_prod fun j _ => ?_)
        rw [map_pow]
        by_cases hjq : st.tauElem j ∈ q
        · exact hMpow _ _ _ (phaseOneGen_tau_mem_M st ep₀ z α j hjq)
        · have h0 : (γ j : ℝ) * ep₀ j = 0 := by
            by_cases hγj : γ j = 0
            · simp [hγj]
            · have hjv := hγ j hγj
              have : ep₀ j = 0 := by
                rw [← hep]
                unfold logEpAt
                rw [dif_neg (fun h' => hjq h'.2), if_pos hjv]
              simp [this]
          rw [h0, phaseOneGen_M_eq_top st ep₀ z α le_rfl]
          exact Submodule.mem_top
    · rw [phaseOneGen_M, Ideal.span_le]
      rintro g ⟨β, γ, hγq, hw, rfl⟩
      apply Ideal.mem_map_of_mem
      have hzmem : ∀ i, z i ∈ logGeneratedFiltration vert (logPhaseOneCentreIdeal LI st vert io₀ ep₀)
          st.tauElem ep₀ (α i) := by
        intro i
        rcases (hz i).2.1.lt_or_eq with hpos | hzero
        · exact logPhaseOneQs2_G_le vert _ st.tauElem ep₀ hpos (hz i).2.2.1 ((hz i).2.2.2.2 hpos)
        · rw [← hzero, logPhaseOneQs2_eq_top vert _ st.tauElem ep₀ le_rfl]
          exact Submodule.mem_top
      have hτmem : ∀ j, st.tauElem j ∈ q → st.tauElem j ∈ logGeneratedFiltration vert
          (logPhaseOneCentreIdeal LI st vert io₀ ep₀) st.tauElem ep₀ (ep₀ j) := by
        intro j hj
        by_cases hjv : j ∈ vert
        · exact logPhaseOneQs2_T_mem vert _ st.tauElem ep₀ hjv
        · rcases lt_or_ge 0 (ep₀ j) with hpos | hle0
          · exact logPhaseOneQs2_G_le vert _ st.tauElem ep₀ hpos (hep1 j hjv) (hτC j hjv hpos)
          · rw [logPhaseOneQs2_eq_top vert _ st.tauElem ep₀ hle0]
            exact Submodule.mem_top
      have h1 := logPhaseOneQs2_prod_mem vert (logPhaseOneCentreIdeal LI st vert io₀ ep₀)
        st.tauElem ep₀ Finset.univ z α (fun i => β i) (fun i _ _ => hzmem i)
      have h2 := logPhaseOneQs2_prod_mem vert (logPhaseOneCentreIdeal LI st vert io₀ ep₀)
        st.tauElem ep₀ Finset.univ st.tauElem ep₀ (fun j => γ j) (fun j _ hj => hτmem j (hγq j hj))
      exact logPhaseOneQs2_antitone vert _ st.tauElem ep₀ hw
        (logPhaseOneQs2_mem_mul vert _ st.tauElem ep₀ h1 h2)

theorem logPhaseOne_filtration_generated (h : LogPhaseOneSetting LI st vert io₀) {N Nbig : ℕ}
    {e : Fin r → ℕ} (hD : LogPhaseOneStepData LI st vert io₀ ep₀ N Nbig e) :
    (∀ i, IsHomogeneousIdealOf (logPhaseOneFiltration LI st vert io₀ ep₀ N i)) ∧
    (∀ i : ℤ, i ≤ 0 → logPhaseOneFiltration LI st vert io₀ ep₀ N i = ⊤) ∧
    ∃ (n : ℕ) (g : Fin n → st.algebra) (lev : Fin n → ℕ),
      (∀ t, ((g t : st.algebra) : Laurent R r).IsHomogeneous ∧ 1 ≤ lev t ∧ lev t ≤ Nbig) ∧
      ∀ i : ℤ, logPhaseOneFiltration LI st vert io₀ ep₀ N i =
        Ideal.span {x | ∃ β : Fin n →₀ ℕ, i ≤ ∑ t, (β t : ℤ) * lev t ∧ x = ∏ t, g t ^ β t} := by
  classical
  have _ := h.noetherian
  have _ : Algebra.FiniteType R st.algebra := (Subalgebra.fg_iff_finiteType _).1 h.s1
  have _ : IsNoetherianRing st.algebra := Algebra.FiniteType.isNoetherianRing R st.algebra
  obtain ⟨M, hM⟩ := hD.even_N
  have hN := hD.pos_N
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hMr : (N : ℝ) = M + M := by exact_mod_cast hM
  have hmin := (logPhaseOne_sigma LI st vert io₀ ep₀ h).1
  have hChom := (logPhaseOne_sigma LI st vert io₀ ep₀ h).2.2
  have hround : ∀ b : ℝ, 0 < b → b ≤ 1 → ∃ j : ℕ, j < M ∧ b ≤ (2 * (j : ℝ) + 2) / N ∧
      logPhaseOneCentreIdeal LI st vert io₀ ep₀ b =
        logPhaseOneCentreIdeal LI st vert io₀ ep₀ ((2 * (j : ℝ) + 2) / N) := by
    intro b hb0 hb1
    set c : ℤ := ⌈b * N / 2⌉ with hc
    have hc1 : b * N / 2 ≤ (c : ℝ) := Int.le_ceil _
    have hc2 : (c : ℝ) < b * N / 2 + 1 := Int.ceil_lt_add_one _
    have hbN : b * N ≤ N := by nlinarith
    have hcM : c ≤ (M : ℤ) := Int.ceil_le.2 (by push_cast; linarith)
    have hc0 : 0 < c := Int.ceil_pos.2 (by positivity)
    have hz0 : (0 : ℤ) ≤ c - 1 := by omega
    have hzN : 2 * (c - 1) + 2 ≤ (N : ℤ) := by
      have : (N : ℤ) = M + M := by exact_mod_cast hM
      omega
    have hlt : 2 * ((c - 1 : ℤ) : ℝ) / N < b := by
      rw [div_lt_iff₀ hNr]
      push_cast
      linarith
    have hle' : b ≤ (2 * ((c - 1 : ℤ) : ℝ) + 2) / N := by
      rw [le_div_iff₀ hNr]
      push_cast
      linarith
    have hjc : (((c - 1).toNat : ℕ) : ℝ) = ((c - 1 : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hz0
    refine ⟨(c - 1).toNat, by omega, ?_, ?_⟩
    · rw [hjc]
      exact hle'
    · rw [hjc]
      unfold logPhaseOneCentreIdeal
      refine iInf_congr fun n => iInf_congr fun hn => ?_
      rw [hD.const n (hmin hn) (Ideal.IsMinimalPrime.isPrime hn) (c - 1) b hz0 hzN hlt hle']
  have hlevel : ∀ j : ℕ, j < M → 0 < (2 * (j : ℝ) + 2) / N ∧ (2 * (j : ℝ) + 2) / N ≤ 1 := by
    intro j hj
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hNr]
    have : 2 * j + 2 ≤ N := by omega
    exact_mod_cast this
  have hF : ∀ j : ℕ, ∃ F : Finset st.algebra, j < M →
      (∀ x ∈ F, (x : Laurent R r).IsHomogeneous) ∧
        Ideal.span (F : Set st.algebra) =
          logPhaseOneCentreIdeal LI st vert io₀ ep₀ ((2 * (j : ℝ) + 2) / N) := by
    intro j
    by_cases hj : j < M
    · obtain ⟨F, hF1, hF2⟩ := filtrationGen_exists_finset st _
        (hChom _ (hlevel j hj).1 (hlevel j hj).2)
      exact ⟨F, fun _ => ⟨hF1, hF2⟩⟩
    · exact ⟨∅, fun h' => absurd h' hj⟩
  choose F hF using hF
  set P : Finset (st.algebra × ℕ) :=
    (Finset.range M).biUnion (fun j => (F j).image fun x => (x, 2 * j + 2)) ∪
      (Finset.univ.filter (fun k => k ∈ vert ∧ 1 ≤ e k)).image (fun k => (st.tauElem k, e k))
    with hP
  have hPmem : ∀ p ∈ P, (∃ j, j < M ∧ p.1 ∈ F j ∧ p.2 = 2 * j + 2) ∨
      (∃ k, k ∈ vert ∧ 1 ≤ e k ∧ p = (st.tauElem k, e k)) := by
    intro p hp
    rcases Finset.mem_union.1 hp with hp | hp
    · obtain ⟨j, hj, hy⟩ := Finset.mem_biUnion.1 hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact Or.inl ⟨j, Finset.mem_range.1 hj, hx, rfl⟩
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hp
      exact Or.inr ⟨k, (Finset.mem_filter.1 hk).2.1, (Finset.mem_filter.1 hk).2.2, rfl⟩
  have hPinF : ∀ j, j < M → ∀ x ∈ F j, (x, 2 * j + 2) ∈ P := fun j hj x hx =>
    Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj, Finset.mem_image.2 ⟨x, hx, rfl⟩⟩)
  have hPinT : ∀ k, k ∈ vert → 1 ≤ e k → (st.tauElem k, e k) ∈ P := fun k hk hek =>
    Finset.mem_union_right _
      (Finset.mem_image.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk, hek⟩, rfl⟩)
  let g : Fin P.card → st.algebra := fun t => (P.equivFin.symm t).1.1
  let lev : Fin P.card → ℕ := fun t => (P.equivFin.symm t).1.2
  have hgl : ∀ t, (∃ j, j < M ∧ g t ∈ F j ∧ lev t = 2 * j + 2) ∨
      (∃ k, k ∈ vert ∧ 1 ≤ e k ∧ (g t, lev t) = (st.tauElem k, e k)) := fun t =>
    hPmem _ (P.equivFin.symm t).2
  have hgP : ∀ p (hp : p ∈ P), g (P.equivFin ⟨p, hp⟩) = p.1 ∧ lev (P.equivFin ⟨p, hp⟩) = p.2 :=
    fun p hp => by simp [g, lev]
  have hep : ∀ k, ep₀ k = (e k : ℝ) / N := by
    intro k
    rw [hD.e_eq k]
    field_simp
  have hlevb : ∀ t, 1 ≤ lev t ∧ lev t ≤ Nbig := by
    intro t
    rcases hgl t with ⟨j, hj, -, hl⟩ | ⟨k, -, hek, hgk⟩
    · have := hD.le_Nbig
      omega
    · have hl : lev t = e k := (Prod.mk.inj hgk).2
      rw [hl]
      exact ⟨hek, hD.e_le k⟩
  have hgh : ∀ t, ((g t : st.algebra) : Laurent R r).IsHomogeneous := by
    intro t
    rcases hgl t with ⟨j, hj, hx, -⟩ | ⟨k, -, -, hgk⟩
    · exact (hF j hj).1 _ hx
    · rw [(Prod.mk.inj hgk).1]
      exact ⟨Pi.single k 1, Laurent.monomial_isHomogeneousOfDegree _ _⟩
  have hgFF : ∀ t, g t ∈ logGeneratedFiltration vert (logPhaseOneCentreIdeal LI st vert io₀ ep₀)
      st.tauElem ep₀ ((lev t : ℝ) / N) := by
    intro t
    rcases hgl t with ⟨j, hj, hx, hl⟩ | ⟨k, hk, -, hgk⟩
    · have hcast : ((lev t : ℕ) : ℝ) = 2 * (j : ℝ) + 2 := by rw [hl]; push_cast; ring
      rw [hcast]
      refine logPhaseOneQs2_G_le vert _ st.tauElem ep₀ (hlevel j hj).1 (hlevel j hj).2 ?_
      rw [← (hF j hj).2]
      exact Ideal.subset_span (Finset.mem_coe.2 hx)
    · rw [(Prod.mk.inj hgk).1, (Prod.mk.inj hgk).2, ← hep k]
      exact logPhaseOneQs2_T_mem vert _ st.tauElem ep₀ hk
  have hM0 : filtrationGen_monomialIdeal g lev 0 = ⊤ :=
    (Ideal.eq_top_iff_one _).2 (filtrationGen_one_mem_monomialIdeal g lev)
  have hMpow : ∀ (y : st.algebra) (L : ℤ) (k : ℕ), y ∈ filtrationGen_monomialIdeal g lev L →
      y ^ k ∈ filtrationGen_monomialIdeal g lev (k * L) := by
    intro y L k hy
    induction k with
    | zero => simpa using filtrationGen_one_mem_monomialIdeal g lev
    | succ k ih =>
      rw [pow_succ]
      have := filtrationGen_monomialIdeal_mul g lev _ _ (Ideal.mul_mem_mul ih hy)
      convert this using 2
      push_cast
      ring
  have hMprod : ∀ {κ : Type} (s : Finset κ) (L : κ → ℤ),
      ∏ k ∈ s, filtrationGen_monomialIdeal g lev (L k) ≤
        filtrationGen_monomialIdeal g lev (∑ k ∈ s, L k) := by
    intro κ s L
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty, hM0]
      exact le_top
    | insert k s hk ih =>
      rw [Finset.prod_insert hk, Finset.sum_insert hk]
      exact (Ideal.mul_mono_right ih).trans (filtrationGen_monomialIdeal_mul g lev _ _)
  have hN0 : (N : ℝ) ≠ 0 := hNr.ne'
  have hleM : ∀ i : ℤ, logGeneratedFiltration vert (logPhaseOneCentreIdeal LI st vert io₀ ep₀)
      st.tauElem ep₀ ((i : ℝ) / N) ≤ filtrationGen_monomialIdeal g lev i := by
    intro i
    rw [logPhaseOneQs2_le_iff]
    intro m b γ hb hγ hs
    choose jj hjj using fun l : Fin m => hround (b l) (hb l).1 (hb l).2
    have hCl : ∀ l, logPhaseOneCentreIdeal LI st vert io₀ ep₀ (b l) ≤
        filtrationGen_monomialIdeal g lev ((2 * jj l + 2 : ℕ) : ℤ) := by
      intro l
      rw [(hjj l).2.2, ← (hF (jj l) (hjj l).1).2]
      refine Ideal.span_le.2 fun x hx => ?_
      have hxP := hPinF (jj l) (hjj l).1 x (Finset.mem_coe.1 hx)
      obtain ⟨h1, h2⟩ := hgP _ hxP
      have := filtrationGen_mem_monomialIdeal g lev (P.equivFin ⟨_, hxP⟩)
      rw [h1, h2] at this
      exact this
    have hτ : ∏ k, st.tauElem k ^ γ k ∈
        filtrationGen_monomialIdeal g lev (∑ k, (γ k : ℤ) * e k) := by
      refine hMprod Finset.univ _ (Ideal.prod_mem_prod fun k _ => ?_)
      by_cases hγk : γ k = 0
      · rw [hγk, pow_zero]
        simp only [Nat.cast_zero, zero_mul]
        exact filtrationGen_one_mem_monomialIdeal g lev
      · have hkv := hγ k hγk
        by_cases hek : 1 ≤ e k
        · have hkP := hPinT k hkv hek
          obtain ⟨h1, h2⟩ := hgP _ hkP
          have := filtrationGen_mem_monomialIdeal g lev (P.equivFin ⟨_, hkP⟩)
          rw [h1, h2] at this
          exact hMpow _ _ _ this
        · have he0 : e k = 0 := by omega
          rw [he0]
          simp only [Nat.cast_zero, mul_zero, hM0]
          exact Submodule.mem_top
    have hineq : i ≤ ∑ l, ((2 * jj l + 2 : ℕ) : ℤ) + ∑ k, (γ k : ℤ) * e k := by
      have h1 : (i : ℝ) / N ≤
          (((∑ l, ((2 * jj l + 2 : ℕ) : ℤ) + ∑ k, (γ k : ℤ) * e k : ℤ)) : ℝ) / N := by
        refine hs.trans ?_
        push_cast
        rw [add_div, Finset.sum_div, Finset.sum_div]
        refine add_le_add (Finset.sum_le_sum fun l _ => (hjj l).2.1)
          (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
        rw [hep k]
        ring
      have h2 := (div_le_div_iff_of_pos_right hNr).1 h1
      exact_mod_cast h2
    calc (∏ l, logPhaseOneCentreIdeal LI st vert io₀ ep₀ (b l)) *
          Ideal.span {∏ k, st.tauElem k ^ γ k}
        ≤ filtrationGen_monomialIdeal g lev (∑ l, ((2 * jj l + 2 : ℕ) : ℤ)) *
            filtrationGen_monomialIdeal g lev (∑ k, (γ k : ℤ) * e k) :=
          Ideal.mul_mono ((Finset.prod_le_prod' fun l _ => hCl l).trans (hMprod Finset.univ _))
            (Ideal.span_le.2 (Set.singleton_subset_iff.2 hτ))
      _ ≤ _ := (filtrationGen_monomialIdeal_mul g lev _ _).trans
          (filtrationGen_monomialIdeal_antitone g lev hineq)
  have hgeM : ∀ i : ℤ, filtrationGen_monomialIdeal g lev i ≤ logGeneratedFiltration vert
      (logPhaseOneCentreIdeal LI st vert io₀ ep₀) st.tauElem ep₀ ((i : ℝ) / N) := by
    intro i
    refine Ideal.span_le.2 ?_
    rintro x ⟨β, hβ, rfl⟩
    have h1 := logPhaseOneQs2_prod_mem vert (logPhaseOneCentreIdeal LI st vert io₀ ep₀)
      st.tauElem ep₀ Finset.univ g (fun t => (lev t : ℝ) / N) (fun t => β t) (fun t _ _ => hgFF t)
    refine logPhaseOneQs2_antitone vert _ st.tauElem ep₀ ?_ h1
    have hi : (i : ℝ) ≤ ((∑ t, (β t : ℤ) * lev t : ℤ) : ℝ) := by exact_mod_cast hβ
    push_cast at hi
    rw [div_le_iff₀ hNr]
    refine hi.trans (le_of_eq ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    field_simp
  have hrep : ∀ i : ℤ, logPhaseOneFiltration LI st vert io₀ ep₀ N i =
      filtrationGen_monomialIdeal g lev i := fun i => le_antisymm (hleM i) (hgeM i)
  refine ⟨fun i => ?_, fun i hi => ?_, P.card, g, lev, fun t => ⟨hgh t, hlevb t⟩, hrep⟩
  · rw [hrep i]
    refine phaseOneA_isHomogeneous_span st.algebra_isGraded _ ?_
    rintro x ⟨β, -, rfl⟩
    exact filtrationGen_isHomogeneous_prod st g hgh β
  · show logGeneratedFiltration vert _ st.tauElem ep₀ ((i : ℝ) / N) = ⊤
    refine logPhaseOneQs2_eq_top vert _ st.tauElem ep₀ ?_
    have : (i : ℝ) ≤ 0 := by exact_mod_cast hi
    exact div_nonpos_of_nonpos_of_nonneg this hNr.le

theorem logPhaseOneQs4_isLevelSuccessor (D : st.StageFiltration) {FF : ℤ → Ideal st.algebra}
    {e : Fin r → ℕ} (hFF : D.FF = FF) (hnu : D.nu = 1) (he : D.eps = e) (M j : ℕ) (hM : 1 ≤ M) :
    IsLevelSuccessor st FF e (D.next M j hM) := by
  intro l c a
  have hw : D.degreeMap (Fin.snoc l c) = Fin.snoc l (c - ∑ i, (e i : ℤ) * l i) := by
    simp [AffineStage.StageFiltration.degreeMap, hnu, he]
  show a ∈ D.plusIdeal (D.degreeMap (Fin.snoc l c)) ↔ _
  rw [hw]
  simp only [AffineStage.StageFiltration.plusIdeal, Fin.init_snoc, Fin.snoc_last, neg_sub,
    Submodule.mem_inf, Submodule.mem_comap, AffineStage.idealImage, Submodule.mem_map,
    Submodule.restrictScalars_mem, hFF]
  constructor
  · rintro ⟨ha, y, hy, hyx⟩
    refine ⟨st.monomial_mem_algebra ha, ?_⟩
    have : y = ⟨_, st.monomial_mem_algebra ha⟩ := Subtype.ext hyx
    rw [← this]
    exact hy
  · rintro ⟨h, hmem⟩
    refine ⟨?_, ⟨_, h⟩, hmem, rfl⟩
    have := h l
    simpa [Laurent.monomial, AddMonoidAlgebra.coeff_single] using this

section LogFiltrationQs5s

variable {A : Type*} [CommRing A] {nQ : ℕ} (vQ : Finset (Fin nQ)) (G : ℝ → Ideal A) (T : Fin nQ → A)
  (ε : Fin nQ → ℝ)

private theorem logPhaseOneQs5s_term_le {a : ℝ} {m : ℕ} (b : Fin m → ℝ) (γ : Fin nQ → ℕ)
    (hb : ∀ i, 0 < b i ∧ b i ≤ 1) (hγ : ∀ j, γ j ≠ 0 → j ∈ vQ)
    (ha : a ≤ ∑ i, b i + ∑ j, (γ j : ℝ) * ε j) :
    (∏ i, G (b i)) * Ideal.span {∏ j, T j ^ γ j} ≤ logGeneratedFiltration vQ G T ε a :=
  le_iSup_of_le m (le_iSup_of_le b (le_iSup_of_le γ (le_iSup_of_le ⟨hb, hγ, ha⟩ le_rfl)))

private theorem logPhaseOneQs5s_le_iff (a : ℝ) (J : Ideal A) :
    logGeneratedFiltration vQ G T ε a ≤ J ↔
      ∀ (m : ℕ) (b : Fin m → ℝ) (γ : Fin nQ → ℕ), (∀ i, 0 < b i ∧ b i ≤ 1) →
        (∀ j, γ j ≠ 0 → j ∈ vQ) → a ≤ ∑ i, b i + ∑ j, (γ j : ℝ) * ε j →
          (∏ i, G (b i)) * Ideal.span {∏ j, T j ^ γ j} ≤ J := by
  simp only [logGeneratedFiltration, iSup_le_iff, and_imp]

private theorem logPhaseOneQs5s_eq_top {a : ℝ} (ha : a ≤ 0) :
    logGeneratedFiltration vQ G T ε a = ⊤ := by
  refine eq_top_iff.2 ?_
  have := logPhaseOneQs5s_term_le vQ G T ε (m := 0) (a := a) Fin.elim0 0 (fun i => i.elim0)
    (fun j h => absurd rfl h) (by simpa using ha)
  simpa using this

private theorem logPhaseOneQs5s_antitone {a a' : ℝ} (h : a ≤ a') :
    logGeneratedFiltration vQ G T ε a' ≤ logGeneratedFiltration vQ G T ε a := by
  rw [logPhaseOneQs5s_le_iff]
  intro m b γ hb hγ hs
  exact logPhaseOneQs5s_term_le vQ G T ε b γ hb hγ (h.trans hs)

private theorem logPhaseOneQs5s_mul (a a' : ℝ) :
    logGeneratedFiltration vQ G T ε a * logGeneratedFiltration vQ G T ε a' ≤
      logGeneratedFiltration vQ G T ε (a + a') := by
  simp only [logGeneratedFiltration, Ideal.iSup_mul, Ideal.mul_iSup]
  refine iSup_le fun m => iSup_le fun b => iSup_le fun γ => iSup_le fun hc => ?_
  refine iSup_le fun m' => iSup_le fun b' => iSup_le fun γ' => iSup_le fun hc' => ?_
  have key := logPhaseOneQs5s_term_le vQ G T ε (a := a + a') (Fin.append b b') (γ + γ')
    (fun i => by refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hc.1, hc'.1])
    (fun j hj => by
      by_cases h0 : γ j = 0
      · exact hc'.2.1 j (by simpa [h0] using hj)
      · exact hc.2.1 j h0)
    (by
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, Pi.add_apply, Nat.cast_add, add_mul,
        Finset.sum_add_distrib]
      linarith [hc.2.2, hc'.2.2])
  rw [Fin.prod_univ_add] at key
  simp only [Fin.append_left, Fin.append_right, Pi.add_apply, pow_add,
    Finset.prod_mul_distrib] at key
  refine le_trans (le_of_eq ?_) key
  rw [← Ideal.span_singleton_mul_span_singleton]
  ring

private theorem logPhaseOneQs5s_mem_mul {x y : A} {a a' : ℝ}
    (hx : x ∈ logGeneratedFiltration vQ G T ε a) (hy : y ∈ logGeneratedFiltration vQ G T ε a') :
    x * y ∈ logGeneratedFiltration vQ G T ε (a + a') :=
  logPhaseOneQs5s_mul vQ G T ε a a' (Ideal.mul_mem_mul hx hy)

private theorem logPhaseOneQs5s_pow_mem {y : A} {a : ℝ}
    (hy : y ∈ logGeneratedFiltration vQ G T ε a) (n : ℕ) :
    y ^ n ∈ logGeneratedFiltration vQ G T ε (n * a) := by
  induction n with
  | zero => simp [logPhaseOneQs5s_eq_top vQ G T ε (le_refl (0 : ℝ))]
  | succ n ih =>
    rw [pow_succ]
    have := logPhaseOneQs5s_mem_mul vQ G T ε ih hy
    convert this using 2
    push_cast
    ring

private theorem logPhaseOneQs5s_prod_pow_mem {ι : Type*} (s : Finset ι) (y : ι → A) (c : ι → ℝ)
    (n : ι → ℕ) (hy : ∀ t ∈ s, y t ∈ logGeneratedFiltration vQ G T ε (c t)) :
    ∏ t ∈ s, y t ^ n t ∈ logGeneratedFiltration vQ G T ε (∑ t ∈ s, (n t : ℝ) * c t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [logPhaseOneQs5s_eq_top vQ G T ε (le_refl (0 : ℝ))]
  | insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht]
    exact logPhaseOneQs5s_mem_mul vQ G T ε
      (logPhaseOneQs5s_pow_mem vQ G T ε (hy t (Finset.mem_insert_self _ _)) _)
      (ih fun t' ht' => hy t' (Finset.mem_insert_of_mem ht'))

private theorem logPhaseOneQs5s_G_le {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    G b ≤ logGeneratedFiltration vQ G T ε b := by
  have := logPhaseOneQs5s_term_le vQ G T ε (m := 1) (a := b) (fun _ => b) 0
    (fun _ => ⟨hb, hb1⟩) (fun j h => absurd rfl h) (by simp)
  simpa using this

private theorem logPhaseOneQs5s_not_le (J : Ideal A) [J.IsPrime] (h1 : ¬ G 1 ≤ J) (a : ℝ) :
    ¬ logGeneratedFiltration vQ G T ε a ≤ J := by
  intro h
  obtain ⟨x, hx, hxJ⟩ := Set.not_subset.1 h1
  have h2 : x ∈ logGeneratedFiltration vQ G T ε 1 :=
    logPhaseOneQs5s_G_le vQ G T ε one_pos le_rfl hx
  have h3 := logPhaseOneQs5s_pow_mem vQ G T ε h2 ⌈a⌉₊
  have h4 : x ^ ⌈a⌉₊ ∈ logGeneratedFiltration vQ G T ε a :=
    logPhaseOneQs5s_antitone vQ G T ε (by simpa using Nat.le_ceil a) h3
  exact hxJ (Ideal.IsPrime.mem_of_pow_mem ‹_› _ (h h4))

private theorem logPhaseOneQs5s_odd_le_gen {N : ℕ} (hN : Even N) (hN0 : 0 < N) {e : Fin nQ → ℕ}
    (he : ∀ j, (e j : ℝ) = N * ε j) (heven : ∀ j, Even (e j))
    (hG : ∀ (i : ℤ) (a : ℝ), 0 ≤ i → 2 * i + 2 ≤ (N : ℤ) → 2 * i / (N : ℝ) < a →
      a ≤ (2 * i + 2) / N → G a = G ((2 * i + 2) / N))
    {i : ℤ} (hi : Odd i) :
    logGeneratedFiltration vQ G T ε ((i : ℝ) / N) ≤
      logGeneratedFiltration vQ G T ε (((i + 1 : ℤ) : ℝ) / N) := by
  rw [logPhaseOneQs5s_le_iff]
  intro m b γ hb hγ hs
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  obtain ⟨M, hM⟩ := hN
  set n : Fin m → ℤ := fun k => ⌈(N : ℝ) * b k / 2⌉ with hn_def
  have hn : ∀ k, 0 < n k := fun k => Int.ceil_pos.2 (by have := (hb k).1; positivity)
  have hnN : ∀ k, 2 * n k ≤ N := by
    intro k
    have h1 : n k ≤ M := by
      refine Int.ceil_le.2 ?_
      have := (hb k).2
      have hMr : (N : ℝ) = M + M := by exact_mod_cast hM
      rw [hMr]
      push_cast
      nlinarith [(hb k).1]
    omega
  have hG' : ∀ k, G (b k) = G (2 * n k / N) := by
    intro k
    have h1 : (N : ℝ) * b k / 2 ≤ n k := Int.le_ceil _
    have h2 : (n k : ℝ) < (N : ℝ) * b k / 2 + 1 := Int.ceil_lt_add_one _
    have := hG (n k - 1) (b k) (by linarith [hn k]) (by linarith [hnN k]) (by
      rw [div_lt_iff₀ hNr]
      push_cast
      linarith) (by
      rw [le_div_iff₀ hNr]
      push_cast
      linarith)
    rw [this]
    congr 1
    push_cast
    ring
  choose c hc using heven
  have hε : ∀ j, ε j * N = 2 * (c j : ℝ) := by
    intro j
    have h1 := he j
    rw [hc j] at h1
    push_cast at h1
    linarith
  have hsum : (((i + 1 : ℤ) : ℝ) / N) ≤ ∑ k, 2 * (n k : ℝ) / N + ∑ j, (γ j : ℝ) * ε j := by
    have h3 : (i : ℝ) ≤ (∑ k, b k + ∑ j, (γ j : ℝ) * ε j) * N := by
      rw [div_le_iff₀ hNr] at hs
      exact hs
    have h4 : (∑ k, b k + ∑ j, (γ j : ℝ) * ε j) * N ≤
        ∑ k, 2 * (n k : ℝ) + ∑ j, 2 * ((γ j : ℝ) * c j) := by
      rw [add_mul, Finset.sum_mul, Finset.sum_mul]
      refine add_le_add (Finset.sum_le_sum fun k _ => ?_) (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
      · have : (N : ℝ) * b k / 2 ≤ n k := Int.le_ceil _
        linarith
      · rw [mul_assoc, hε j]
        ring
    have hS : (((∑ k, 2 * n k + ∑ j, 2 * ((γ j : ℤ) * c j) : ℤ)) : ℝ) =
        ∑ k, 2 * (n k : ℝ) + ∑ j, 2 * ((γ j : ℝ) * c j) := by
      push_cast
      rfl
    have h5 : i ≤ ∑ k, 2 * n k + ∑ j, 2 * ((γ j : ℤ) * c j) := by
      exact_mod_cast (h3.trans h4).trans hS.symm.le
    have h6 : i + 1 ≤ ∑ k, 2 * n k + ∑ j, 2 * ((γ j : ℤ) * c j) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add] at h5 ⊢
      obtain ⟨t, ht⟩ := hi
      omega
    have h7 : (((i + 1 : ℤ) : ℝ)) ≤ ∑ k, 2 * (n k : ℝ) + ∑ j, 2 * ((γ j : ℝ) * c j) := by
      rw [← hS]
      exact_mod_cast h6
    have h8 : (∑ k, 2 * (n k : ℝ) / N + ∑ j, (γ j : ℝ) * ε j) * N =
        ∑ k, 2 * (n k : ℝ) + ∑ j, 2 * ((γ j : ℝ) * c j) := by
      rw [add_mul, Finset.sum_mul, Finset.sum_mul]
      congr 1
      · exact Finset.sum_congr rfl fun k _ => div_mul_cancel₀ _ hNr.ne'
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc, hε j]
        ring
    rw [div_le_iff₀ hNr, h8]
    exact h7
  have := logPhaseOneQs5s_term_le vQ G T ε (fun k => 2 * (n k : ℝ) / N) γ (fun k => ⟨by
    have := hn k
    positivity, by
    rw [div_le_one hNr]
    exact_mod_cast hnN k⟩) hγ hsum
  simp only [hG']
  exact this

end LogFiltrationQs5s

private theorem logPhaseOneQs5s_centre_const (h : LogPhaseOneSetting LI st vert io₀) {N Nbig : ℕ}
    {e : Fin r → ℕ} (hD : LogPhaseOneStepData LI st vert io₀ ep₀ N Nbig e) :
    ∀ (i : ℤ) (a : ℝ), 0 ≤ i → 2 * i + 2 ≤ (N : ℤ) → 2 * i / (N : ℝ) < a →
      a ≤ (2 * i + 2) / N →
        logPhaseOneCentreIdeal LI st vert io₀ ep₀ a =
          logPhaseOneCentreIdeal LI st vert io₀ ep₀ ((2 * i + 2) / N) := by
  intro i a h1 h2 h3 h4
  unfold logPhaseOneCentreIdeal
  refine iInf_congr fun n => iInf_congr fun hn => ?_
  rw [hD.const n ((logPhaseOne_sigma LI st vert io₀ ep₀ h).1 hn) _ i a h1 h2 h3 h4]

private theorem logPhaseOneQs5s_odd_le (h : LogPhaseOneSetting LI st vert io₀) {N Nbig : ℕ}
    {e : Fin r → ℕ} (hD : LogPhaseOneStepData LI st vert io₀ ep₀ N Nbig e) {i : ℤ} (hi : Odd i) :
    logPhaseOneFiltration LI st vert io₀ ep₀ N i ≤
      logPhaseOneFiltration LI st vert io₀ ep₀ N (i + 1) :=
  logPhaseOneQs5s_odd_le_gen vert _ st.tauElem ep₀ hD.even_N hD.pos_N hD.e_eq hD.even_e
    (logPhaseOneQs5s_centre_const LI st vert io₀ ep₀ h hD) hi

private theorem logPhaseOneQs5s_centre_not_le (h : LogPhaseOneSetting LI st vert io₀)
    (q : Ideal st.algebra) [q.IsPrime] (hpt : st.IsPoint q)
    (hqS : q ∉ logPhaseOneSigma LI st vert io₀ ep₀) :
    ¬ logPhaseOneCentreIdeal LI st vert io₀ ep₀ 1 ≤ q := by
  intro hle
  by_cases hne : (logPhaseOneSigma LI st vert io₀ ep₀).Nonempty
  · have := Ideal.map_mono (f := algebraMap st.algebra (Localization.AtPrime q)) hle
    rw [((logPhaseOne_map_centreIdeal LI st vert io₀ ep₀ h hne).1 q hpt 1 one_pos le_rfl).2 hqS,
      Localization.AtPrime.map_eq_maximalIdeal] at this
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_le_iff.1 this)
  · have hs : logPhaseOneSigmaIdeal LI st vert io₀ ep₀ = ⊤ := by
      rw [Set.not_nonempty_iff_eq_empty] at hne
      unfold logPhaseOneSigmaIdeal
      rw [hne, sInf_empty]
    have htop : logPhaseOneCentreIdeal LI st vert io₀ ep₀ 1 = ⊤ := by
      unfold logPhaseOneCentreIdeal
      refine iInf_eq_top.2 fun n => iInf_eq_top.2 fun hn => ?_
      rw [hs] at hn
      exact absurd (top_le_iff.1 hn.1.2) hn.1.1.ne_top
    rw [htop] at hle
    exact (Ideal.IsPrime.ne_top ‹_›) (top_le_iff.1 hle)

private theorem logPhaseOneQs5s_parity (h : LogPhaseOneSetting LI st vert io₀) {N Nbig : ℕ}
    {e : Fin r → ℕ} (hD : LogPhaseOneStepData LI st vert io₀ ep₀ N Nbig e)
    (hτ : ∀ j, st.tauElem j ∈ logPhaseOneFiltration LI st vert io₀ ep₀ N (e j)) :
    ∀ (q : Ideal st.algebra) [q.IsPrime], st.IsPoint q → ∀ j, st.tauElem j ∈ q →
      ∀ (i : ℤ) (x : st.algebra) (l : Fin r → ℤ),
        x ∈ logPhaseOneFiltration LI st vert io₀ ep₀ N i →
        (x : Laurent R r).IsHomogeneousOfDegree l → Odd (l j) →
        ∃ s : st.algebra, s ∉ q ∧ s * x ∈ Ideal.span {st.tauElem j} *
          logPhaseOneFiltration LI st vert io₀ ep₀ N (i - e j) := by
  classical
  intro q _ hpt j hτq i x l hx hxl hodd
  have hhom := (logPhaseOne_filtration_generated LI st vert io₀ ep₀ h hD).1
  have hS5 := h.s5
  have he := hD.e_eq
  have hNr : (0 : ℝ) < N := by exact_mod_cast hD.pos_N
  set C := logPhaseOneCentreIdeal LI st vert io₀ ep₀ with hC
  set FF := logPhaseOneFiltration LI st vert io₀ ep₀ N with hFFdef
  have hFFeq : ∀ k : ℤ, FF k = logGeneratedFiltration vert C st.tauElem ep₀ ((k : ℝ) / N) :=
    fun k => rfl
  have hxe : FF i ≤ FF (i - e j) := by
    rw [hFFeq, hFFeq]
    exact logPhaseOneQs5s_antitone vert C st.tauElem ep₀
      (div_le_div_of_nonneg_right (by push_cast; linarith [(e j).cast_nonneg (α := ℝ)]) hNr.le)
  set K : Ideal st.algebra := Ideal.span {st.tauElem j} * FF (i - e j) with hK
  set L := algebraMap st.algebra (Localization.AtPrime q)
  have hS5K : ∀ (a : st.algebra) (ρ : Fin r → ℤ), (a : Laurent R r).IsHomogeneousOfDegree ρ →
      Odd (ρ j) → ∀ w ∈ FF (i - e j), L (a * w) ∈ K.map L := by
    intro a ρ ha hρ w hw
    have h1 := hS5 q hpt j hτq ρ a ha hρ
    rw [map_mul, hK, Ideal.map_mul, Ideal.map_span, Set.image_singleton]
    exact Ideal.mul_mem_mul h1 (Ideal.mem_map_of_mem _ hw)
  by_cases hqS : q ∈ logPhaseOneSigma LI st vert io₀ ep₀
  · obtain ⟨m, z, α, hz, -, -, hfilt⟩ := logPhaseOne_generation LI st vert io₀ ep₀ h q hqS
    set Mono : Set st.algebra := {g | ∃ (β : Fin m →₀ ℕ) (γ : Fin r →₀ ℕ),
      (∀ j, γ j ≠ 0 → st.tauElem j ∈ q) ∧
      (i : ℝ) / N ≤ ∑ k, (β k : ℝ) * α k + ∑ j, (γ j : ℝ) * ep₀ j ∧
      g = (∏ k, z k ^ β k) * ∏ j, st.tauElem j ^ γ j} with hMono
    have hxM : L x ∈ (Ideal.span Mono).map L := by
      have := Ideal.mem_map_of_mem L hx
      rw [hFFeq, hfilt] at this
      rw [Ideal.map_span]
      convert this using 2
      ext g
      constructor
      · rintro ⟨y, ⟨β, γ, h1, h2, rfl⟩, rfl⟩
        exact ⟨β, γ, h1, h2, rfl⟩
      · rintro ⟨β, γ, h1, h2, rfl⟩
        exact ⟨_, ⟨β, γ, h1, h2, rfl⟩, rfl⟩
    obtain ⟨s, hs, hsx⟩ := localization_exists_mul_mem q _ hxM
    have hzlev : ∀ k, z k ∈ logGeneratedFiltration vert C st.tauElem ep₀ (α k) := by
      intro k
      by_cases hα : α k = 0
      · rw [hα, logPhaseOneQs5s_eq_top vert C st.tauElem ep₀ le_rfl]
        trivial
      · have hpos : 0 < α k := lt_of_le_of_ne (hz k).2.2.1 (Ne.symm hα)
        exact logPhaseOneQs5s_G_le vert C st.tauElem ep₀ hpos (hz k).2.2.2.1
          ((hz k).2.2.2.2.2 hpos)
    have hτlev : ∀ j', st.tauElem j' ∈ logGeneratedFiltration vert C st.tauElem ep₀ (ep₀ j') := by
      intro j'
      have h1 : st.tauElem j' ∈
          logGeneratedFiltration vert C st.tauElem ep₀ (((e j' : ℤ) : ℝ) / N) := hτ j'
      have h2 : (((e j' : ℤ) : ℝ) / N) = ep₀ j' := by
        rw [Int.cast_natCast, he j']
        exact mul_div_cancel_left₀ _ hNr.ne'
      rwa [h2] at h1
    have hmono_lev : ∀ (β : Fin m →₀ ℕ) (γ : Fin r →₀ ℕ),
        (∏ k, z k ^ β k) * ∏ j', st.tauElem j' ^ γ j' ∈ logGeneratedFiltration vert C
          st.tauElem ep₀ (∑ k, (β k : ℝ) * α k + ∑ j', (γ j' : ℝ) * ep₀ j') :=
      fun β γ => logPhaseOneQs5s_mem_mul vert C st.tauElem ep₀
        (logPhaseOneQs5s_prod_pow_mem vert C st.tauElem ep₀ _ _ _ _ fun k _ => hzlev k)
        (logPhaseOneQs5s_prod_pow_mem vert C st.tauElem ep₀ _ _ _ _ fun j' _ => hτlev j')
    choose dg hdg using fun k => (hz k).1
    have hdeven : ∀ k, Even (dg k j) := fun k => (hz k).2.1 (dg k) (hdg k) j hτq
    have hmono_deg : ∀ (β : Fin m →₀ ℕ) (γ : Fin r →₀ ℕ),
        (((∏ k, z k ^ β k) * ∏ j', st.tauElem j' ^ γ j' : st.algebra) :
            Laurent R r).IsHomogeneousOfDegree
          (∑ k, β k • dg k + ∑ j', γ j' • (Pi.single j' 1 : Fin r → ℤ)) := by
      intro β γ
      push_cast
      exact isHomogeneousOfDegree_mul
        (laurent_isHomogeneousOfDegree_prod _ _ _ fun k _ =>
          laurent_isHomogeneousOfDegree_pow (hdg k) _)
        (laurent_isHomogeneousOfDegree_prod _ _ _ fun j' _ =>
          laurent_isHomogeneousOfDegree_pow (Laurent.monomial_isHomogeneousOfDegree _ _) _)
    have hP : ∀ y ∈ Ideal.span Mono, y ∈ FF i ∧
        ∀ ν : Fin r → ℤ, Odd (ν j) → L (st.stageComponent y ν) ∈ K.map L := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨β, γ, hγq, hlev, rfl⟩ := hg
        refine ⟨?_, fun ν hν => ?_⟩
        · rw [hFFeq]
          exact logPhaseOneQs5s_antitone vert C st.tauElem ep₀ hlev (hmono_lev β γ)
        rw [stageComponent_of_homogeneous (hmono_deg β γ)]
        split_ifs with hνD
        · have hγj : γ j ≠ 0 := by
            intro h0
            have hD' : (∑ k, β k • dg k + ∑ j', γ j' • (Pi.single j' 1 : Fin r → ℤ)) j =
                ∑ k, (β k : ℤ) * dg k j + γ j := by
              simp [Finset.sum_apply, Pi.single_apply]
            rw [hνD, hD', h0, Nat.cast_zero, add_zero] at hν
            exact (Int.not_odd_iff_even.2 (Finset.even_sum _ fun k _ =>
              (hdeven k).mul_left _)) hν
          set γ' := γ - Finsupp.single j 1 with hγ'
          have hγ : γ = γ' + Finsupp.single j 1 :=
            (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hγj))).symm
          have hprod : ∏ j', st.tauElem j' ^ γ j' =
              (∏ j', st.tauElem j' ^ γ' j') * st.tauElem j := by
            rw [hγ]
            simp only [Finsupp.coe_add, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
            rw [prod_pow_finsuppSingle]
          have hsum : ∑ j', (γ j' : ℝ) * ep₀ j' = ∑ j', (γ' j' : ℝ) * ep₀ j' + ep₀ j := by
            rw [hγ]
            simp only [Finsupp.coe_add, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
            rw [sum_mul_finsuppSingle]
          have hm' : (∏ k, z k ^ β k) * ∏ j', st.tauElem j' ^ γ' j' ∈ FF (i - e j) := by
            rw [hFFeq]
            refine logPhaseOneQs5s_antitone vert C st.tauElem ep₀ ?_ (hmono_lev β γ')
            have h3 : ep₀ j = (e j : ℝ) / N := by
              rw [he j]
              exact (mul_div_cancel_left₀ _ hNr.ne').symm
            rw [hsum, h3] at hlev
            push_cast
            rw [sub_div]
            linarith
          apply Ideal.mem_map_of_mem
          rw [hprod, show ∀ a b c : st.algebra, a * (b * c) = c * (a * b) from fun a b c => by ring]
          exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hm'
        · rw [map_zero]
          exact zero_mem _
      | zero =>
        refine ⟨zero_mem _, fun ν _ => ?_⟩
        rw [stageComponent_zero, map_zero]
        exact zero_mem _
      | add y y' _ _ h1 h2 =>
        refine ⟨add_mem h1.1 h2.1, fun ν hν => ?_⟩
        rw [stageComponent_add, RingHom.map_add]
        exact add_mem (h1.2 ν hν) (h2.2 ν hν)
      | smul a y _ h1 =>
        refine ⟨Ideal.mul_mem_left _ _ h1.1, fun ν hν => ?_⟩
        rw [smul_eq_mul, stageComponent_mul, RingHom.map_finsetSum]
        refine Ideal.sum_mem _ fun ρ _ => ?_
        by_cases hρ : Odd ((ν - ρ) j)
        · rw [map_mul]
          exact Ideal.mul_mem_left _ _ (h1.2 _ hρ)
        · have hρ' : Odd (ρ j) := by
            rw [Int.not_odd_iff_even, Pi.sub_apply] at hρ
            have := hν.sub_even hρ
            simpa using this
          exact hS5K _ ρ (stageComponent_isHomogeneousOfDegree a ρ) hρ' _
            (hxe (stageComponent_mem (hhom i) h1.1 _))
    obtain ⟨μ, hμ⟩ := exists_stageComponent_notMem (st := st) hs
    have hμj : Even (μ j) := by
      by_contra hc
      rw [Int.not_even_iff_odd] at hc
      apply hμ
      have h2 := hS5 q hpt j hτq μ _ (stageComponent_isHomogeneousOfDegree s μ) hc
      have h3 : Ideal.span {L (st.tauElem j)} ≤ IsLocalRing.maximalIdeal (Localization.AtPrime q) := by
        rw [Ideal.span_le, Set.singleton_subset_iff]
        exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q _).2 hτq
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q _).1 (h3 h2)
    have h4 := (hP _ hsx).2 (μ + l) (by rw [Pi.add_apply]; exact hμj.add_odd hodd)
    rw [stageComponent_mul_homogeneous _ _ hxl] at h4
    obtain ⟨t, ht, htx⟩ := localization_exists_mul_mem q K h4
    refine ⟨t * st.stageComponent s μ, ?_, by rwa [mul_assoc]⟩
    intro h'
    rcases Ideal.IsPrime.mem_or_mem ‹_› h' with h' | h'
    exacts [ht h', hμ h']
  · have h1 := hS5 q hpt j hτq l x hxl hodd
    have h1' : L x ∈ (Ideal.span {st.tauElem j}).map L := by
      rwa [Ideal.map_span, Set.image_singleton]
    obtain ⟨s₁, hs₁, hs₁x⟩ := localization_exists_mul_mem q _ h1'
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 hs₁x
    have hC1 : ¬ C 1 ≤ q := logPhaseOneQs5s_centre_not_le LI st vert io₀ ep₀ h q hpt hqS
    obtain ⟨u, hu, huq⟩ := Set.not_subset.1
      (logPhaseOneQs5s_not_le vert C st.tauElem ep₀ q hC1 (((i - e j : ℤ) : ℝ) / N))
    refine ⟨u * s₁, fun h' => ?_, ?_⟩
    · rcases Ideal.IsPrime.mem_or_mem ‹_› h' with h' | h'
      exacts [huq h', hs₁ h']
    · rw [mul_assoc, ← hw]
      exact Ideal.mem_span_singleton_mul.2 ⟨u * w, Ideal.mul_mem_right _ _ hu, by ring⟩

theorem logPhaseOneQs4_successor_S5 (h : LogPhaseOneSetting LI st vert io₀) {N Nbig : ℕ}
    {e : Fin r → ℕ} (hD : LogPhaseOneStepData LI st vert io₀ ep₀ N Nbig e)
    (st' : AffineStage R (r + 1))
    (hst' : IsLevelSuccessor st (logPhaseOneFiltration LI st vert io₀ ep₀ N) e st')
    (hgood : IsLevelSuccessorGood st e st') : st'.S5 := by
  have hF := logPhaseOne_filtration_generated LI st vert io₀ ep₀ h hD
  exact levelSucc_S5 hst' hgood hF.1 (hF.2.1 0 le_rfl) hD.even_e
    (fun i hi => logPhaseOneQs5s_odd_le LI st vert io₀ ep₀ h hD hi)
    (logPhaseOneQs5s_parity LI st vert io₀ ep₀ h hD (fun j => levelSucc_tau_mem hst' j))

end Affine

def logNextVert {r : ℕ} (vert : Finset (Fin r)) : Finset (Fin (r + 1)) :=
  vert.map Fin.castSuccEmb ∪ {Fin.last r}

section Scheme

variable {X : Scheme.{u}}

private theorem logPhaseOneQs3_ideal_ceil {O : Type u} [CommRing O] [IsLocalRing O] {ι : Type}
    [Fintype ι] (e : ι → O) (hL : LogLocal p₀ d O e) (hmu : 1 < LI.mu O e)
    (hw : LI.weights O e ≠ 0) (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    LI.ideal O e r =
      LI.ideal O e ((⌈r * LI.den (LI.val O e)⌉ : ℤ) / LI.den (LI.val O e) : ℝ) := by
  have hD := LI.den_pos (LI.val O e)
  have hDpos : (0 : ℝ) < LI.den (LI.val O e) := by exact_mod_cast hD
  obtain ⟨hdenw, hdenlift⟩ := LI.den_spec O e hL hmu hw
  obtain ⟨m, a, f, x, Y, u, w, hlift, hind⟩ := LI.lift O e hL hmu hw
  have hwD := hdenlift m a f x Y u w hlift hind
  obtain ⟨k, hk0, hkD, hk⟩ := logPhaseOneFinite_ceil _ hD r hr hr1
  have hpos : (0 : ℝ) < ((⌈r * LI.den (LI.val O e)⌉ : ℤ) : ℝ) / LI.den (LI.val O e) := by
    rw [hk]
    exact div_pos (by exact_mod_cast hk0) hDpos
  have hle1 : ((⌈r * LI.den (LI.val O e)⌉ : ℤ) : ℝ) / LI.den (LI.val O e) ≤ 1 := by
    rw [hk]
    exact (div_le_one hDpos).2 (by exact_mod_cast hkD)
  rw [hlift.2.2.2.1 r hr hr1, hlift.2.2.2.1 _ hpos hle1,
    logPhaseOneFinite_monomialIdeal_ceil Y w _ _ _ hD hwD hdenw r]

private theorem logPhaseOneQs3_epAt {R : Type u} [CommRing R] {r : ℕ} (st : AffineStage R r)
    (vert : Finset (Fin r)) (q : Ideal st.algebra) [hq : q.IsPrime]
    (hL : LogLocal p₀ d (Localization.AtPrime q) (logVerticalFamily st vert q))
    (hmu : 1 < LI.mu _ (logVerticalFamily st vert q))
    (hw : LI.weights _ (logVerticalFamily st vert q) ≠ 0) (j : Fin r) :
    ∃ k : ℕ, k ≤ LI.den (LI.val _ (logVerticalFamily st vert q)) *
        max (LI.bound (LI.val _ (logVerticalFamily st vert q))) 1 ∧
      logEpAt LI st vert q hq j = (k : ℝ) / LI.den (LI.val _ (logVerticalFamily st vert q)) := by
  set v := LI.val _ (logVerticalFamily st vert q) with hv
  have hD : 0 < LI.den v := LI.den_pos _
  have hDpos : (0 : ℝ) < LI.den v := by exact_mod_cast hD
  have hB : 0 < max (LI.bound v) 1 := lt_max_of_lt_right one_pos
  obtain ⟨hdenw, -⟩ := LI.den_spec _ _ hL hmu hw
  unfold logEpAt
  split_ifs with h1 h2
  · obtain ⟨z, hz⟩ := hdenw ⟨j, h1⟩
    obtain ⟨hnn, hle⟩ := LI.weights_nonneg_le _ _ hL ⟨j, h1⟩
    set wj := LI.weights _ (logVerticalFamily st vert q) ⟨j, h1⟩
    have hzR : (z : ℝ) = (LI.den v : ℝ) * (wj : ℝ) := by
      have := congrArg (fun t : ℚ => (t : ℝ)) hz
      push_cast at this
      linarith
    have hz0 : (0 : ℝ) ≤ z := by rw [hzR]; exact mul_nonneg hDpos.le (by exact_mod_cast hnn)
    have hz0' : 0 ≤ z := by exact_mod_cast hz0
    have hzB : (z : ℝ) ≤ ((LI.den v * max (LI.bound v) 1 : ℕ) : ℝ) := by
      rw [hzR, Nat.cast_mul]
      refine mul_le_mul_of_nonneg_left ?_ hDpos.le
      calc (wj : ℝ) ≤ (LI.bound v : ℝ) := by exact_mod_cast hle
        _ ≤ _ := by exact_mod_cast le_max_left _ _
    refine ⟨z.toNat, ?_, ?_⟩
    · have : z ≤ ((LI.den v * max (LI.bound v) 1 : ℕ) : ℤ) := by exact_mod_cast hzB
      omega
    · rw [show ((z.toNat : ℕ) : ℝ) = (z : ℝ) by exact_mod_cast Int.toNat_of_nonneg hz0', hzR]
      field_simp
  · exact ⟨0, Nat.zero_le _, by simp⟩
  · have hI : ∀ s : ℝ, 0 < s → s ≤ 1 → LI.ideal _ (logVerticalFamily st vert q) s =
        LI.ideal _ (logVerticalFamily st vert q) ((⌈s * LI.den v⌉ : ℤ) / LI.den v : ℝ) :=
      fun s hs hs1 => logPhaseOneQs3_ideal_ceil LI _ hL hmu hw s hs hs1
    obtain ⟨k, hkD, hk⟩ := logPhaseOneFinite_sSup _
      (algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j)) _ hD hI
    exact ⟨k, hkD.trans (Nat.le_mul_of_pos_right _ hB), hk⟩

theorem logPhaseOne_exists_stepData (hX : ExcellentHypotheses d X)
    (hres : ResidueCharacteristicsZeroOrAtLeast p₀ X) (U₀ : X.Opens)
    (hU₀ : ∀ x ∈ U₀, IsRegularLocalRing (X.presheaf.stalk x)) (st : Stage X)
    (vert : Finset (Fin st.r)) (hst : IsLogPhaseOne p₀ d st vert (U₀ : Set X) (goodSetBad U₀))
    (io₀ : Lex (ℕᵒᵈ × LogValue)) (hio₀ : IsLeast (logIoSet LI st vert) io₀)
    (hmu : 1 < logIoMu io₀) (ep₀ : Fin st.r → ℝ) (hep₀ : ep₀ ∈ logEpSet LI st vert io₀) :
    ∃ (N Nbig : ℕ) (e : Fin st.r → ℕ), ∀ U : X.affineOpens,
      LogPhaseOneSetting LI (st.affine U) vert io₀ ∧
        LogPhaseOneStepData LI (st.affine U) vert io₀ ep₀ N Nbig e := by
  classical
  obtain ⟨U0, q0, hq0, hpt0, hact0, hio0, hep0⟩ := hep₀
  set D := LI.den (ofLex io₀).2 with hDdef
  set B := max (LI.bound (ofLex io₀).2) 1 with hBdef
  have hDpos : 0 < D := LI.den_pos _
  have hBpos : 0 < B := lt_max_of_lt_right one_pos
  have hDR : (0 : ℝ) < D := by exact_mod_cast hDpos

  have hfacts : ∀ (U : X.affineOpens) (q : Ideal (st.affine U).algebra) [hq : q.IsPrime],
      (st.affine U).IsPoint q → (∃ j ∈ vert, (st.affine U).tauElem j ∈ q) →
      logIoAt LI (st.affine U) vert q hq = io₀ →
      LogLocal p₀ d (Localization.AtPrime q) (logVerticalFamily (st.affine U) vert q) ∧
        1 < LI.mu _ (logVerticalFamily (st.affine U) vert q) ∧
        LI.weights _ (logVerticalFamily (st.affine U) vert q) ≠ 0 ∧
        LI.val _ (logVerticalFamily (st.affine U) vert q) = (ofLex io₀).2 := by
    intro U q hq hpt hact hio
    have hLL := ((hst U).2.2.2.2.2.1 q hpt hact).1
    have hmuq : LI.mu _ (logVerticalFamily (st.affine U) vert q) = logIoMu io₀ := by
      rw [← hio]; rfl
    have hvalq : LI.val _ (logVerticalFamily (st.affine U) vert q) = (ofLex io₀).2 := by
      rw [← hio]; rfl
    have hmu1 : 1 < LI.mu _ (logVerticalFamily (st.affine U) vert q) := hmuq ▸ hmu
    exact ⟨hLL, hmu1, logPhaseOne_weights_ne_zero LI hX hres U₀ hU₀ st vert hst U q hpt hact hmu1,
      hvalq⟩
  have hm : ∀ j, ∃ k : ℕ, k ≤ D * B ∧ ep₀ j = (k : ℝ) / D := by
    intro j
    have _ := hq0
    obtain ⟨hLL, hmu1, hw, hval⟩ := hfacts U0 q0 hpt0 hact0 hio0
    obtain ⟨k, hk, hkeq⟩ := logPhaseOneQs3_epAt LI (st.affine U0) vert q0 hLL hmu1 hw j
    rw [hval] at hk hkeq
    refine ⟨k, hk, ?_⟩
    rw [← hep0]
    exact hkeq
  choose k hkle hkeq using hm
  refine ⟨2 * D, 2 * D * B, fun j => 2 * k j, fun U => ?_⟩
  obtain ⟨h1, h2, h3, -, h5, h12, hV3, -⟩ := hst U
  refine ⟨⟨Excellent.isNoetherianRing_affineOpen_of_excellent hX.2.2.1 U,
    Excellent.isExcellentRing_affineOpen hX.2.2.1 U, h1, h2, h3, h5, h12, hV3,
    fun q hq hpt hact => hio₀.2 ⟨U, q, hq, hpt, hact, rfl⟩, hmu⟩, ?_⟩
  refine ⟨⟨D, two_mul D⟩, by omega, Nat.le_mul_of_pos_right _ hBpos, fun j => ?_,
    fun j => ⟨k j, two_mul (k j)⟩, fun j => ?_, ?_⟩
  · rw [hkeq j]
    push_cast
    field_simp
  · have := hkle j
    rw [mul_assoc]
    omega
  · rintro q ⟨hqp, hpt, hact, hio, -⟩ hq i a hi0 hiN ha ha'
    have _ := hq
    obtain ⟨hLL, hmu1, hw, hval⟩ := hfacts U q hpt hact hio
    have hiR : (0 : ℝ) ≤ i := by exact_mod_cast hi0
    have hiN' : (2 * (i : ℝ) + 2) ≤ 2 * D := by exact_mod_cast hiN
    have e1 : 2 * (i : ℝ) / ((2 * D : ℕ) : ℝ) = (i : ℝ) / D := by
      push_cast; field_simp
    have e2 : (2 * (i : ℝ) + 2) / ((2 * D : ℕ) : ℝ) = ((i : ℝ) + 1) / D := by
      push_cast; field_simp
    rw [e1] at ha
    rw [e2] at ha' ⊢
    have ha0 : 0 < a := lt_of_le_of_lt (div_nonneg hiR hDR.le) ha
    have hb0 : (0 : ℝ) < ((i : ℝ) + 1) / D := div_pos (by linarith) hDR
    have hb1 : ((i : ℝ) + 1) / D ≤ 1 := (div_le_one hDR).2 (by linarith)
    have ha1 : a ≤ 1 := ha'.trans hb1
    rw [logPhaseOneQs3_ideal_ceil LI _ hLL hmu1 hw a ha0 ha1,
      logPhaseOneQs3_ideal_ceil LI _ hLL hmu1 hw _ hb0 hb1, hval]
    have hc1 : ⌈a * D⌉ = i + 1 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor
      · have := (div_lt_iff₀ hDR).1 ha
        linarith
      · have := (le_div_iff₀ hDR).1 ha'
        linarith
    have hc2 : ⌈((i : ℝ) + 1) / D * D⌉ = i + 1 := by
      rw [div_mul_cancel₀ _ hDR.ne']
      exact_mod_cast Int.ceil_intCast (i + 1)
    rw [hc1, hc2]

private theorem logPhaseOneQs3_gen_antitone {r : ℕ} (vert : Finset (Fin r)) {A : Type*} [CommRing A]
    (G : ℝ → Ideal A) (T : Fin r → A) (ε : Fin r → ℝ) :
    Antitone (logGeneratedFiltration vert G T ε) :=
  fun _ _ h => iSup_mono fun _ => iSup_mono fun _ => iSup_mono fun _ =>
    iSup_mono' fun hc => ⟨⟨hc.1, hc.2.1, h.trans hc.2.2⟩, le_rfl⟩

private theorem logPhaseOneQs3_gen_congr {r : ℕ} (vert : Finset (Fin r)) {A : Type*} [CommRing A]
    {G G' : ℝ → Ideal A} (hG : ∀ b, 0 < b → b ≤ 1 → G b = G' b) (T : Fin r → A) (ε : Fin r → ℝ)
    (a : ℝ) : logGeneratedFiltration vert G T ε a = logGeneratedFiltration vert G' T ε a := by
  unfold logGeneratedFiltration
  refine iSup_congr fun m => iSup_congr fun b => iSup_congr fun γ => iSup_congr fun hc => ?_
  rw [Finset.prod_congr rfl fun i _ => hG (b i) (hc.1 i).1 (hc.1 i).2]

private theorem logPhaseOneQs3_gen_map {r : ℕ} (vert : Finset (Fin r)) {A B : Type*} [CommRing A]
    [CommRing B] (G : ℝ → Ideal A) (T : Fin r → A) (ε : Fin r → ℝ) (φ : A →+* B) (a : ℝ) :
    (logGeneratedFiltration vert G T ε a).map φ =
      logGeneratedFiltration vert (fun b => (G b).map φ) (fun j => φ (T j)) ε a := by
  unfold logGeneratedFiltration
  simp only [Ideal.map_iSup]
  refine iSup_congr fun m => iSup_congr fun b => iSup_congr fun γ => iSup_congr fun _ => ?_
  rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton]
  congr 1
  · exact map_prod (Ideal.mapHom φ) _ _
  · simp only [map_prod, map_pow]

private theorem logPhaseOneQs3_gen_mul {r : ℕ} (vert : Finset (Fin r)) {A : Type*} [CommRing A]
    (G : ℝ → Ideal A) (T : Fin r → A) (ε : Fin r → ℝ) (a a' : ℝ) :
    logGeneratedFiltration vert G T ε a * logGeneratedFiltration vert G T ε a' ≤
      logGeneratedFiltration vert G T ε (a + a') := by
  unfold logGeneratedFiltration
  simp only [Ideal.iSup_mul, Ideal.mul_iSup, iSup_le_iff]
  intro m' b' γ' hb' m b γ hb
  refine le_trans (le_of_eq ?_) (le_iSup_of_le (m + m') (le_iSup_of_le (Fin.append b b')
    (le_iSup_of_le (γ + γ') (le_iSup_of_le ⟨?_, ?_, ?_⟩ le_rfl))))
  · rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    rw [← Ideal.span_singleton_mul_span_singleton]
    ring
  · intro i
    refine Fin.addCases (fun c => ?_) (fun c => ?_) i
    · simpa using hb.1 c
    · simpa using hb'.1 c
  · intro j hj
    by_cases h : γ j = 0
    · exact hb'.2.1 j (by simpa [h] using hj)
    · exact hb.2.1 j h
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Pi.add_apply, Nat.cast_add, add_mul,
      Finset.sum_add_distrib]
    linarith [hb.2.2, hb'.2.2]

section Qs3Local

variable {R R' : Type u} [CommRing R] [CommRing R'] {r : ℕ} {st : AffineStage R r}
  {st' : AffineStage R' r} (ρ : R →+* R') (φ : st.algebra →+* st'.algebra)
  (hφ : ∀ (x : st.algebra) (l : Fin r → ℤ),
    (φ x : Laurent R' r).coeff l = ρ ((x : Laurent R r).coeff l))

private theorem logPhaseOneQs3_exists_ringEquiv (g : R)
    (hloc : letI := φ.toAlgebra; IsLocalization.Away (algebraMap R st.algebra g) st'.algebra)
    (q' : Ideal st'.algebra) [q'.IsPrime] :
    ∃ e : Localization.AtPrime (q'.comap φ) ≃+* Localization.AtPrime q', ∀ x : st.algebra,
      e (algebraMap st.algebra _ x) = algebraMap st'.algebra (Localization.AtPrime q') (φ x) := by
  let _ := φ.toAlgebra
  have := hloc
  have : IsLocalization.AtPrime (Localization.AtPrime q')
      (q'.comap (algebraMap st.algebra st'.algebra)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (Submonoid.powers (algebraMap R st.algebra g)) (Localization.AtPrime q') q'
  let e0 : Localization.AtPrime (q'.comap φ) ≃ₐ[st.algebra] Localization.AtPrime q' :=
    IsLocalization.algEquiv (q'.comap (algebraMap st.algebra st'.algebra)).primeCompl _ _
  refine ⟨e0.toRingEquiv, fun x => ?_⟩
  show e0 _ = _
  rw [e0.commutes, IsScalarTower.algebraMap_apply st.algebra st'.algebra (Localization.AtPrime q')]
  rfl

include hφ in

private theorem logPhaseOneQs3_transfer (vert : Finset (Fin r)) (g : R)
    (hloc : letI := φ.toAlgebra; IsLocalization.Away (algebraMap R st.algebra g) st'.algebra)
    (q' : Ideal st'.algebra) [hq' : q'.IsPrime]
    (hL : LogLocal p₀ d (Localization.AtPrime (q'.comap φ))
      (logVerticalFamily st vert (q'.comap φ)))
    (hL' : LogLocal p₀ d (Localization.AtPrime q') (logVerticalFamily st' vert q')) :
    logIoAt LI st' vert q' hq' = logIoAt LI st vert (q'.comap φ) inferInstance ∧
      (∀ b : ℝ, 0 < b → b ≤ 1 → ∀ x : st.algebra,
        (algebraMap st'.algebra (Localization.AtPrime q') (φ x) ∈
            LI.ideal (Localization.AtPrime q') (logVerticalFamily st' vert q') b ↔
          algebraMap st.algebra (Localization.AtPrime (q'.comap φ)) x ∈
            LI.ideal _ (logVerticalFamily st vert (q'.comap φ)) b)) ∧
      logEpAt LI st' vert q' hq' = logEpAt LI st vert (q'.comap φ) inferInstance := by
  obtain ⟨e, he⟩ := logPhaseOneQs3_exists_ringEquiv φ g hloc q'
  have hτ : ∀ j, φ (st.tauElem j) = st'.tauElem j := centreIdealLocalisation_map_tauElem ρ φ hφ
  have hmem : ∀ j, st.tauElem j ∈ q'.comap φ ↔ st'.tauElem j ∈ q' := fun j => by
    rw [Ideal.mem_comap, hτ]
  let σ : {j // j ∈ vert ∧ st.tauElem j ∈ q'.comap φ} ≃ {j // j ∈ vert ∧ st'.tauElem j ∈ q'} :=
    Equiv.subtypeEquivRight fun j => and_congr_right fun _ => hmem j
  have hfam : (logVerticalFamily st' vert q') ∘ σ =
      fun i => e (logVerticalFamily st vert (q'.comap φ) i) := by
    funext i
    simp only [Function.comp_apply, logVerticalFamily, he, hτ]
    rfl
  obtain ⟨hr1, hr2, hr3, -, hr5⟩ := LI.reindex _ (logVerticalFamily st' vert q') σ hL'
  obtain ⟨hm1, hm2, hm3, -, hm5⟩ := LI.map_ringEquiv _ _ (logVerticalFamily st vert (q'.comap φ)) e hL
  rw [hfam] at hr1 hr2 hr3 hr5
  have hid : ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ x : st.algebra,
      (algebraMap st'.algebra (Localization.AtPrime q') (φ x) ∈
          LI.ideal (Localization.AtPrime q') (logVerticalFamily st' vert q') b ↔
        algebraMap st.algebra (Localization.AtPrime (q'.comap φ)) x ∈
          LI.ideal _ (logVerticalFamily st vert (q'.comap φ)) b) := by
    intro b hb hb' x
    rw [← hr3 b hb hb', hm3 b hb hb', ← he, Ideal.mem_map_of_equiv]
    constructor
    · rintro ⟨y, hy, hey⟩
      obtain rfl := e.injective hey
      exact hy
    · intro hx
      exact ⟨_, hx, rfl⟩
  refine ⟨?_, hid, ?_⟩
  · show logIoValue (LI.mu _ (logVerticalFamily st' vert q')) (LI.val _ (logVerticalFamily st' vert q')) =
      logIoValue (LI.mu _ (logVerticalFamily st vert (q'.comap φ)))
        (LI.val _ (logVerticalFamily st vert (q'.comap φ)))
    rw [← hr1, ← hr2, hm1, hm2]
  · funext j
    unfold logEpAt
    by_cases hj : j ∈ vert ∧ st.tauElem j ∈ q'.comap φ
    · have hj' : j ∈ vert ∧ st'.tauElem j ∈ q' := ⟨hj.1, (hmem j).1 hj.2⟩
      rw [dif_pos hj', dif_pos hj]
      have h1 := congrFun hr5 ⟨j, hj⟩
      rw [hm5] at h1
      have h2 : σ ⟨j, hj⟩ = ⟨j, hj'⟩ := rfl
      simp only [Function.comp_apply, h2] at h1
      rw [h1]
    · have hj' : ¬ (j ∈ vert ∧ st'.tauElem j ∈ q') := fun h => hj ⟨h.1, (hmem j).2 h.2⟩
      rw [dif_neg hj', dif_neg hj]
      split_ifs with hv
      · rfl
      · congr 1
        ext b
        simp only [Set.mem_ofPred_eq]
        refine and_congr_right fun hb => and_congr_right fun hb' => ?_
        rw [← hτ j]
        exact hid b hb hb' _

include hφ in

private theorem logPhaseOneQs3_isPoint_iff (g : R)
    (hloc : letI := φ.toAlgebra; IsLocalization.Away (algebraMap R st.algebra g) st'.algebra)
    (hlam : st'.lam = st.lam) (q' : Ideal st'.algebra) [q'.IsPrime] :
    st'.IsPoint q' ↔ st.IsPoint (q'.comap φ) := by
  obtain ⟨hdeg, hhom, -⟩ := degreeSet_comap_of_isLocalization st.algebra_isGraded
    st'.algebra_isGraded ρ φ hφ g hloc q'
  simp only [AffineStage.IsPoint, IsStagePoint, IsGoodPrime, hlam, hdeg, hhom]
  exact ⟨fun h => ⟨inferInstance, h.2⟩, fun h => ⟨inferInstance, h.2⟩⟩

end Qs3Local

section Qs3Sigma

variable {R R' : Type u} [CommRing R] [CommRing R'] {r : ℕ}

private theorem logPhaseOneQs3_transfer' {st : AffineStage R r} {st' : AffineStage R' r}
    (ρ : R →+* R') (φ : st.algebra →+* st'.algebra)
    (hφ : ∀ (x : st.algebra) (l : Fin r → ℤ),
      (φ x : Laurent R' r).coeff l = ρ ((x : Laurent R r).coeff l))
    (vert : Finset (Fin r)) (g : R)
    (hloc : letI := φ.toAlgebra; IsLocalization.Away (algebraMap R st.algebra g) st'.algebra)
    (q : Ideal st.algebra) [hq : q.IsPrime] (q' : Ideal st'.algebra) [hq' : q'.IsPrime]
    (hqq : q'.comap φ = q)
    (hL : LogLocal p₀ d (Localization.AtPrime q) (logVerticalFamily st vert q))
    (hL' : LogLocal p₀ d (Localization.AtPrime q') (logVerticalFamily st' vert q')) :
    logIoAt LI st' vert q' hq' = logIoAt LI st vert q hq ∧
      (∀ b : ℝ, 0 < b → b ≤ 1 → ∀ x : st.algebra,
        (algebraMap st'.algebra (Localization.AtPrime q') (φ x) ∈
            LI.ideal (Localization.AtPrime q') (logVerticalFamily st' vert q') b ↔
          algebraMap st.algebra (Localization.AtPrime q) x ∈
            LI.ideal _ (logVerticalFamily st vert q) b)) ∧
      logEpAt LI st' vert q' hq' = logEpAt LI st vert q hq := by
  subst hqq
  exact logPhaseOneQs3_transfer LI ρ φ hφ vert g hloc q' hL hL'

private theorem logPhaseOneQs3_mem_minimalPrimes_iff (st : AffineStage R r)
    (vert : Finset (Fin r)) (io₀ : Lex (ℕᵒᵈ × LogValue)) (ep₀ : Fin r → ℝ)
    (h : LogPhaseOneSetting LI st vert io₀) (n : Ideal st.algebra) :
    n ∈ (logPhaseOneSigmaIdeal LI st vert io₀ ep₀).minimalPrimes ↔
      n ∈ logPhaseOneSigma LI st vert io₀ ep₀ ∧
        ∀ q ∈ logPhaseOneSigma LI st vert io₀ ep₀, q ≤ n → q = n := by
  obtain ⟨hmin, hiff, -⟩ := logPhaseOne_sigma LI st vert io₀ ep₀ h
  constructor
  · intro hn
    refine ⟨hmin hn, fun q hq hqn => le_antisymm hqn ?_⟩
    obtain ⟨hqp, -, -, hsq⟩ := (hiff q).1 hq
    exact hn.2 ⟨hqp, hsq⟩ hqn
  · rintro ⟨hn, hmn⟩
    obtain ⟨hnp, -, -, hsn⟩ := (hiff n).1 hn
    obtain ⟨m, hm, hmn'⟩ := Ideal.exists_minimalPrimes_le hsn
    rw [← hmn m (hmin hm) hmn']
    exact hm

private theorem logPhaseOneQs3_mem_centreIdeal_iff (st : AffineStage R r)
    (vert : Finset (Fin r)) (io₀ : Lex (ℕᵒᵈ × LogValue)) (ep₀ : Fin r → ℝ) (a : ℝ)
    (x : st.algebra) :
    x ∈ logPhaseOneCentreIdeal LI st vert io₀ ep₀ a ↔
      ∀ (n : Ideal st.algebra) [n.IsPrime],
        n ∈ (logPhaseOneSigmaIdeal LI st vert io₀ ep₀).minimalPrimes →
        algebraMap st.algebra (Localization.AtPrime n) x ∈
          LI.ideal (Localization.AtPrime n) (logVerticalFamily st vert n) a := by
  unfold logPhaseOneCentreIdeal
  simp only [Submodule.mem_iInf, Ideal.mem_comap]
  exact ⟨fun hx n _ hn => hx n hn, fun hx n hn => @hx n hn.1.1 hn⟩

private theorem logPhaseOneQs3_pow_mem (st : AffineStage R r) (vert : Finset (Fin r))
    (io₀ : Lex (ℕᵒᵈ × LogValue)) (ep₀ : Fin r → ℝ) (h : LogPhaseOneSetting LI st vert io₀)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (n : Ideal st.algebra) [n.IsPrime]
    (hn : n ∈ (logPhaseOneSigmaIdeal LI st vert io₀ ep₀).minimalPrimes) (x : st.algebra)
    (hx : x ∈ n) : ∃ K : ℕ, algebraMap st.algebra (Localization.AtPrime n) (x ^ K) ∈
      LI.ideal (Localization.AtPrime n) (logVerticalFamily st vert n) a := by
  obtain ⟨hmin, -, hhom⟩ := logPhaseOne_sigma LI st vert io₀ ep₀ h
  have hnS := hmin hn
  have hne : (logPhaseOneSigma LI st vert io₀ ep₀).Nonempty := ⟨n, hnS⟩
  obtain ⟨hmapC, -, -⟩ := logPhaseOne_map_centreIdeal LI st vert io₀ ep₀ h hne
  set C := logPhaseOneCentreIdeal LI st vert io₀ ep₀ a with hCdef
  set A := LI.ideal (Localization.AtPrime n) (logVerticalFamily st vert n) a with hAdef
  have hCn : ∀ c ∈ C, algebraMap st.algebra (Localization.AtPrime n) c ∈ A := fun c hc =>
    (logPhaseOneQs3_mem_centreIdeal_iff LI st vert io₀ ep₀ a c).1 hc n hn
  have hS := st.algebra_isGraded
  have hnpt : st.IsPoint n := hnS.2.1
  have hprime : ∀ P : Ideal (Localization.AtPrime n), P.IsPrime → A ≤ P →
      P = maximalIdeal (Localization.AtPrime n) := by
    intro P hP hAP
    set p := P.comap (algebraMap st.algebra (Localization.AtPrime n)) with hpdef
    have hpn : p ≤ n := fun y hy =>
      (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime n) n y).1
        (IsLocalRing.le_maximalIdeal hP.ne_top hy)
    have hCp : C ≤ p := fun c hc => hAP (hCn c hc)
    have : p.IsPrime := Ideal.comap_isPrime _ _
    obtain ⟨hcp, hch, hcdeg⟩ := homogeneousCore_isPrime hS p
    have hcpt : st.IsPoint (homogeneousCore p) := by
      refine ⟨hcp, hch, ?_⟩
      show st.lam ∈ degreeSet _
      rw [hcdeg]
      exact degreeSet_antitone hpn hnpt.2.2
    have hCc : C ≤ homogeneousCore p :=
      (gradedSub_le_homogeneousCore hS C (hhom a ha ha')).trans
        (Ideal.span_mono fun y hy => ⟨hCp hy.1, hy.2⟩)
    have hcS : homogeneousCore p ∈ logPhaseOneSigma LI st vert io₀ ep₀ := by
      by_contra hcS
      have := hcp
      have htop := (hmapC (homogeneousCore p) hcpt a ha ha').2 hcS
      have hle : C.map (algebraMap st.algebra (Localization.AtPrime (homogeneousCore p))) ≤
          maximalIdeal _ := by
        rw [Ideal.map_le_iff_le_comap]
        intro c hc
        exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ _ c).2 (hCc hc)
      rw [htop] at hle
      exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_le_iff.1 hle)
    have hsc : logPhaseOneSigmaIdeal LI st vert io₀ ep₀ ≤ homogeneousCore p := sInf_le hcS
    have hnc : n ≤ homogeneousCore p := hn.2 ⟨hcp, hsc⟩ ((homogeneousCore_le p).trans hpn)
    have hpeq : p = n := le_antisymm hpn (hnc.trans (homogeneousCore_le p))
    have hPm : P = p.map (algebraMap st.algebra (Localization.AtPrime n)) :=
      (IsLocalization.map_under n.primeCompl _ P).symm
    rw [hPm, hpeq, Localization.AtPrime.map_eq_maximalIdeal]
  have hxm : algebraMap st.algebra (Localization.AtPrime n) x ∈ A.radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro P ⟨hAP, hP⟩
    rw [hprime P hP hAP]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ n x).2 hx
  obtain ⟨K, hK⟩ := hxm
  exact ⟨K, by rw [map_pow]; exact hK⟩

end Qs3Sigma

section Qs3Map

variable {R R' : Type u} [CommRing R] [CommRing R'] {r : ℕ} {st : AffineStage R r}
  {st' : AffineStage R' r} (ρ : R →+* R') (φ : st.algebra →+* st'.algebra)
  (hφ : ∀ (x : st.algebra) (l : Fin r → ℤ),
    (φ x : Laurent R' r).coeff l = ρ ((x : Laurent R r).coeff l))

include hφ in

private theorem logPhaseOneQs3_mem_sigma_iff (vert : Finset (Fin r)) (g : R)
    (hloc : letI := φ.toAlgebra; IsLocalization.Away (algebraMap R st.algebra g) st'.algebra)
    (hlam : st'.lam = st.lam) (io₀ : Lex (ℕᵒᵈ × LogValue)) (ep₀ : Fin r → ℝ)
    (h : LogPhaseOneSetting LI st vert io₀) (h' : LogPhaseOneSetting LI st' vert io₀)
    (q' : Ideal st'.algebra) [hq' : q'.IsPrime] :
    q' ∈ logPhaseOneSigma LI st' vert io₀ ep₀ ↔
      q'.comap φ ∈ logPhaseOneSigma LI st vert io₀ ep₀ := by
  have hτ : ∀ j, φ (st.tauElem j) = st'.tauElem j := centreIdealLocalisation_map_tauElem ρ φ hφ
  have hact : (∃ j ∈ vert, st'.tauElem j ∈ q') ↔ (∃ j ∈ vert, st.tauElem j ∈ q'.comap φ) := by
    simp only [Ideal.mem_comap, hτ]
  have hpt := logPhaseOneQs3_isPoint_iff ρ φ hφ g hloc hlam q'
  constructor
  · rintro ⟨_hq0, hpt', hact', hio, hep⟩
    have hpt0 := hpt.1 hpt'
    have hact0 := hact.1 hact'
    obtain ⟨h1, -, h3⟩ := logPhaseOneQs3_transfer LI ρ φ hφ vert g hloc q'
      (h.v12 _ hpt0 hact0).1 (h'.v12 _ hpt' hact').1
    exact ⟨inferInstance, hpt0, hact0, h1.symm.trans hio, h3.symm.trans hep⟩
  · rintro ⟨_hq0, hpt0, hact0, hio, hep⟩
    have hpt' := hpt.2 hpt0
    have hact' := hact.2 hact0
    obtain ⟨h1, -, h3⟩ := logPhaseOneQs3_transfer LI ρ φ hφ vert g hloc q'
      (h.v12 _ hpt0 hact0).1 (h'.v12 _ hpt' hact').1
    exact ⟨hq', hpt', hact', h1.trans hio, h3.trans hep⟩

include hφ in

private theorem logPhaseOneQs3_minimalPrimes (vert : Finset (Fin r)) (g : R)
    (hloc : letI := φ.toAlgebra; IsLocalization.Away (algebraMap R st.algebra g) st'.algebra)
    (hlam : st'.lam = st.lam) (io₀ : Lex (ℕᵒᵈ × LogValue)) (ep₀ : Fin r → ℝ)
    (h : LogPhaseOneSetting LI st vert io₀) (h' : LogPhaseOneSetting LI st' vert io₀) :
    (∀ n' ∈ (logPhaseOneSigmaIdeal LI st' vert io₀ ep₀).minimalPrimes,
      n'.comap φ ∈ (logPhaseOneSigmaIdeal LI st vert io₀ ep₀).minimalPrimes) ∧
    (∀ n ∈ (logPhaseOneSigmaIdeal LI st vert io₀ ep₀).minimalPrimes,
      algebraMap R st.algebra g ∉ n →
      (n.map φ).IsPrime ∧ (n.map φ).comap φ = n ∧
        n.map φ ∈ (logPhaseOneSigmaIdeal LI st' vert io₀ ep₀).minimalPrimes) := by
  let _ := φ.toAlgebra
  have := hloc
  set M := Submonoid.powers (algebraMap R st.algebra g)
  have hunit : IsUnit (φ (algebraMap R st.algebra g)) :=
    IsLocalization.Away.algebraMap_isUnit (S := st'.algebra) (algebraMap R st.algebra g)
  have hext : ∀ q : Ideal st.algebra, q.IsPrime → algebraMap R st.algebra g ∉ q →
      (q.map φ).IsPrime ∧ (q.map φ).comap φ = q := by
    intro q hq hgq
    have hd : Disjoint (M : Set st.algebra) q := by
      refine Set.disjoint_left.2 fun x hx hxq => ?_
      obtain ⟨m, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 hx
      exact hgq (hq.mem_of_pow_mem _ hxq)
    exact ⟨IsLocalization.isPrime_of_isPrime_disjoint M st'.algebra q hq hd,
      IsLocalization.under_map_of_isPrime_disjoint M st'.algebra hq hd⟩
  have hgnot : ∀ q' : Ideal st'.algebra, q'.IsPrime → algebraMap R st.algebra g ∉ q'.comap φ :=
    fun q' hq' hg => hq'.ne_top (Ideal.eq_top_of_isUnit_mem _ hg hunit)
  have hsig := logPhaseOneQs3_mem_sigma_iff LI ρ φ hφ vert g hloc hlam io₀ ep₀ h h'
  constructor
  · intro n' hn'
    have hn'p : n'.IsPrime := hn'.1.1
    rw [logPhaseOneQs3_mem_minimalPrimes_iff LI st' vert io₀ ep₀ h'] at hn'
    rw [logPhaseOneQs3_mem_minimalPrimes_iff LI st vert io₀ ep₀ h]
    obtain ⟨hn'S, hmin'⟩ := hn'
    refine ⟨(hsig n').1 hn'S, fun q hq hqn => ?_⟩
    have hqp : q.IsPrime := hq.1
    obtain ⟨hq'p, hcq⟩ := hext q hqp (fun hg => hgnot n' hn'p (hqn hg))
    have hq'S : q.map φ ∈ logPhaseOneSigma LI st' vert io₀ ep₀ :=
      (hsig (q.map φ)).2 (by rw [hcq]; exact hq)
    have := hmin' _ hq'S (Ideal.map_le_iff_le_comap.2 hqn)
    rw [← hcq, this]
  · intro n hn hgn
    have hnp : n.IsPrime := hn.1.1
    obtain ⟨hn'p, hcn⟩ := hext n hnp hgn
    refine ⟨hn'p, hcn, ?_⟩
    rw [logPhaseOneQs3_mem_minimalPrimes_iff LI st vert io₀ ep₀ h] at hn
    rw [logPhaseOneQs3_mem_minimalPrimes_iff LI st' vert io₀ ep₀ h']
    obtain ⟨hnS, hmin⟩ := hn
    refine ⟨(hsig (n.map φ)).2 (by rw [hcn]; exact hnS), fun q' hq' hq'n => ?_⟩
    have hq'p : q'.IsPrime := hq'.1
    have hc := hmin _ ((hsig q').1 hq') (by rw [← hcn]; exact Ideal.comap_mono hq'n)
    have hmc : (q'.comap φ).map φ = q' := IsLocalization.map_under M st'.algebra q'
    rw [← hmc, hc]

include hφ in

private theorem logPhaseOneQs3_centreIdeal_map (vert : Finset (Fin r)) (g : R)
    (hloc : letI := φ.toAlgebra; IsLocalization.Away (algebraMap R st.algebra g) st'.algebra)
    (hlam : st'.lam = st.lam) (io₀ : Lex (ℕᵒᵈ × LogValue)) (ep₀ : Fin r → ℝ)
    (h : LogPhaseOneSetting LI st vert io₀) (h' : LogPhaseOneSetting LI st' vert io₀) (a : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1) :
    logPhaseOneCentreIdeal LI st' vert io₀ ep₀ a =
      (logPhaseOneCentreIdeal LI st vert io₀ ep₀ a).map φ := by
  classical
  obtain ⟨hA, hB⟩ := logPhaseOneQs3_minimalPrimes LI ρ φ hφ vert g hloc hlam io₀ ep₀ h h'
  have hmem := logPhaseOneQs3_mem_centreIdeal_iff LI st vert io₀ ep₀ a
  have hmem' := logPhaseOneQs3_mem_centreIdeal_iff LI st' vert io₀ ep₀ a
  have hmin := (logPhaseOne_sigma LI st vert io₀ ep₀ h).1
  have hmin' := (logPhaseOne_sigma LI st' vert io₀ ep₀ h').1
  have := h.noetherian
  have _ : Algebra.FiniteType R st.algebra := (Subalgebra.fg_iff_finiteType _).1 h.s1
  have _ : IsNoetherianRing st.algebra := Algebra.FiniteType.isNoetherianRing R st.algebra
  have hLn : ∀ n ∈ (logPhaseOneSigmaIdeal LI st vert io₀ ep₀).minimalPrimes, ∀ [n.IsPrime],
      LogLocal p₀ d (Localization.AtPrime n) (logVerticalFamily st vert n) := by
    intro n hn _
    obtain ⟨-, hpt, hact, -⟩ := hmin hn
    exact (h.v12 n hpt hact).1
  have hLn' : ∀ n ∈ (logPhaseOneSigmaIdeal LI st' vert io₀ ep₀).minimalPrimes, ∀ [n.IsPrime],
      LogLocal p₀ d (Localization.AtPrime n) (logVerticalFamily st' vert n) := by
    intro n hn _
    obtain ⟨-, hpt, hact, -⟩ := hmin' hn
    exact (h'.v12 n hpt hact).1
  let _ := φ.toAlgebra
  have := hloc
  set g' := algebraMap R st.algebra g with hg'
  have hunit : IsUnit (φ g') := IsLocalization.Away.algebraMap_isUnit (S := st'.algebra) g'
  apply le_antisymm
  · intro x' hx'
    rw [hmem'] at hx'
    obtain ⟨⟨x, y⟩, hxy⟩ := IsLocalization.surj (Submonoid.powers g') x'
    obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).1 y.2
    have hxm : x' * φ g' ^ m = φ x := by
      rw [← map_pow, hm]
      exact hxy
    have hK : ∀ (n : Ideal st.algebra) (hn : n ∈ (logPhaseOneSigmaIdeal LI st vert io₀ ep₀).minimalPrimes),
        ∃ K : ℕ, (haveI : n.IsPrime := hn.1.1
          algebraMap st.algebra (Localization.AtPrime n) (g' ^ K * x) ∈
            LI.ideal (Localization.AtPrime n) (logVerticalFamily st vert n) a) := by
      intro n hn
      have hnp : n.IsPrime := hn.1.1
      by_cases hgn : g' ∈ n
      · obtain ⟨K, hK⟩ := logPhaseOneQs3_pow_mem LI st vert io₀ ep₀ h ha ha' n hn g' hgn
        refine ⟨K, ?_⟩
        rw [map_mul]
        exact Ideal.mul_mem_right _ _ hK
      · refine ⟨0, ?_⟩
        rw [pow_zero, one_mul]
        obtain ⟨hn'p, hcn, hn'min⟩ := hB n hn hgn
        have h1 := hx' (n.map φ) hn'min
        have h2 : algebraMap st'.algebra (Localization.AtPrime (n.map φ)) (φ x) ∈
            LI.ideal (Localization.AtPrime (n.map φ)) (logVerticalFamily st' vert (n.map φ)) a := by
          rw [← hxm, map_mul]
          exact Ideal.mul_mem_right _ _ h1
        exact ((logPhaseOneQs3_transfer' LI ρ φ hφ vert g hloc n (n.map φ) hcn (hLn n hn)
          (hLn' _ hn'min)).2.1 a ha ha' x).1 h2
    choose K hK using hK
    have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing st.algebra
      (logPhaseOneSigmaIdeal LI st vert io₀ ep₀)
    let F : Ideal st.algebra → ℕ := fun n =>
      if hn : n ∈ (logPhaseOneSigmaIdeal LI st vert io₀ ep₀).minimalPrimes then K n hn else 0
    let N : ℕ := ∑ n ∈ hfin.toFinset, F n
    have hKN : ∀ n (hn : n ∈ (logPhaseOneSigmaIdeal LI st vert io₀ ep₀).minimalPrimes),
        K n hn ≤ N := by
      intro n hn
      have h1 := Finset.single_le_sum (f := F) (fun _ _ => Nat.zero_le _)
        ((Set.Finite.mem_toFinset hfin).2 hn)
      have h2 : F n = K n hn := dif_pos hn
      rw [h2] at h1
      exact h1
    have hC : g' ^ N * x ∈ logPhaseOneCentreIdeal LI st vert io₀ ep₀ a := by
      rw [hmem]
      intro n _ hn
      have h1 := hK n hn
      rw [← Nat.sub_add_cancel (hKN n hn), pow_add, mul_assoc, map_mul]
      exact Ideal.mul_mem_left _ _ h1
    have h3 := Ideal.mem_map_of_mem φ hC
    rw [map_mul, ← hxm, map_pow] at h3
    have h4 : φ g' ^ (N + m) * x' ∈ (logPhaseOneCentreIdeal LI st vert io₀ ep₀ a).map φ := by
      convert h3 using 1
      ring
    exact (Ideal.unit_mul_mem_iff_mem _ (hunit.pow _)).1 h4
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, hmem']
    rw [hmem] at hx
    intro n' hn'p hn'
    have hnmin := hA n' hn'
    exact ((logPhaseOneQs3_transfer LI ρ φ hφ vert g hloc n' (hLn _ hnmin) (hLn' _ hn')).2.1
      a ha ha' x).2 (hx _ hnmin)

end Qs3Map

private theorem logPhaseOneQs3_mem_gen {r : ℕ} (vert : Finset (Fin r)) {A : Type*} [CommRing A]
    (G : ℝ → Ideal A) (T : Fin r → A) (ε : Fin r → ℝ) (a : ℝ) (m : ℕ) (b : Fin m → ℝ)
    (γ : Fin r → ℕ) (hb : ∀ i, 0 < b i ∧ b i ≤ 1) (hγ : ∀ j, γ j ≠ 0 → j ∈ vert)
    (ha : a ≤ ∑ i, b i + ∑ j, (γ j : ℝ) * ε j) (x : A)
    (hx : x ∈ (∏ i, G (b i)) * Ideal.span {∏ j, T j ^ γ j}) :
    x ∈ logGeneratedFiltration vert G T ε a :=
  Ideal.mem_iSup_of_mem m (Ideal.mem_iSup_of_mem b (Ideal.mem_iSup_of_mem γ
    (Ideal.mem_iSup_of_mem ⟨hb, hγ, ha⟩ hx)))

private theorem logPhaseOneQs3_tau_mem {R : Type u} [CommRing R] {r : ℕ} (st : AffineStage R r)
    (vert : Finset (Fin r)) (io₀ : Lex (ℕᵒᵈ × LogValue)) (ep₀ : Fin r → ℝ)
    (h : LogPhaseOneSetting LI st vert io₀) {N Nbig : ℕ} {e : Fin r → ℕ}
    (hD : LogPhaseOneStepData LI st vert io₀ ep₀ N Nbig e) (j : Fin r) :
    st.tauElem j ∈ logPhaseOneFiltration LI st vert io₀ ep₀ N (e j) := by
  classical
  have hN : (0 : ℝ) < N := by exact_mod_cast hD.pos_N
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hD.pos_N
  have hlev : ((e j : ℤ) : ℝ) / N = ep₀ j := by
    rw [Int.cast_natCast, hD.e_eq j]
    field_simp
  have hep0 : 0 ≤ ep₀ j := by
    have h0 : (0 : ℝ) ≤ N * ep₀ j := by rw [← hD.e_eq j]; exact Nat.cast_nonneg _
    exact (mul_nonneg_iff_of_pos_left hN).1 h0
  unfold logPhaseOneFiltration
  rw [hlev]
  have hprod0 : ∀ G : ℝ → Ideal st.algebra, (∏ i : Fin 0, G (Fin.elim0 i)) = ⊤ := by
    intro G
    rw [Fin.prod_univ_zero, Ideal.one_eq_top]
  have hpow0 : (∏ k, st.tauElem k ^ (0 : Fin r → ℕ) k) = 1 := by simp
  by_cases hj : j ∈ vert
  · refine logPhaseOneQs3_mem_gen vert _ _ _ _ 0 Fin.elim0 (Pi.single j 1) (fun i => i.elim0)
      (fun i hi => ?_) ?_ _ ?_
    · by_contra hiv
      apply hi
      rw [Pi.single_apply, if_neg]
      rintro rfl
      exact hiv hj
    · simp [Pi.single_apply]
    · rw [hprod0, Ideal.top_mul]
      apply Ideal.subset_span
      simp [Pi.single_apply]
  · by_cases hne : (logPhaseOneSigma LI st vert io₀ ep₀).Nonempty
    · obtain ⟨q, hq⟩ := hne
      obtain ⟨_hqp, -, -, -, hep⟩ := id hq
      have hle1 : ep₀ j ≤ 1 := by
        rw [← hep]
        unfold logEpAt
        rw [dif_neg (fun h => hj h.1), if_neg hj]
        exact Real.sSup_le (fun x hx => hx.2.1) zero_le_one
      rcases hep0.eq_or_lt with h0 | hpos
      · refine logPhaseOneQs3_mem_gen vert _ _ _ _ 0 Fin.elim0 0 (fun i => i.elim0)
          (fun i hi => (hi rfl).elim) ?_ _ ?_
        · simp [← h0]
        · rw [hprod0, Ideal.top_mul, hpow0, Ideal.span_singleton_one]
          exact Submodule.mem_top
      · have hτ := (logPhaseOne_map_centreIdeal LI st vert io₀ ep₀ h ⟨q, hq⟩).2.2 j hj hpos
        refine logPhaseOneQs3_mem_gen vert _ _ _ _ 1 (fun _ => ep₀ j) 0
          (fun _ => ⟨hpos, hle1⟩) (fun i hi => (hi rfl).elim) ?_ _ ?_
        · simp
        · rw [hpow0, Ideal.span_singleton_one, Ideal.mul_top, Fin.prod_univ_one]
          exact hτ
    · have htop : ∀ a, logPhaseOneCentreIdeal LI st vert io₀ ep₀ a = ⊤ := by
        intro a
        have hs : logPhaseOneSigmaIdeal LI st vert io₀ ep₀ = ⊤ := by
          rw [Set.not_nonempty_iff_eq_empty] at hne
          simp [logPhaseOneSigmaIdeal, hne]
        simp [logPhaseOneCentreIdeal, hs, Ideal.minimalPrimes_top]
      refine logPhaseOneQs3_mem_gen vert _ _ _ _ (e j) (fun _ => 1) 0
        (fun _ => ⟨one_pos, le_rfl⟩) (fun i hi => (hi rfl).elim) ?_ _ ?_
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          Pi.zero_apply, Nat.cast_zero, zero_mul]
        rw [hD.e_eq j]
        nlinarith
      · simp only [htop, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Ideal.top_pow,
          Ideal.top_mul, hpow0, Ideal.span_singleton_one]
        exact Submodule.mem_top

private def logPhaseOneQs3_stageFiltration {R : Type u} [CommRing R] {r : ℕ}
    (st : AffineStage R r) (vert : Finset (Fin r)) (io₀ : Lex (ℕᵒᵈ × LogValue))
    (ep₀ : Fin r → ℝ) (h : LogPhaseOneSetting LI st vert io₀) {N Nbig : ℕ} {e : Fin r → ℕ}
    (hD : LogPhaseOneStepData LI st vert io₀ ep₀ N Nbig e) : st.StageFiltration where
  N := Nbig
  nu := 1
  eps := e
  FF := logPhaseOneFiltration LI st vert io₀ ep₀ N
  m := (logPhaseOne_filtration_generated LI st vert io₀ ep₀ h hD).2.2.choose
  gen := (logPhaseOne_filtration_generated LI st vert io₀ ep₀ h hD).2.2.choose_spec.choose
  lvl := (logPhaseOne_filtration_generated LI st vert io₀ ep₀ h hD).2.2.choose_spec.choose_spec.choose
  one_le_N := lt_of_lt_of_le hD.pos_N hD.le_Nbig
  one_le_nu := le_rfl
  FF_of_nonpos := (logPhaseOne_filtration_generated LI st vert io₀ ep₀ h hD).2.1
  FF_antitone := fun i i' hii' => logPhaseOneQs3_gen_antitone vert _ _ _
    (div_le_div_of_nonneg_right (by exact_mod_cast hii') (Nat.cast_nonneg N))
  FF_mul := fun i i' => by
    refine (logPhaseOneQs3_gen_mul vert _ _ _ _ _).trans (le_of_eq ?_)
    unfold logPhaseOneFiltration
    congr 1
    push_cast
    ring
  FF_homogeneous := (logPhaseOne_filtration_generated LI st vert io₀ ep₀ h hD).1
  gen_homogeneous t := ((logPhaseOne_filtration_generated LI st vert io₀ ep₀ h
    hD).2.2.choose_spec.choose_spec.choose_spec.1 t).1
  one_le_lvl t := ((logPhaseOne_filtration_generated LI st vert io₀ ep₀ h
    hD).2.2.choose_spec.choose_spec.choose_spec.1 t).2.1
  lvl_le t := ((logPhaseOne_filtration_generated LI st vert io₀ ep₀ h
    hD).2.2.choose_spec.choose_spec.choose_spec.1 t).2.2
  FF_eq_span i := by
    rw [(logPhaseOne_filtration_generated LI st vert io₀ ep₀ h
      hD).2.2.choose_spec.choose_spec.choose_spec.2 i]
    congr 1
    ext x
    exact exists_congr fun β => and_congr_right fun _ => eq_comm
  tau_mem := logPhaseOneQs3_tau_mem LI st vert io₀ ep₀ h hD

theorem logPhaseOne_exists_filtration (hX : ExcellentHypotheses d X) (st : Stage X)
    (vert : Finset (Fin st.r)) (io₀ : Lex (ℕᵒᵈ × LogValue)) (ep₀ : Fin st.r → ℝ) (N Nbig : ℕ)
    (e : Fin st.r → ℕ)
    (hD : ∀ U : X.affineOpens, LogPhaseOneSetting LI (st.affine U) vert io₀ ∧
      LogPhaseOneStepData LI (st.affine U) vert io₀ ep₀ N Nbig e) :
    ∃ F : st.Filtration, F.nu = 1 ∧ F.eps = e ∧ ∀ U : X.affineOpens,
      (F.D U).FF = logPhaseOneFiltration LI (st.affine U) vert io₀ ep₀ N := by
  classical
  refine ⟨{ D := fun U => logPhaseOneQs3_stageFiltration LI (st.affine U) vert io₀ ep₀ (hD U).1
              (hD U).2
            N := Nbig
            nu := 1
            eps := e
            one_le_nu := le_rfl
            N_eq := fun _ => rfl
            nu_eq := fun _ => rfl
            eps_eq := fun _ => rfl
            map_plusIdeal := ?_ }, rfl, rfl, fun _ => rfl⟩
  intro U g v
  obtain ⟨φ, hφ, hloc⟩ := st.affine_basicOpen U g
  refine (AffineStage.StageFiltration.plusIdeal_map_of_isLocalization _ _ _ g
    (U.2.isLocalization_basicOpen g) φ hφ (fun l => ((st.J l).map_ideal_basicOpen U g).symm)
    (fun i => ?_) v).symm
  show logPhaseOneFiltration LI _ vert io₀ ep₀ N i =
    (logPhaseOneFiltration LI _ vert io₀ ep₀ N i).map φ
  unfold logPhaseOneFiltration
  rw [logPhaseOneQs3_gen_map]
  have hτ : (fun j => φ ((st.affine U).tauElem j)) = (st.affine (X.affineBasicOpen g)).tauElem :=
    funext (centreIdealLocalisation_map_tauElem _ φ hφ)
  rw [hτ]
  exact logPhaseOneQs3_gen_congr vert (fun b hb hb' =>
    logPhaseOneQs3_centreIdeal_map LI _ φ hφ vert g hloc rfl io₀ ep₀ (hD U).1 (hD _).1 b hb hb')
    _ _ _

section Qs4

section LogVertexM

variable {O : Type*} [CommRing O] {m₀ a₀ : ℕ} {ι : Type} [Fintype ι] (x : Fin m₀ → O)
  (Y : Fin a₀ → O) (e : ι → O) (N : ℕ) (nY : Fin a₀ → ℕ) (nE : ι → ℕ)

def logPhaseOneQs4M (t : ℝ) : Ideal O :=
  Ideal.span {g | ∃ (α : Fin m₀ → ℕ) (β : Fin a₀ → ℕ) (γ : ι → ℕ),
    t ≤ (N : ℝ) * ∑ i, (α i : ℝ) + ∑ j, (β j : ℝ) * (nY j : ℝ) + ∑ j, (γ j : ℝ) * (nE j : ℝ) ∧
      g = (∏ i, x i ^ α i) * (∏ j, Y j ^ β j) * ∏ j, e j ^ γ j}

theorem logPhaseOneQs4M_antitone {t t' : ℝ} (h : t ≤ t') :
    logPhaseOneQs4M x Y e N nY nE t' ≤ logPhaseOneQs4M x Y e N nY nE t := by
  refine Ideal.span_mono ?_
  rintro g ⟨α, β, γ, hw, rfl⟩
  exact ⟨α, β, γ, h.trans hw, rfl⟩

theorem logPhaseOneQs4M_eq_top {t : ℝ} (h : t ≤ 0) : logPhaseOneQs4M x Y e N nY nE t = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  exact Ideal.subset_span ⟨0, 0, 0, by simpa using h, by simp⟩

theorem logPhaseOneQs4M_mul (t t' : ℝ) :
    logPhaseOneQs4M x Y e N nY nE t * logPhaseOneQs4M x Y e N nY nE t' ≤
      logPhaseOneQs4M x Y e N nY nE (t + t') := by
  unfold logPhaseOneQs4M
  rw [Ideal.span_mul_span']
  refine Ideal.span_mono ?_
  rintro _ ⟨_, ⟨α, β, γ, hw, rfl⟩, _, ⟨α', β', γ', hw', rfl⟩, rfl⟩
  refine ⟨α + α', β + β', γ + γ', ?_, ?_⟩
  · simp only [Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib, mul_add]
    linarith
  · simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    ring

theorem logPhaseOneQs4_prod_single {M : Type*} [CommMonoid M] {κ : Type*} [Fintype κ]
    [DecidableEq κ] (f : κ → M) (k : κ) : ∏ k', f k' ^ (Pi.single k 1 : κ → ℕ) k' = f k := by
  rw [Finset.prod_eq_single k (fun k' _ hk' => by simp [hk']) (by simp)]
  simp

theorem logPhaseOneQs4_sum_single {κ : Type*} [Fintype κ] [DecidableEq κ] (f : κ → ℝ) (k : κ) :
    ∑ k', ((Pi.single k 1 : κ → ℕ) k' : ℝ) * f k' = f k := by
  rw [Finset.sum_eq_single k (fun k' _ hk' => by simp [hk']) (by simp)]
  simp

theorem logPhaseOneQs4_sum_single_one {κ : Type*} [Fintype κ] [DecidableEq κ] (k : κ) :
    ∑ k', ((Pi.single k 1 : κ → ℕ) k' : ℝ) = 1 := by
  rw [Finset.sum_eq_single k (fun k' _ hk' => by simp [hk']) (by simp)]
  simp

theorem logPhaseOneQs4M_x_mem (i : Fin m₀) : x i ∈ logPhaseOneQs4M x Y e N nY nE N := by
  refine Ideal.subset_span ⟨Pi.single i 1, 0, 0, ?_, ?_⟩
  · simp only [Pi.zero_apply, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
    rw [logPhaseOneQs4_sum_single_one, mul_one]
  · simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
    rw [logPhaseOneQs4_prod_single]

theorem logPhaseOneQs4M_Y_mem (j : Fin a₀) : Y j ∈ logPhaseOneQs4M x Y e N nY nE (nY j) := by
  refine Ideal.subset_span ⟨0, Pi.single j 1, 0, ?_, ?_⟩
  · simp only [Pi.zero_apply, Nat.cast_zero, zero_mul, Finset.sum_const_zero, mul_zero, zero_add,
      add_zero]
    rw [logPhaseOneQs4_sum_single]
  · simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul, mul_one]
    rw [logPhaseOneQs4_prod_single]

theorem logPhaseOneQs4M_e_mem (j : ι) : e j ∈ logPhaseOneQs4M x Y e N nY nE (nE j) := by
  refine Ideal.subset_span ⟨0, 0, Pi.single j 1, ?_, ?_⟩
  · simp only [Pi.zero_apply, Nat.cast_zero, zero_mul, Finset.sum_const_zero, mul_zero, zero_add,
      add_zero]
    rw [logPhaseOneQs4_sum_single]
  · simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul, mul_one]
    rw [logPhaseOneQs4_prod_single]

theorem logPhaseOneQs4M_lift_le (w : Fin a₀ → ℚ) (ε : ι → ℚ)
    (hnY : ∀ j, (nY j : ℝ) = N * (w j : ℝ)) (hnE : ∀ j, (nE j : ℝ) = N * (ε j : ℝ)) {b : ℝ}
    (hb1 : b ≤ 1) :
    Ideal.span (Set.range x) ⊔ logMonomialIdeal Y w e ε b ≤
      logPhaseOneQs4M x Y e N nY nE (N * b) := by
  refine sup_le ?_ ?_
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact logPhaseOneQs4M_antitone x Y e N nY nE
      (mul_le_of_le_one_right (Nat.cast_nonneg _) hb1) (logPhaseOneQs4M_x_mem x Y e N nY nE i)
  · unfold logMonomialIdeal
    rw [Ideal.span_le]
    rintro _ ⟨β, γ, hβ, rfl⟩
    refine Ideal.subset_span ⟨0, β, γ, ?_, by simp⟩
    have h1 : ∑ j, (β j : ℝ) * (nY j : ℝ) = N * ∑ j, (β j : ℝ) * (w j : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hnY j]; ring
    have h2 : ∑ j, (γ j : ℝ) * (nE j : ℝ) = N * ∑ j, (γ j : ℝ) * (ε j : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hnE j]; ring
    simp only [Pi.zero_apply, Nat.cast_zero, Finset.sum_const_zero, mul_zero, zero_add]
    rw [h1, h2, ← mul_add]
    exact mul_le_mul_of_nonneg_left hβ (Nat.cast_nonneg _)

theorem logPhaseOneQs4_T_eq :
    (logVertexT x Y e N nY nE : Laurent O 1) = AddMonoidAlgebra.single (fun _ => 1) 1 := by
  change Laurent.monomial (Pi.single 0 1) 1 = _
  congr 1
  funext i
  rw [Subsingleton.elim i 0]
  rfl

theorem logPhaseOneQs4_monomial_eq (k : ℤ) (α : Fin m₀ → ℕ) (β : Fin a₀ → ℕ) (γ : ι → ℕ) (m : ℕ)
    (hm : (m : ℤ) = k + N * ∑ i, (α i : ℤ) + ∑ j, (β j : ℤ) * (nY j : ℤ) +
      ∑ j, (γ j : ℤ) * (nE j : ℤ)) :
    (AddMonoidAlgebra.single (fun _ => k) ((∏ i, x i ^ α i) * (∏ j, Y j ^ β j) * ∏ j, e j ^ γ j) :
        Laurent O 1) =
      (∏ i, (AddMonoidAlgebra.single (fun _ : Fin 1 => -(N : ℤ)) (x i)) ^ α i) *
        (∏ j, (AddMonoidAlgebra.single (fun _ : Fin 1 => -(nY j : ℤ)) (Y j)) ^ β j) *
        (∏ j, (AddMonoidAlgebra.single (fun _ : Fin 1 => -(nE j : ℤ)) (e j)) ^ γ j) *
          (AddMonoidAlgebra.single (fun _ : Fin 1 => (1 : ℤ)) 1) ^ m := by
  simp only [vertexFiltration_single_pow, vertexFiltration_prod_single,
    vertexFiltration_single_mul_single, one_pow, mul_one]
  congr 1
  funext _
  have h1 : ∑ i, (α i : ℤ) * -(N : ℤ) = -(N * ∑ i, (α i : ℤ)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ j, (β j : ℤ) * -(nY j : ℤ) = -∑ j, (β j : ℤ) * (nY j : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 : ∑ j, (γ j : ℤ) * -(nE j : ℤ) = -∑ j, (γ j : ℤ) * (nE j : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1, h2, h3, hm]
  ring

theorem logPhaseOneQs4_single_mem {k : ℤ} {g : O}
    (hg : g ∈ logPhaseOneQs4M x Y e N nY nE (-k : ℝ)) :
    (AddMonoidAlgebra.single (fun _ => k) g : Laurent O 1) ∈ logVertexAlgebra x Y e N nY nE := by
  have hC : ∀ c : O, (AddMonoidAlgebra.single (fun _ : Fin 1 => (0 : ℤ)) c : Laurent O 1) ∈
      logVertexAlgebra x Y e N nY nE := fun c => (logVertexAlgebra x Y e N nY nE).algebraMap_mem c
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨α, β, γ, hw, rfl⟩ := hg
    have hw' : (0 : ℤ) ≤ k + N * ∑ i, (α i : ℤ) + ∑ j, (β j : ℤ) * (nY j : ℤ) +
        ∑ j, (γ j : ℤ) * (nE j : ℤ) := by
      have : ((0 : ℤ) : ℝ) ≤ ((k + N * ∑ i, (α i : ℤ) + ∑ j, (β j : ℤ) * (nY j : ℤ) +
          ∑ j, (γ j : ℤ) * (nE j : ℤ) : ℤ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    rw [logPhaseOneQs4_monomial_eq x Y e N nY nE k α β γ _ (Int.toNat_of_nonneg hw')]
    refine mul_mem (mul_mem (mul_mem
      (prod_mem fun i _ => pow_mem (logVertexX x Y e N nY nE i).2 _)
      (prod_mem fun j _ => pow_mem (logVertexY x Y e N nY nE j).2 _))
      (prod_mem fun j _ => pow_mem (logVertexE x Y e N nY nE j).2 _)) (pow_mem ?_ _)
    rw [← logPhaseOneQs4_T_eq x Y e N nY nE]
    exact (logVertexT x Y e N nY nE).2
  | zero => simpa using zero_mem (logVertexAlgebra x Y e N nY nE)
  | add a b _ _ ha hb =>
    rw [AddMonoidAlgebra.single_add]
    exact add_mem ha hb
  | smul c a _ ha =>
    rw [smul_eq_mul]
    have h1 : (AddMonoidAlgebra.single (fun _ => k) (c * a) : Laurent O 1) =
        AddMonoidAlgebra.single (fun _ : Fin 1 => (0 : ℤ)) c *
          AddMonoidAlgebra.single (fun _ => k) a := by
      rw [vertexFiltration_single_mul_single, zero_add]
    rw [h1]
    exact mul_mem (hC c) ha

end LogVertexM

section GenFilt

theorem logPhaseOneQs4_genFilt_le_comap {A B : Type*} [CommRing A] [CommRing B] {r : ℕ}
    (vert : Finset (Fin r)) (G : ℝ → Ideal A) (T : Fin r → A) (ε : Fin r → ℝ) (φ : A →+* B)
    (M : ℝ → Ideal B) (hmul : ∀ t t', M t * M t' ≤ M (t + t')) (htop : ∀ t, t ≤ 0 → M t = ⊤)
    (hanti : ∀ t t', t ≤ t' → M t' ≤ M t) (c : ℝ) (hc : 0 ≤ c)
    (hG : ∀ b, 0 < b → b ≤ 1 → G b ≤ (M (c * b)).comap φ)
    (hT : ∀ j ∈ vert, φ (T j) ∈ M (c * ε j)) (a : ℝ) :
    logGeneratedFiltration vert G T ε a ≤ (M (c * a)).comap φ := by
  have key : ∀ (m : ℕ) (b : Fin m → ℝ), (∀ i, 0 < b i ∧ b i ≤ 1) →
      ∏ i, G (b i) ≤ (M (c * ∑ i, b i)).comap φ := by
    intro m
    induction m with
    | zero =>
      intro b _
      simp [htop 0 le_rfl]
    | succ m ih =>
      intro b hb
      rw [Fin.prod_univ_succ, Fin.sum_univ_succ, mul_add]
      refine le_trans (Ideal.mul_mono (hG _ (hb 0).1 (hb 0).2) (ih _ fun i => hb i.succ)) ?_
      exact le_trans (Ideal.le_comap_mul φ) (Ideal.comap_mono (hmul _ _))
  have hpow : ∀ (y : B) (t : ℝ), y ∈ M t → ∀ n : ℕ, y ^ n ∈ M (n * t) := by
    intro y t hy n
    induction n with
    | zero => simp [htop 0 le_rfl]
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact hmul _ _ (Ideal.mul_mem_mul ih hy)
  have keyT : ∀ γ : Fin r → ℕ, (∀ j, γ j ≠ 0 → j ∈ vert) →
      φ (∏ j, T j ^ γ j) ∈ M (c * ∑ j, (γ j : ℝ) * ε j) := by
    intro γ hγ
    have hs : ∀ s : Finset (Fin r), φ (∏ j ∈ s, T j ^ γ j) ∈ M (c * ∑ j ∈ s, (γ j : ℝ) * ε j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [htop 0 le_rfl]
      | insert j s hj ih =>
        rw [Finset.prod_insert hj, Finset.sum_insert hj, mul_add, map_mul]
        refine hmul _ _ (Ideal.mul_mem_mul ?_ ih)
        by_cases h0 : γ j = 0
        · rw [h0, pow_zero, map_one, Nat.cast_zero, zero_mul, mul_zero, htop 0 le_rfl]
          trivial
        · rw [map_pow]
          have := hpow _ _ (hT j (hγ j h0)) (γ j)
          convert this using 2
          ring
    exact hs Finset.univ
  unfold logGeneratedFiltration
  refine iSup_le fun m => iSup_le fun b => iSup_le fun γ => iSup_le fun hb => ?_
  rw [Ideal.mul_le]
  intro u hu v hv
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 hv
  rw [Ideal.mem_comap, map_mul, map_mul]
  have h1 : φ u ∈ M (c * ∑ i, b i) := key m b hb.1 hu
  have h2 : φ t * φ (∏ j, T j ^ γ j) ∈ M (c * ∑ j, (γ j : ℝ) * ε j) :=
    Ideal.mul_mem_left _ _ (keyT γ hb.2.1)
  have h3 := hmul _ _ (Ideal.mul_mem_mul h1 h2)
  rw [← mul_add] at h3
  exact hanti _ _ (mul_le_mul_of_nonneg_left hb.2.2 hc) h3

end GenFilt

section LiftIntegral

theorem logPhaseOneQs4_monomial_mod {O : Type*} [CommRing O] [IsLocalRing O] {ι : Type}
    [Fintype ι] {a : ℕ} (Y : Fin a → O) (hYm : ∀ k, Y k ∈ maximalIdeal O) (w : Fin a → ℚ)
    (e : ι → O) (ε : ι → ℚ) {c : ℝ} (hc : 0 < c) :
    ∀ B ∈ logMonomialIdeal Y w e ε c, ∃ β : Fin a → O, (∀ k, β k ≠ 0 → c ≤ (w k : ℝ)) ∧
      B - ∑ k, β k * Y k ∈ maximalIdeal O ^ 2 ⊔ Ideal.span (Set.range e) := by
  intro B hB
  unfold logMonomialIdeal at hB
  induction hB using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨b, γ, hw, rfl⟩ := hg
    by_cases hγ : ∃ j, γ j ≠ 0
    · obtain ⟨j, hj⟩ := hγ
      refine ⟨0, by simp, ?_⟩
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
      refine Submodule.mem_sup_right (Ideal.mul_mem_left _ _ ?_)
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      exact Ideal.mul_mem_right _ _
        (Ideal.pow_mem_of_mem (Ideal.span (Set.range e))
          (Ideal.subset_span (Set.mem_range_self j)) _ (Nat.pos_of_ne_zero hj))
    · push Not at hγ
      have hγ0 : ∑ j, (γ j : ℝ) * (ε j : ℝ) = 0 := by simp [hγ]
      have hprodγ : ∏ j, e j ^ γ j = 1 := by simp [hγ]
      rw [hγ0, add_zero] at hw
      have hmem : ∏ k, Y k ^ b k ∈ maximalIdeal O ^ (∑ k, b k) := by
        rw [← Finset.prod_pow_eq_pow_sum]
        exact Ideal.prod_mem_prod fun k _ => Ideal.pow_mem_pow (hYm k) _
      rcases Nat.lt_or_ge (∑ k, b k) 2 with hs | hs
      · have hne : ∃ k, b k ≠ 0 := by
          by_contra hc'
          push Not at hc'
          have : ∑ k, (b k : ℝ) * (w k : ℝ) = 0 := by simp [hc']
          linarith
        obtain ⟨k, hk⟩ := hne
        have hbk : b k = 1 ∧ ∀ k', k' ≠ k → b k' = 0 := by
          have h2 : ∑ k', b k' = b k + ∑ k' ∈ Finset.univ.erase k, b k' :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
          refine ⟨by omega, fun k' hk' => ?_⟩
          have h3 : b k' ≤ ∑ k'' ∈ Finset.univ.erase k, b k'' :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _)
              (Finset.mem_erase.2 ⟨hk', Finset.mem_univ _⟩)
          omega
        have hprod : ∏ k', Y k' ^ b k' = Y k := by
          rw [Finset.prod_eq_single k (fun k' _ hk' => by rw [hbk.2 k' hk', pow_zero]) (by simp),
            hbk.1, pow_one]
        have hsum : ∑ k', (b k' : ℝ) * (w k' : ℝ) = w k := by
          rw [Finset.sum_eq_single k (fun k' _ hk' => by rw [hbk.2 k' hk']; simp) (by simp),
            hbk.1]
          simp
        refine ⟨Pi.single k 1, fun k' hk' => ?_, ?_⟩
        · have : k' = k := by
            by_contra h
            exact hk' (by simp [h])
          subst this
          rw [← hsum]
          exact hw
        · rw [hprod, hprodγ, mul_one]
          have : ∑ k', (Pi.single k (1 : O) : Fin a → O) k' * Y k' = Y k := by
            rw [Finset.sum_eq_single k (fun k' _ hk' => by simp [hk']) (by simp)]
            simp
          rw [this, sub_self]
          exact zero_mem _
      · refine ⟨0, by simp, ?_⟩
        simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
        rw [hprodγ, mul_one]
        exact Submodule.mem_sup_left (Ideal.pow_le_pow_right hs hmem)
  | zero => exact ⟨0, by simp, by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨β, hβ, hβm⟩ := hu
    obtain ⟨β', hβ', hβ'm⟩ := hv
    refine ⟨β + β', fun k hk => ?_, ?_⟩
    · by_cases h0 : β k = 0
      · exact hβ' k (by simpa [h0] using hk)
      · exact hβ k h0
    · have : u + v - ∑ k, (β + β') k * Y k = (u - ∑ k, β k * Y k) + (v - ∑ k, β' k * Y k) := by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        ring
      rw [this]
      exact add_mem hβm hβ'm
  | smul t v _ hv =>
    obtain ⟨β, hβ, hβm⟩ := hv
    refine ⟨fun k => t * β k, fun k hk => hβ k (fun h => hk (by simp [h])), ?_⟩
    have : t • v - ∑ k, (t * β k) * Y k = t * (v - ∑ k, β k * Y k) := by
      rw [smul_eq_mul, mul_sub, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [this]
    exact Ideal.mul_mem_left _ _ hβm

theorem logPhaseOneQs4_lift_integral {O : Type*} [CommRing O] [IsLocalRing O] {ι : Type}
    [Fintype ι] (ideal : ℝ → Ideal O) (centre : Ideal O) (e : ι → O) (ε : ι → ℚ) {m a f : ℕ}
    (x : Fin m → O) (Y : Fin a → O) (u : Fin f → O) (w : Fin a → ℚ)
    (hl : IsLogLift ideal centre e ε x Y u w) (hind : IsIndependentModulo e x Y u)
    (N : ℕ) (hN : 0 < N) (hNe : Even N)
    (hconst : ∀ (i : ℤ) (t : ℝ), 0 ≤ i → 2 * i + 2 ≤ (N : ℤ) → 2 * i / (N : ℝ) < t →
      t ≤ (2 * i + 2) / N → ideal t = ideal ((2 * i + 2) / N)) :
    ∀ j, ∃ nj : ℕ, (nj : ℝ) = N * (w j : ℝ) := by
  intro j
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hw0 : (0 : ℝ) < w j := by exact_mod_cast (hl.1 j).1
  have hw1 : (w j : ℝ) ≤ 1 := by exact_mod_cast (hl.1 j).2
  obtain ⟨M, hM⟩ := hNe
  have hNM : (N : ℝ) = 2 * M := by rw [hM]; push_cast; ring
  set c := ⌈(w j : ℝ) * M⌉₊ with hc
  have hcpos : 0 < c := Nat.ceil_pos.2 (mul_pos hw0 (by
    have : (0 : ℝ) < 2 * M := hNM ▸ hNr
    linarith))
  have hc1 : (c : ℝ) < (w j : ℝ) * M + 1 := Nat.ceil_lt_add_one (by positivity)
  have hc2 : (w j : ℝ) * M ≤ c := Nat.le_ceil _
  have hcM : c ≤ M := Nat.ceil_le.2 (by
    calc (w j : ℝ) * M ≤ 1 * M := mul_le_mul_of_nonneg_right hw1 (Nat.cast_nonneg _)
      _ = M := one_mul _)
  have hi0 : (0 : ℤ) ≤ (c : ℤ) - 1 := by omega
  have hiN : 2 * ((c : ℤ) - 1) + 2 ≤ (N : ℤ) := by rw [hM]; push_cast; omega
  have hlt : 2 * (((c : ℤ) - 1 : ℤ) : ℝ) / (N : ℝ) < (w j : ℝ) := by
    rw [div_lt_iff₀ hNr, hNM]; push_cast; nlinarith
  have hle : (w j : ℝ) ≤ (2 * (((c : ℤ) - 1 : ℤ) : ℝ) + 2) / N := by
    rw [le_div_iff₀ hNr, hNM]; push_cast; nlinarith
  have heq := hconst ((c : ℤ) - 1) (w j) hi0 hiN hlt hle
  have hM0 : (M : ℝ) ≠ 0 := by
    intro h0; rw [h0] at hNM; linarith
  have hval : (2 * (((c : ℤ) - 1 : ℤ) : ℝ) + 2) / N = (c : ℝ) / M := by
    rw [hNM]; push_cast
    field_simp
    ring
  rw [hval] at heq
  by_cases hcw : (c : ℝ) / M = w j
  · refine ⟨2 * c, ?_⟩
    rw [← hcw, hNM]
    push_cast
    field_simp
  · exfalso
    have hMpos : (0 : ℝ) < M := by
      have : (0 : ℝ) < 2 * M := hNM ▸ hNr
      linarith
    have hgt : (w j : ℝ) < (c : ℝ) / M := lt_of_le_of_ne (by
      rw [le_div_iff₀ hMpos]; exact hc2) (Ne.symm hcw)
    have hc0 : (0 : ℝ) < (c : ℝ) / M := hw0.trans hgt
    have hcle : (c : ℝ) / M ≤ 1 := by
      rw [div_le_one hMpos]; exact_mod_cast hcM
    have hmspan := hl.2.1
    have hYm : ∀ k, Y k ∈ maximalIdeal O := fun k => by
      rw [← hmspan]; exact Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨k, rfl⟩)))
    have hYj : Y j ∈ ideal (w j) := by
      rw [hl.2.2.2.1 _ hw0 hw1]
      refine Submodule.mem_sup_right (Ideal.subset_span ⟨Pi.single j 1, 0, ?_, ?_⟩)
      · simp only [Pi.zero_apply, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
        rw [logPhaseOneQs4_sum_single]
      · simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
        rw [logPhaseOneQs4_prod_single]
    rw [heq, hl.2.2.2.1 _ hc0 hcle] at hYj
    obtain ⟨A, hA, B, hB, hAB⟩ := Submodule.mem_sup.1 hYj
    obtain ⟨α, hα⟩ := Ideal.mem_span_range_iff_exists_fun.1 hA
    obtain ⟨β, hβ, hβm⟩ := logPhaseOneQs4_monomial_mod Y hYm w e ε hc0 B hB
    have hβj : β j = 0 := by
      by_contra h
      exact absurd (hβ j h) (not_le.2 hgt)
    have hcomb : ∑ i, (-α i) * x i + ∑ k, ((Pi.single j 1 : Fin a → O) k - β k) * Y k +
        ∑ k, (0 : Fin f → O) k * u k = B - ∑ k, β k * Y k := by
      have h1 : ∑ k, ((Pi.single j 1 : Fin a → O) k - β k) * Y k =
          Y j - ∑ k, β k * Y k := by
        simp only [sub_mul, Finset.sum_sub_distrib]
        congr 1
        rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
        simp
      rw [h1]
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, neg_mul,
        Finset.sum_neg_distrib]
      rw [← hAB, ← hα]
      ring
    have hh := (hind _ _ _ (by rw [hcomb]; exact hβm)).2.1 j
    rw [hβj, sub_zero] at hh
    simp only [Pi.single_eq_same] at hh
    exact (maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).2 hh)

end LiftIntegral

theorem logPhaseOneQs4_logLocal_ringEquiv {p₀ d : ℕ} {O O' : Type u} [CommRing O] [IsLocalRing O]
    [CommRing O'] [IsLocalRing O'] {ι : Type} [Fintype ι] (e : ι → O) (φ : O ≃+* O')
    (h : LogLocal p₀ d O e) : LogLocal p₀ d O' (fun j => φ (e j)) := by
  have hdom := h.isDomain
  have hdim : ringKrullDim O = ringKrullDim O' := ringKrullDim_eq_of_ringEquiv φ
  have hres : ResidueField O ≃+* ResidueField O' := ResidueField.mapEquiv φ
  have hchar : ringChar (ResidueField O') = ringChar (ResidueField O) := by
    have : CharP (ResidueField O') (ringChar (ResidueField O)) :=
      charP_of_injective_ringHom hres.toRingHom.injective (ringChar (ResidueField O))
    exact ringChar.eq (ResidueField O') _
  have hspan : Ideal.span (Set.range (fun j => φ (e j))) =
      (Ideal.span (Set.range e)).map (φ : O →+* O') := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  refine ⟨?_, ?_, ?_, h.nonempty, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Function.Injective.isDomain (φ.symm : O' →+* O) φ.symm.injective
  · exact Excellent.isExcellentRing_of_ringEquiv φ h.excellent
  · rw [← hdim]; exact h.dim_le
  · have := h.infinite_residueField
    exact Infinite.of_injective (⇑hres) hres.injective
  · rw [hchar]; exact h.prime_residueChar
  · rw [hchar]; exact h.le_residueChar
  · intro j
    rw [hchar]
    have := Ideal.mem_map_of_mem (φ : O →+* O') (h.residueChar_mem j)
    rwa [Ideal.map_span, Set.image_singleton, map_natCast] at this
  · intro j
    have hj := h.mem_maximalIdeal j
    rw [mem_maximalIdeal, mem_nonunits_iff] at hj ⊢
    exact fun hu => hj ((isUnit_map_iff φ _).1 hu)
  · have hq : ringKrullDim (O' ⧸ Ideal.span (Set.range (fun j => φ (e j)))) =
        ringKrullDim (O ⧸ Ideal.span (Set.range e)) :=
      (ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv _ _ φ hspan)).symm
    rw [hq, ← hdim]
    exact h.dim_quotient

section Qs4Affine

variable {R : Type u} [CommRing R] {r : ℕ}
  (st : AffineStage R r) (vert : Finset (Fin r)) (io₀ : Lex (ℕᵒᵈ × LogValue)) (ep₀ : Fin r → ℝ)

theorem logPhaseOneQs4_centre_top (h : LogPhaseOneSetting LI st vert io₀) (q : Ideal st.algebra)
    [q.IsPrime] (hpt : st.IsPoint q) (hqS : q ∉ logPhaseOneSigma LI st vert io₀ ep₀) {a : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) :
    (logPhaseOneCentreIdeal LI st vert io₀ ep₀ a).map
      (algebraMap st.algebra (Localization.AtPrime q)) = ⊤ := by
  by_cases hne : (logPhaseOneSigma LI st vert io₀ ep₀).Nonempty
  · exact ((logPhaseOne_map_centreIdeal LI st vert io₀ ep₀ h hne).1 q hpt a ha ha1).2 hqS
  · have hempty : logPhaseOneSigma LI st vert io₀ ep₀ = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
    have hC : logPhaseOneCentreIdeal LI st vert io₀ ep₀ a = ⊤ := by
      refine eq_top_iff.2 fun y _ => ?_
      unfold logPhaseOneCentreIdeal
      rw [Submodule.mem_iInf]
      intro n
      rw [Submodule.mem_iInf]
      intro hn
      exfalso
      unfold logPhaseOneSigmaIdeal at hn
      rw [hempty, sInf_empty] at hn
      exact hn.1.1.ne_top (top_le_iff.1 hn.1.2)
    rw [hC, Ideal.map_top]

theorem logPhaseOneQs4_le_genFilt {A : Type*} [CommRing A] (G : ℝ → Ideal A) (T : Fin r → A)
    (ε : Fin r → ℝ) {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    G b ≤ logGeneratedFiltration vert G T ε b := by
  intro y hy
  refine Ideal.mem_iSup_of_mem 1 (Ideal.mem_iSup_of_mem (fun _ => b)
    (Ideal.mem_iSup_of_mem 0 (Ideal.mem_iSup_of_mem ⟨fun _ => ⟨hb, hb1⟩, fun j hj => absurd rfl hj,
      by simp⟩ ?_)))
  simp only [Finset.univ_unique, Finset.prod_singleton, Pi.zero_apply, pow_zero,
    Finset.prod_const_one, Ideal.span_singleton_one, Ideal.mul_top]
  exact hy

variable {N Nbig : ℕ} {e : Fin r → ℕ} (st' : AffineStage R (r + 1))

theorem logPhaseOneQs4_shear_tau_castSucc {FF : ℤ → Ideal st.algebra}
    (hst' : IsLevelSuccessor st FF e st') (j0 : Fin r) :
    levelShearMap st FF e st' hst' (st'.tauElem (Fin.castSucc j0)) =
      AddMonoidAlgebra.single (fun _ => -(e j0 : ℤ)) (st.tauElem j0) := by
  have h0 : Laurent.monomial (Pi.single j0 1 : Fin r → ℤ) (1 : R) ∈ st.algebra := st.tau_mem j0
  have hF : (⟨_, h0⟩ : st.algebra) ∈ FF (∑ j, (e j : ℤ) * (Pi.single j0 1 : Fin r → ℤ) j - 0) := by
    have h1 : ∑ j, (e j : ℤ) * (Pi.single j0 1 : Fin r → ℤ) j - 0 = e j0 := by
      rw [sub_zero, Finset.sum_eq_single j0 (fun j _ hj => by simp [hj]) (by simp)]
      simp
    rw [h1]
    exact levelSucc_tau_mem hst' j0
  have heq : st'.tauElem (Fin.castSucc j0) =
      ⟨_, levelShearMap_monomial_mem st FF e st' hst' h0 hF⟩ := by
    apply Subtype.ext
    change Laurent.monomial (Pi.single (Fin.castSucc j0) 1) 1 =
      Laurent.monomial (Fin.snoc (Pi.single j0 1) 0) 1
    congr 1
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Fin.castSucc_ne_last]
    · rcases eq_or_ne j j0 with rfl | hj
      · simp
      · simp [hj]
  rw [heq, levelShearMap_monomial st FF e st' hst' h0 hF]
  congr 1
  · funext _
    rw [Finset.sum_eq_single j0 (fun j _ hj => by simp [hj]) (by simp)]
    simp

theorem logPhaseOneQs4_comap_mem_sigma (h : LogPhaseOneSetting LI st vert io₀)
    (hD : LogPhaseOneStepData LI st vert io₀ ep₀ N Nbig e)
    (hst' : IsLevelSuccessor st (logPhaseOneFiltration LI st vert io₀ ep₀ N) e st')
    (hgood : IsLevelSuccessorGood st e st') (q' : Ideal st'.algebra) [q'.IsPrime]
    (hpt : st'.IsPoint q') (hT : st'.tauElem (Fin.last r) ∈ q') :
    q'.comap (levelShearBase st _ e st' hst'
        (logPhaseOne_filtration_generated LI st vert io₀ ep₀ h hD).2.1
        (logPhaseOne_filtration_generated LI st vert io₀ ep₀ h hD).1) ∈
      logPhaseOneSigma LI st vert io₀ ep₀ := by
  obtain ⟨hFF, hFFtop, -⟩ := logPhaseOne_filtration_generated LI st vert io₀ ep₀ h hD
  set base := levelShearBase st _ e st' hst' hFFtop hFF with hbase
  have hqpt := levelShearBase_comap_isPoint st _ e st' hst' hFFtop hFF hgood q' hpt
  have : (q'.comap base).IsPrime := hqpt.1
  by_contra hqS
  have hNr : (0 : ℝ) < N := by exact_mod_cast hD.pos_N
  have hpos : (0 : ℝ) < 1 / N := by positivity
  have hle1 : (1 : ℝ) / N ≤ 1 := by
    rw [div_le_one hNr]; exact_mod_cast hD.pos_N
  have hmap := logPhaseOneQs4_centre_top LI st vert io₀ ep₀ h (q'.comap base) hqpt hqS hpos hle1
  have hnle : ¬ logPhaseOneCentreIdeal LI st vert io₀ ep₀ (1 / N) ≤ q'.comap base := by
    intro hle'
    have h1 := Ideal.map_mono (f := algebraMap st.algebra (Localization.AtPrime (q'.comap base))) hle'
    rw [hmap, IsLocalization.AtPrime.map_eq_maximalIdeal] at h1
    exact (maximalIdeal.isMaximal _).ne_top (top_le_iff.1 h1)
  obtain ⟨g, hC, hq⟩ := Set.not_subset.1 hnle
  have hF1 : g ∈ logPhaseOneFiltration LI st vert io₀ ep₀ N 1 := by
    have := logPhaseOneQs4_le_genFilt vert (logPhaseOneCentreIdeal LI st vert io₀ ep₀) st.tauElem ep₀
      hpos hle1 hC
    simpa [logPhaseOneFiltration] using this
  obtain ⟨y, hy⟩ := levelShearMap_exists_single st _ e st' hst' hFF 1 g hF1
  have hyT : y * st'.tauElem (Fin.last r) = base g := by
    apply levelShearMap_injective st _ e st' hst'
    rw [map_mul, hy, levelShearMap_tau_last st _ e st' hst' hFFtop, levelShearMap_levelShearBase,
      AddMonoidAlgebra.single_mul_single, mul_one]
    exact congrArg (fun k => AddMonoidAlgebra.single k g) (by funext _; simp)
  apply hq
  change base g ∈ q'
  rw [← hyT]
  exact Ideal.mul_mem_left _ _ hT

end Qs4Affine

section Qs4Vertex

variable {R : Type u} [CommRing R] {r : ℕ}
  (st : AffineStage R r) (vert : Finset (Fin r)) (io₀ : Lex (ℕᵒᵈ × LogValue)) (ep₀ : Fin r → ℝ)
  {N Nbig : ℕ} {e : Fin r → ℕ} (st' : AffineStage R (r + 1))

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in

theorem logPhaseOneQs4_vertex (h : LogPhaseOneSetting LI st vert io₀)
    (hD : LogPhaseOneStepData LI st vert io₀ ep₀ N Nbig e)
    (hw : ∀ (q : Ideal st.algebra) [q.IsPrime], q ∈ logPhaseOneSigma LI st vert io₀ ep₀ →
      LI.weights (Localization.AtPrime q) (logVerticalFamily st vert q) ≠ 0)
    (hst' : IsLevelSuccessor st (logPhaseOneFiltration LI st vert io₀ ep₀ N) e st')
    (hgood : IsLevelSuccessorGood st e st')
    (q' : Ideal st'.algebra) [hq' : q'.IsPrime] (hpt : st'.IsPoint q')
    (hT : st'.tauElem (Fin.last r) ∈ q') :
    LogLocal p₀ d (Localization.AtPrime q') (logVerticalFamily st' (logNextVert vert) q') ∧
      io₀ < LI.io (Localization.AtPrime q') (logVerticalFamily st' (logNextVert vert) q') := by
  obtain ⟨hFF, hFFtop, -⟩ := logPhaseOne_filtration_generated LI st vert io₀ ep₀ h hD
  set FF := logPhaseOneFiltration LI st vert io₀ ep₀ N with hFFdef
  set base := levelShearBase st FF e st' hst' hFFtop hFF with hbase
  set q := q'.comap base with hqdef
  have hqpt : st.IsPoint q := levelShearBase_comap_isPoint st FF e st' hst' hFFtop hFF hgood q' hpt
  have hqS : q ∈ logPhaseOneSigma LI st vert io₀ ep₀ :=
    logPhaseOneQs4_comap_mem_sigma LI st vert io₀ ep₀ st' h hD hst' hgood q' hpt hT
  have : q.IsPrime := hqpt.1
  have hne : (logPhaseOneSigma LI st vert io₀ ep₀).Nonempty := ⟨q, hqS⟩
  obtain ⟨hqp', -, hact, hqio, hqep⟩ := id hqS
  obtain ⟨hLL, hdim⟩ := h.v12 q hqpt hact
  have hmu : 1 < LI.mu (Localization.AtPrime q) (logVerticalFamily st vert q) := by
    have h1 := h.one_lt_mu
    rw [← hqio] at h1
    exact h1
  have hwne := hw q hqS
  obtain ⟨m₀, a₀, f₀, x, Y, u, w, hl, hind⟩ :=
    LI.lift (Localization.AtPrime q) (logVerticalFamily st vert q) hLL hmu hwne
  have hNpos := hD.pos_N
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  choose nY hnY using logPhaseOneQs4_lift_integral
    (LI.ideal (Localization.AtPrime q) (logVerticalFamily st vert q))
    (LI.centre (Localization.AtPrime q) (logVerticalFamily st vert q)) (logVerticalFamily st vert q)
    (LI.weights (Localization.AtPrime q) (logVerticalFamily st vert q)) x Y u w hl hind N hNpos
    hD.even_N (fun i t hi hiN ht ht' => hD.const q hqS _ i t hi hiN ht ht')
  set nE : {j // j ∈ vert ∧ st.tauElem j ∈ q} → ℕ := fun j => e j.1 with hnEdef
  have hep : ∀ j : {j // j ∈ vert ∧ st.tauElem j ∈ q},
      ((LI.weights (Localization.AtPrime q) (logVerticalFamily st vert q) j : ℚ) : ℝ) = ep₀ j.1 := by
    intro j
    rw [← hqep]
    unfold logEpAt
    rw [dif_pos j.2]
  have hnE : ∀ j, (nE j : ℝ) =
      N * ((LI.weights (Localization.AtPrime q) (logVerticalFamily st vert q) j : ℚ) : ℝ) := by
    intro j
    rw [hep j]
    exact hD.e_eq j.1
  have hwE : ∀ j, LI.weights (Localization.AtPrime q) (logVerticalFamily st vert q) j =
      (nE j : ℚ) / N := by
    intro j
    have h1 : ((LI.weights (Localization.AtPrime q) (logVerticalFamily st vert q) j : ℚ) : ℝ) =
        ((nE j : ℚ) / N : ℚ) := by
      push_cast
      rw [hnE j]
      field_simp
    exact_mod_cast h1
  have hlift' : IsLogLift (LI.ideal (Localization.AtPrime q) (logVerticalFamily st vert q))
      (LI.centre (Localization.AtPrime q) (logVerticalFamily st vert q)) (logVerticalFamily st vert q)
      (LI.weights (Localization.AtPrime q) (logVerticalFamily st vert q)) x Y u
      (fun j => (nY j : ℚ) / N) := by
    have hw' : (fun j => (nY j : ℚ) / N) = w := by
      funext j
      have h1 : ((nY j : ℚ) : ℝ) = ((N * w j : ℚ) : ℝ) := by push_cast; exact hnY j
      have h2 : (nY j : ℚ) = N * w j := by exact_mod_cast h1
      rw [h2]
      field_simp
    rw [hw']
    exact hl

  set Φ : st'.algebra →+* Laurent (Localization.AtPrime q) 1 :=
    (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (algebraMap st.algebra (Localization.AtPrime q))).comp
      (levelShearMap st FF e st' hst') with hΦ
  have hΦc : ∀ y k, (Φ y).coeff k = algebraMap st.algebra (Localization.AtPrime q)
      ((levelShearMap st FF e st' hst' y).coeff k) := fun y k => by
    simp only [hΦ, RingHom.comp_apply, AddMonoidAlgebra.coeff_mapRingHom]
  have hΦs : ∀ y k b, levelShearMap st FF e st' hst' y = AddMonoidAlgebra.single k b →
      Φ y = AddMonoidAlgebra.single k (algebraMap st.algebra (Localization.AtPrime q) b) := by
    intro y k b hy
    simp only [hΦ, RingHom.comp_apply, hy, AddMonoidAlgebra.mapRingHom_single]
  have hCmap : ∀ b, 0 < b → b ≤ 1 → (logPhaseOneCentreIdeal LI st vert io₀ ep₀ b).map
      (algebraMap st.algebra (Localization.AtPrime q)) =
        LI.ideal (Localization.AtPrime q) (logVerticalFamily st vert q) b := fun b hb hb1 =>
    ((logPhaseOne_map_centreIdeal LI st vert io₀ ep₀ h hne).1 q hqpt b hb hb1).1 hqS
  have hCle : ∀ b, 0 < b → b ≤ 1 → logPhaseOneCentreIdeal LI st vert io₀ ep₀ b ≤
      (logPhaseOneQs4M x Y (logVerticalFamily st vert q) N nY nE (N * b)).comap
        (algebraMap st.algebra (Localization.AtPrime q)) := by
    intro b hb hb1 z hz
    have h1 : algebraMap st.algebra (Localization.AtPrime q) z ∈
        LI.ideal (Localization.AtPrime q) (logVerticalFamily st vert q) b := by
      rw [← hCmap b hb hb1]
      exact Ideal.mem_map_of_mem _ hz
    rw [hl.2.2.2.1 b hb hb1] at h1
    exact logPhaseOneQs4M_lift_le x Y _ N nY nE w _ (fun j => hnY j) hnE hb1 h1
  have hτM : ∀ j ∈ vert, algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j) ∈
      logPhaseOneQs4M x Y (logVerticalFamily st vert q) N nY nE (N * ep₀ j) := by
    intro j hj
    by_cases hτ : st.tauElem j ∈ q
    · have h1 := logPhaseOneQs4M_e_mem x Y (logVerticalFamily st vert q) N nY nE ⟨j, hj, hτ⟩
      rw [show (nE ⟨j, hj, hτ⟩ : ℝ) = N * ep₀ j from hD.e_eq j] at h1
      exact h1
    · have h0 : ep₀ j = 0 := by
        rw [← hqep]
        unfold logEpAt
        rw [dif_neg (fun hh => hτ hh.2), if_pos hj]
      rw [h0, mul_zero, logPhaseOneQs4M_eq_top x Y _ N nY nE le_rfl]
      trivial
  have hFFM : ∀ (i : ℤ) (f : st.algebra), f ∈ FF i →
      algebraMap st.algebra (Localization.AtPrime q) f ∈
        logPhaseOneQs4M x Y (logVerticalFamily st vert q) N nY nE i := by
    intro i f hf
    have h1 := logPhaseOneQs4_genFilt_le_comap vert (logPhaseOneCentreIdeal LI st vert io₀ ep₀)
      st.tauElem ep₀ (algebraMap st.algebra (Localization.AtPrime q))
      (logPhaseOneQs4M x Y (logVerticalFamily st vert q) N nY nE)
      (logPhaseOneQs4M_mul x Y _ N nY nE) (fun t ht => logPhaseOneQs4M_eq_top x Y _ N nY nE ht)
      (fun t t' htt => logPhaseOneQs4M_antitone x Y _ N nY nE htt) N (Nat.cast_nonneg _) hCle hτM
      (i / N) hf
    have h2 : (N : ℝ) * (i / N) = i := by field_simp
    rw [h2] at h1
    exact h1
  have hΦmem : ∀ y, Φ y ∈ logVertexAlgebra x Y (logVerticalFamily st vert q) N nY nE := by
    intro y
    rw [← AddMonoidAlgebra.sum_coeff_single (Φ y), Finsupp.sum]
    refine sum_mem fun k _ => ?_
    rw [hΦc]
    have h2 := hFFM _ _ (levelShearMap_coeff_mem_FF' st FF e st' hst' y k)
    have h3 := logPhaseOneQs4_single_mem x Y (logVerticalFamily st vert q) N nY nE (k := k 0)
      (g := algebraMap st.algebra (Localization.AtPrime q)
        ((levelShearMap st FF e st' hst' y).coeff k)) (by simpa using h2)
    convert h3 using 2
    funext i
    rw [Subsingleton.elim i 0]
  set Φ' : st'.algebra →+* logVertexAlgebra x Y (logVerticalFamily st vert q) N nY nE :=
    Φ.codRestrict _ hΦmem with hΦ'

  let S : Submonoid st'.algebra :=
    { carrier := {y | ∃ t, t ∉ q ∧ levelShearMap st FF e st' hst' y = AddMonoidAlgebra.single 0 t}
      one_mem' := ⟨1, fun h => (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).2 h),
        by rw [map_one]; rfl⟩
      mul_mem' := by
        rintro a b ⟨t, ht, hta⟩ ⟨t', ht', htb⟩
        refine ⟨t * t', fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim ht ht', ?_⟩
        rw [map_mul, hta, htb, AddMonoidAlgebra.single_mul_single, add_zero] }
  have hSbase : ∀ y ∈ S, ∃ t, t ∉ q ∧ y = base t := by
    rintro y ⟨t, ht, hy⟩
    refine ⟨t, ht, levelShearMap_injective st FF e st' hst' ?_⟩
    rw [hy, levelShearMap_levelShearBase]
  have hSdisj : Disjoint (S : Set st'.algebra) q' := by
    refine Set.disjoint_left.2 fun y hy hyq => ?_
    obtain ⟨t, ht, rfl⟩ := hSbase y hy
    exact ht hyq
  have hAlgO : ∀ c : Localization.AtPrime q,
      ((algebraMap (Localization.AtPrime q) (logVertexAlgebra x Y (logVerticalFamily st vert q) N nY nE) c :
        logVertexAlgebra x Y (logVerticalFamily st vert q) N nY nE) :
          Laurent (Localization.AtPrime q) 1) = AddMonoidAlgebra.single 0 c := fun c => by
    change algebraMap (Localization.AtPrime q) (Laurent (Localization.AtPrime q) 1) c = _
    simp [AddMonoidAlgebra.coe_algebraMap]
  have hΦbase : ∀ b, Φ (base b) = AddMonoidAlgebra.single 0 (algebraMap st.algebra _ b) := fun b =>
    hΦs _ _ _ (levelShearMap_levelShearBase st FF e st' hst' hFFtop hFF b)
  have hbaseS : ∀ t, t ∉ q → base t ∈ S := fun t ht =>
    ⟨t, ht, levelShearMap_levelShearBase st FF e st' hst' hFFtop hFF t⟩
  have hfrac : ∀ (b : ℝ), 0 < b → b ≤ 1 →
      ∀ z ∈ LI.ideal (Localization.AtPrime q) (logVerticalFamily st vert q) b,
      ∃ f ∈ logPhaseOneCentreIdeal LI st vert io₀ ep₀ b, ∃ t, t ∉ q ∧
        z * algebraMap st.algebra (Localization.AtPrime q) t = algebraMap st.algebra _ f := by
    intro b hb hb1 z hz
    rw [← hCmap b hb hb1] at hz
    obtain ⟨⟨⟨f, hf⟩, ⟨t, ht⟩⟩, hft⟩ := (IsLocalization.mem_map_algebraMap_iff q.primeCompl _).1 hz
    exact ⟨f, hf, t, ht, hft⟩
  have hCF : ∀ (b : ℝ) (n : ℕ), 0 < b → b ≤ 1 → ((n : ℤ) : ℝ) / N = b →
      logPhaseOneCentreIdeal LI st vert io₀ ep₀ b ≤ FF n := by
    intro b n hb hb1 hn f hf
    show f ∈ logGeneratedFiltration vert _ st.tauElem ep₀ (((n : ℤ) : ℝ) / N)
    rw [hn]
    exact logPhaseOneQs4_le_genFilt vert _ st.tauElem ep₀ hb hb1 hf
  letI : Algebra st'.algebra (logVertexAlgebra x Y (logVerticalFamily st vert q) N nY nE) :=
    Φ'.toAlgebra
  have hloc : IsLocalization S (logVertexAlgebra x Y (logVerticalFamily st vert q) N nY nE) := by
    rw [isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨y, t, ht, hy⟩
      have hu := IsLocalization.map_units (Localization.AtPrime q) (⟨t, ht⟩ : q.primeCompl)
      have heq : algebraMap st'.algebra (logVertexAlgebra x Y (logVerticalFamily st vert q) N nY nE) y =
          algebraMap (Localization.AtPrime q) (logVertexAlgebra x Y (logVerticalFamily st vert q) N nY nE)
            (algebraMap st.algebra _ t) := by
        apply Subtype.ext
        rw [hAlgO]
        exact hΦs y 0 t hy
      rw [heq]
      exact hu.map _
    · rintro ⟨z0, hz0⟩
      suffices H : ∃ (y : st'.algebra) (s : st'.algebra), s ∈ S ∧ z0 * Φ s = Φ y by
        obtain ⟨y, s, hs, h⟩ := H
        exact ⟨(y, ⟨s, hs⟩), Subtype.ext h⟩
      induction hz0 using Algebra.adjoin_induction with
      | mem g hg =>
        rcases hg with ((hg | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
        · rw [Set.mem_singleton_iff] at hg
          subst hg
          refine ⟨st'.tauElem (Fin.last r), 1, S.one_mem, ?_⟩
          rw [map_one, mul_one, hΦs _ _ _ (levelShearMap_tau_last st FF e st' hst' hFFtop), map_one]
          exact logPhaseOneQs4_T_eq x Y (logVerticalFamily st vert q) N nY nE
        · have hx1 : x i ∈ LI.ideal (Localization.AtPrime q) (logVerticalFamily st vert q) 1 := by
            rw [hl.2.2.2.1 1 one_pos le_rfl]
            exact Submodule.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)
          obtain ⟨f, hf, t, ht, hft⟩ := hfrac 1 one_pos le_rfl _ hx1
          have hfF : f ∈ FF N := hCF 1 N one_pos le_rfl (by rw [Int.cast_natCast, div_self hNr.ne']) hf
          obtain ⟨y, hy⟩ := levelShearMap_exists_single st FF e st' hst' hFF N f hfF
          refine ⟨y, base t, hbaseS t ht, ?_⟩
          rw [hΦbase, hΦs _ _ _ hy]
          change AddMonoidAlgebra.single _ _ * _ = _
          rw [AddMonoidAlgebra.single_mul_single, add_zero, hft]
        · have hw0 : (0 : ℝ) < w j := by exact_mod_cast (hl.1 j).1
          have hw1 : (w j : ℝ) ≤ 1 := by exact_mod_cast (hl.1 j).2
          have hY1 : Y j ∈ LI.ideal (Localization.AtPrime q) (logVerticalFamily st vert q) (w j) := by
            rw [hl.2.2.2.1 _ hw0 hw1]
            refine Submodule.mem_sup_right (Ideal.subset_span ⟨Pi.single j 1, 0, ?_, ?_⟩)
            · simp only [Pi.zero_apply, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
              rw [logPhaseOneQs4_sum_single]
            · simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
              rw [logPhaseOneQs4_prod_single]
          obtain ⟨f, hf, t, ht, hft⟩ := hfrac _ hw0 hw1 _ hY1
          have hfF : f ∈ FF (nY j) := hCF _ (nY j) hw0 hw1 (by
            rw [Int.cast_natCast, hnY j]; field_simp) hf
          obtain ⟨y, hy⟩ := levelShearMap_exists_single st FF e st' hst' hFF (nY j) f hfF
          refine ⟨y, base t, hbaseS t ht, ?_⟩
          rw [hΦbase, hΦs _ _ _ hy]
          change AddMonoidAlgebra.single _ _ * _ = _
          rw [AddMonoidAlgebra.single_mul_single, add_zero, hft]
        · obtain ⟨y, hy⟩ := levelShearMap_exists_single st FF e st' hst' hFF (e j.1) _
            (levelSucc_tau_mem hst' j.1)
          refine ⟨y, 1, S.one_mem, ?_⟩
          rw [map_one, mul_one, hΦs _ _ _ hy]
          rfl
      | algebraMap c =>
        obtain ⟨⟨b, ⟨t, ht⟩⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl c
        refine ⟨base b, base t, hbaseS t ht, ?_⟩
        rw [hΦbase, hΦbase]
        change algebraMap (Localization.AtPrime q) (Laurent (Localization.AtPrime q) 1) _ * _ = _
        rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self,
          RingHom.id_apply, AddMonoidAlgebra.single_mul_single, add_zero, IsLocalization.mk'_spec]
      | add a b _ _ ha hb =>
        obtain ⟨y1, s1, hs1, h1⟩ := ha
        obtain ⟨y2, s2, hs2, h2⟩ := hb
        refine ⟨y1 * s2 + y2 * s1, s1 * s2, S.mul_mem hs1 hs2, ?_⟩
        rw [map_add, map_mul, map_mul, map_mul, ← h1, ← h2]
        ring
      | mul a b _ _ ha hb =>
        obtain ⟨y1, s1, hs1, h1⟩ := ha
        obtain ⟨y2, s2, hs2, h2⟩ := hb
        refine ⟨y1 * y2, s1 * s2, S.mul_mem hs1 hs2, ?_⟩
        rw [map_mul, map_mul, ← h1, ← h2]
        ring
    · intro y1 y2 h12
      have hd : Φ (y1 - y2) = 0 := by
        have := congrArg Subtype.val h12
        change Φ y1 = Φ y2 at this
        rw [map_sub, this, sub_self]
      set L := levelShearMap st FF e st' hst' (y1 - y2) with hL
      have hzero : ∀ kk, ∃ t : st.algebra, t ∉ q ∧ t * L.coeff kk = 0 := by
        intro kk
        have h0 : algebraMap st.algebra (Localization.AtPrime q) (L.coeff kk) = 0 := by
          rw [← hΦc, hd]; rfl
        obtain ⟨⟨t, ht⟩, htk⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl _ _).1 h0
        exact ⟨t, ht, htk⟩
      choose tt htt1 htt2 using hzero
      set t := ∏ kk ∈ L.coeff.support, tt kk with ht
      have htq : t ∉ q := by
        intro hmem
        obtain ⟨kk, -, hk⟩ := Ideal.IsPrime.prod_mem_iff.1 hmem
        exact htt1 kk hk
      refine ⟨⟨base t, hbaseS t htq⟩, ?_⟩
      rw [← sub_eq_zero, ← mul_sub]
      apply levelShearMap_injective st FF e st' hst'
      rw [map_mul, levelShearMap_levelShearBase, map_zero, ← hL]
      conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single L, Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_eq_zero fun kk hk => ?_
      rw [AddMonoidAlgebra.single_mul_single, zero_add]
      have : t * L.coeff kk = 0 := by
        rw [ht, ← Finset.prod_erase_mul _ _ hk, mul_assoc, htt2, mul_zero]
      rw [this, AddMonoidAlgebra.single_zero]

  set q₁ := q'.map (algebraMap st'.algebra (logVertexAlgebra x Y (logVerticalFamily st vert q) N nY nE))
    with hq₁
  have hq₁p : q₁.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint S _ q' hq' hSdisj
  have hcomap : q₁.comap (algebraMap st'.algebra
      (logVertexAlgebra x Y (logVerticalFamily st vert q) N nY nE)) = q' :=
    IsLocalization.under_map_of_isPrime_disjoint S _ hq' hSdisj
  have halg : ∀ y, ((algebraMap st'.algebra
      (logVertexAlgebra x Y (logVerticalFamily st vert q) N nY nE) y :
        logVertexAlgebra x Y (logVerticalFamily st vert q) N nY nE) :
          Laurent (Localization.AtPrime q) 1) = Φ y := fun y => rfl
  have hTimg : algebraMap st'.algebra (logVertexAlgebra x Y (logVerticalFamily st vert q) N nY nE)
      (st'.tauElem (Fin.last r)) = logVertexT x Y (logVerticalFamily st vert q) N nY nE := by
    apply Subtype.ext
    rw [halg, hΦs _ _ _ (levelShearMap_tau_last st FF e st' hst' hFFtop), map_one]
    exact (logPhaseOneQs4_T_eq x Y (logVerticalFamily st vert q) N nY nE).symm
  have hT₁ : logVertexT x Y (logVerticalFamily st vert q) N nY nE ∈ q₁ := by
    rw [← hTimg]
    exact Ideal.mem_map_of_mem _ hT
  have hm₁ : (maximalIdeal (Localization.AtPrime q)).map
      (algebraMap (Localization.AtPrime q)
        (logVertexAlgebra x Y (logVerticalFamily st vert q) N nY nE)) ≤ q₁ := by
    rw [Ideal.map_le_iff_le_comap]
    intro z hz
    obtain ⟨⟨b, ⟨t, ht⟩⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl z
    have hb : b ∈ q := (IsLocalization.AtPrime.mk'_mem_maximal_iff _ q b ⟨t, ht⟩).1 hz
    rw [Ideal.mem_comap]
    change algebraMap _ _ (IsLocalization.mk' (Localization.AtPrime q) b (⟨t, ht⟩ : q.primeCompl)) ∈ q₁
    rw [IsLocalization.mk'_eq_mul_mk'_one, map_mul]
    refine Ideal.mul_mem_right _ _ ?_
    have : algebraMap (Localization.AtPrime q)
        (logVertexAlgebra x Y (logVerticalFamily st vert q) N nY nE) (algebraMap st.algebra _ b) =
        algebraMap st'.algebra _ (base b) := Subtype.ext (by rw [hAlgO, halg, hΦbase])
    rw [this]
    exact Ideal.mem_map_of_mem _ hb

  have hkey : ∀ (hX : ∀ i, logVertexX x Y (logVerticalFamily st vert q) N nY nE i ∈ q₁)
      (hY : ∀ j, logVertexY x Y (logVerticalFamily st vert q) N nY nE j ∈ q₁)
      (hE : ∀ j, 0 < LI.weights (Localization.AtPrime q) (logVerticalFamily st vert q) j →
        logVertexE x Y (logVerticalFamily st vert q) N nY nE j ∈ q₁) (i0 : ℤ),
      1 ≤ i0 → ∀ g0 (hg0 : g0 ∈ logPhaseOneQs4M x Y (logVerticalFamily st vert q) N nY nE i0),
        (⟨AddMonoidAlgebra.single (fun _ => -i0) g0,
          logPhaseOneQs4_single_mem x Y _ N nY nE (k := -i0) (by simpa using hg0)⟩ :
            logVertexAlgebra x Y (logVerticalFamily st vert q) N nY nE) ∈ q₁ := by
    intro hX hY hE i0 hi0 g0 hg0
    induction hg0 using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨α, β, γ, hw, rfl⟩ := hg
      have hw' : (0 : ℤ) ≤ -i0 + N * ∑ i, (α i : ℤ) + ∑ j, (β j : ℤ) * (nY j : ℤ) +
          ∑ j, (γ j : ℤ) * (nE j : ℤ) := by
        have : ((0 : ℤ) : ℝ) ≤ ((-i0 + N * ∑ i, (α i : ℤ) + ∑ j, (β j : ℤ) * (nY j : ℤ) +
            ∑ j, (γ j : ℤ) * (nE j : ℤ) : ℤ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast this
      have heq : (⟨AddMonoidAlgebra.single (fun _ => -i0)
          ((∏ i, x i ^ α i) * (∏ j, Y j ^ β j) * ∏ j, logVerticalFamily st vert q j ^ γ j),
          logPhaseOneQs4_single_mem x Y _ N nY nE (k := -i0) (by
            simpa using (show (∏ i, x i ^ α i) * (∏ j, Y j ^ β j) *
              ∏ j, logVerticalFamily st vert q j ^ γ j ∈
                logPhaseOneQs4M x Y (logVerticalFamily st vert q) N nY nE i0 from
              Ideal.subset_span ⟨α, β, γ, hw, rfl⟩))⟩ :
            logVertexAlgebra x Y (logVerticalFamily st vert q) N nY nE) =
          (∏ i, logVertexX x Y (logVerticalFamily st vert q) N nY nE i ^ α i) *
            (∏ j, logVertexY x Y (logVerticalFamily st vert q) N nY nE j ^ β j) *
            (∏ j, logVertexE x Y (logVerticalFamily st vert q) N nY nE j ^ γ j) *
            logVertexT x Y (logVerticalFamily st vert q) N nY nE ^
              (-i0 + N * ∑ i, (α i : ℤ) + ∑ j, (β j : ℤ) * (nY j : ℤ) +
                ∑ j, (γ j : ℤ) * (nE j : ℤ)).toNat := by
        apply Subtype.ext
        simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, SubmonoidClass.coe_finsetProd]
        rw [logPhaseOneQs4_monomial_eq x Y _ N nY nE (-i0) α β γ _ (Int.toNat_of_nonneg hw'),
          logPhaseOneQs4_T_eq x Y _ N nY nE]
        rfl
      rw [heq]
      by_cases hα : ∃ i, α i ≠ 0
      · obtain ⟨i, hi⟩ := hα
        refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ ?_))
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (hX i) _ (Nat.pos_of_ne_zero hi))
      by_cases hβ : ∃ j, β j ≠ 0
      · obtain ⟨j, hj⟩ := hβ
        refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ ?_))
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
        exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (hY j) _ (Nat.pos_of_ne_zero hj))
      by_cases hγ : ∃ j, γ j ≠ 0 ∧ 0 < LI.weights (Localization.AtPrime q)
          (logVerticalFamily st vert q) j
      · obtain ⟨j, hj, hjw⟩ := hγ
        refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ ?_)
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
        exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (hE j hjw) _ (Nat.pos_of_ne_zero hj))
      exfalso
      push Not at hα hβ hγ
      have h0 : ∀ j, (γ j : ℝ) * (nE j : ℝ) = 0 := by
        intro j
        by_cases hj : γ j = 0
        · simp [hj]
        · have hle := hγ j hj
          have hnj : (nE j : ℝ) = 0 := by
            have h1 := hnE j
            have h2 : ((LI.weights (Localization.AtPrime q) (logVerticalFamily st vert q) j : ℚ) : ℝ)
                ≤ 0 := by exact_mod_cast hle
            have h3 : (0 : ℝ) ≤ nE j := Nat.cast_nonneg _
            nlinarith
          rw [hnj, mul_zero]
      simp only [hα, hβ, h0, Nat.cast_zero, Finset.sum_const_zero, mul_zero, zero_mul,
        add_zero] at hw
      have : (1 : ℝ) ≤ i0 := by exact_mod_cast hi0
      linarith
    | zero =>
      have : (⟨AddMonoidAlgebra.single (fun _ => -i0) (0 : Localization.AtPrime q),
          logPhaseOneQs4_single_mem x Y _ N nY nE (k := -i0)
            (by simpa using (zero_mem (logPhaseOneQs4M x Y (logVerticalFamily st vert q) N nY nE i0)))⟩ :
            logVertexAlgebra x Y (logVerticalFamily st vert q) N nY nE) = 0 := Subtype.ext (by simp)
      rw [this]
      exact zero_mem _
    | add a b ha hb iha ihb =>
      have : (⟨AddMonoidAlgebra.single (fun _ => -i0) (a + b),
          logPhaseOneQs4_single_mem x Y _ N nY nE (k := -i0) (by simpa using (show a + b ∈
            logPhaseOneQs4M x Y (logVerticalFamily st vert q) N nY nE i0 from add_mem ha hb))⟩ :
            logVertexAlgebra x Y (logVerticalFamily st vert q) N nY nE) =
          ⟨_, logPhaseOneQs4_single_mem x Y _ N nY nE (k := -i0) (by simpa using (show a ∈
            logPhaseOneQs4M x Y (logVerticalFamily st vert q) N nY nE i0 from ha))⟩ +
            ⟨_, logPhaseOneQs4_single_mem x Y _ N nY nE (k := -i0) (by simpa using (show b ∈
              logPhaseOneQs4M x Y (logVerticalFamily st vert q) N nY nE i0 from hb))⟩ :=
        Subtype.ext (by simp [AddMonoidAlgebra.single_add])
      rw [this]
      exact add_mem iha ihb
    | smul c a ha iha =>
      have : (⟨AddMonoidAlgebra.single (fun _ => -i0) (c • a),
          logPhaseOneQs4_single_mem x Y _ N nY nE (k := -i0) (by simpa using (show c • a ∈
            logPhaseOneQs4M x Y (logVerticalFamily st vert q) N nY nE i0 from
              Submodule.smul_mem _ c ha))⟩ :
            logVertexAlgebra x Y (logVerticalFamily st vert q) N nY nE) =
          algebraMap (Localization.AtPrime q)
            (logVertexAlgebra x Y (logVerticalFamily st vert q) N nY nE) c *
            ⟨_, logPhaseOneQs4_single_mem x Y _ N nY nE (k := -i0) (by simpa using (show a ∈
              logPhaseOneQs4M x Y (logVerticalFamily st vert q) N nY nE i0 from ha))⟩ := by
        apply Subtype.ext
        rw [Subalgebra.coe_mul, hAlgO]
        show AddMonoidAlgebra.single (fun _ => -i0) (c • a) =
          AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.single (fun _ => -i0) a
        rw [AddMonoidAlgebra.single_mul_single, zero_add, smul_eq_mul]
      rw [this]
      exact Ideal.mul_mem_left _ _ iha
  have hnot : ¬ ((∀ i, logVertexX x Y (logVerticalFamily st vert q) N nY nE i ∈ q₁) ∧
      (∀ j, logVertexY x Y (logVerticalFamily st vert q) N nY nE j ∈ q₁) ∧
      ∀ j, 0 < LI.weights (Localization.AtPrime q) (logVerticalFamily st vert q) j →
        logVertexE x Y (logVerticalFamily st vert q) N nY nE j ∈ q₁) := by
    rintro ⟨hX, hY, hE⟩
    obtain ⟨-, l, c, g, hg, hc, hgq⟩ := (hgood q' hq').1 hpt.2.2
    have hgm := eq_monomial_of_isHomogeneousOfDegree hg
    obtain ⟨hh, hF⟩ := (hst' l c ((g : Laurent R (r + 1)).coeff (Fin.snoc l c))).1 (g.2 _)
    have hgeq : g = ⟨_, levelShearMap_monomial_mem st FF e st' hst' hh hF⟩ := Subtype.ext hgm
    have hgl := levelShearMap_monomial st FF e st' hst' hh hF
    rw [← hgeq] at hgl
    have hi1 : 1 ≤ ∑ j, (e j : ℤ) * l j - c := by omega
    have hM := hFFM _ _ hF
    have h1 := hkey hX hY hE _ hi1 _ hM
    have hΦg : algebraMap st'.algebra (logVertexAlgebra x Y (logVerticalFamily st vert q) N nY nE) g =
        ⟨_, logPhaseOneQs4_single_mem x Y _ N nY nE
          (k := -(∑ j, (e j : ℤ) * l j - c)) (by simpa using hM)⟩ := by
      apply Subtype.ext
      rw [halg, hΦs _ _ _ hgl]
      congr 1
      funext _
      ring
    apply hgq
    rw [← hcomap, Ideal.mem_comap, hΦg]
    exact h1

  have hq₁hom : IsHomogeneousIdealOf q₁ := by
    intro z hz kk hk
    obtain ⟨⟨⟨y, hy⟩, ⟨s, hs⟩⟩, hzs⟩ := (IsLocalization.mem_map_algebraMap_iff S _).1 hz
    obtain ⟨t, ht, rfl⟩ := hSbase s hs
    have hzs' : (z : Laurent (Localization.AtPrime q) 1) *
        AddMonoidAlgebra.single 0 (algebraMap st.algebra _ t) = Φ y := by
      have := congrArg Subtype.val hzs
      simp only [Subalgebra.coe_mul] at this
      rw [halg, halg, hΦbase] at this
      exact this
    have hcoef : (z : Laurent (Localization.AtPrime q) 1).coeff kk *
        algebraMap st.algebra (Localization.AtPrime q) t = (Φ y).coeff kk := by
      rw [← hzs', AddMonoidAlgebra.coeff_mul_single_zero]
    obtain ⟨yk, hyk1, hyk2⟩ := levelShearMap_exists_part st FF e st' hst' y kk
    have hykq : yk ∈ q' := hyk2 q' hpt.2.1 hy
    have hu := IsLocalization.map_units (Localization.AtPrime q) (⟨t, ht⟩ : q.primeCompl)
    obtain ⟨v, hv⟩ := hu
    have heq : (⟨Laurent.component (z : Laurent (Localization.AtPrime q) 1) kk, hk⟩ :
        logVertexAlgebra x Y (logVerticalFamily st vert q) N nY nE) = algebraMap st'.algebra _ yk *
          algebraMap (Localization.AtPrime q)
            (logVertexAlgebra x Y (logVerticalFamily st vert q) N nY nE) (↑v⁻¹) := by
      apply Subtype.ext
      rw [Subalgebra.coe_mul, hAlgO, halg, hΦs _ _ _ hyk1, ← hΦc, ← hcoef,
        AddMonoidAlgebra.single_mul_single, add_zero]
      change Laurent.monomial kk _ = _
      simp only [Laurent.monomial]
      congr 1
      change (z : Laurent (Localization.AtPrime q) 1).coeff kk = _
      rw [← hv, mul_assoc, Units.mul_inv, mul_one]
    rw [heq]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hykq)

  have : q₁.IsPrime := hq₁p
  have hl1 : IsLocalization.AtPrime (Localization.AtPrime q₁)
      (q₁.comap (algebraMap st'.algebra
        (logVertexAlgebra x Y (logVerticalFamily st vert q) N nY nE))) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization S _ q₁
  have hkey2 : ∀ (P P' : Ideal st'.algebra) [P.IsPrime] [P'.IsPrime], P = P' →
      IsLocalization.AtPrime (Localization.AtPrime q₁) P →
        IsLocalization.AtPrime (Localization.AtPrime q₁) P' := by
    intro P P' _ _ h
    subst h
    exact id
  have hl2 := hkey2 _ q' hcomap hl1
  let e0 : Localization.AtPrime q' ≃ₐ[st'.algebra] Localization.AtPrime q₁ :=
    IsLocalization.algEquiv q'.primeCompl _ _
  have hv := LI.vertex (Localization.AtPrime q) (logVerticalFamily st vert q) hLL hdim hmu hwne
    m₀ a₀ f₀ x Y u N nY nE hNpos hwE hlift' hind q₁ hq₁hom hT₁ hm₁ hnot

  have he0 : ∀ y : st'.algebra, e0 (algebraMap st'.algebra (Localization.AtPrime q') y) =
      algebraMap (logVertexAlgebra x Y (logVerticalFamily st vert q) N nY nE)
        (Localization.AtPrime q₁) (algebraMap st'.algebra _ y) := by
    intro y
    rw [AlgEquiv.commutes, IsScalarTower.algebraMap_apply st'.algebra
      (logVertexAlgebra x Y (logVerticalFamily st vert q) N nY nE) (Localization.AtPrime q₁)]
  have hτcoe : ∀ j0 : Fin r, ((algebraMap st'.algebra
      (logVertexAlgebra x Y (logVerticalFamily st vert q) N nY nE) (st'.tauElem (Fin.castSucc j0)) :
        logVertexAlgebra x Y (logVerticalFamily st vert q) N nY nE) : Laurent (Localization.AtPrime q) 1) =
      AddMonoidAlgebra.single (fun _ => -(e j0 : ℤ))
        (algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j0)) := by
    intro j0
    rw [halg, hΦs _ _ _ (logPhaseOneQs4_shear_tau_castSucc st st' hst' j0)]
  have hτin : ∀ (k : {j // j ∈ vert ∧ st.tauElem j ∈ q}),
      algebraMap st'.algebra (logVertexAlgebra x Y (logVerticalFamily st vert q) N nY nE)
        (st'.tauElem (Fin.castSucc k.1)) = logVertexE x Y (logVerticalFamily st vert q) N nY nE k := by
    intro k
    apply Subtype.ext
    rw [hτcoe]
    rfl
  have hτout : ∀ j0 ∈ vert, st.tauElem j0 ∉ q → st'.tauElem (Fin.castSucc j0) ∉ q' := by
    intro j0 hj0 hτ hmem
    have h0 : ep₀ j0 = 0 := by
      rw [← hqep]
      unfold logEpAt
      rw [dif_neg (fun hh => hτ hh.2), if_pos hj0]
    have he0' : e j0 = 0 := by
      have := hD.e_eq j0
      rw [h0, mul_zero] at this
      exact_mod_cast this
    have himg : algebraMap st'.algebra (logVertexAlgebra x Y (logVerticalFamily st vert q) N nY nE)
        (st'.tauElem (Fin.castSucc j0)) = algebraMap (Localization.AtPrime q)
          (logVertexAlgebra x Y (logVerticalFamily st vert q) N nY nE)
          (algebraMap st.algebra _ (st.tauElem j0)) := by
      apply Subtype.ext
      rw [hτcoe, hAlgO, he0']
      congr 1
    have hu := (IsLocalization.map_units (Localization.AtPrime q)
      (⟨st.tauElem j0, hτ⟩ : q.primeCompl)).map
        (algebraMap (Localization.AtPrime q) (logVertexAlgebra x Y (logVerticalFamily st vert q) N nY nE))
    have hin : algebraMap st'.algebra (logVertexAlgebra x Y (logVerticalFamily st vert q) N nY nE)
        (st'.tauElem (Fin.castSucc j0)) ∈ q₁ := Ideal.mem_map_of_mem _ hmem
    rw [himg] at hin
    exact hq₁p.ne_top (Ideal.eq_top_of_isUnit_mem _ hin hu)
  have hmemτ : ∀ j0 : Fin r, st'.tauElem (Fin.castSucc j0) ∈ q' ↔
      algebraMap st'.algebra (logVertexAlgebra x Y (logVerticalFamily st vert q) N nY nE)
        (st'.tauElem (Fin.castSucc j0)) ∈ q₁ := by
    intro j0
    rw [← Ideal.mem_comap, hcomap]
  have hlast : Fin.last r ∈ logNextVert vert :=
    Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have hcast : ∀ j0 ∈ vert, Fin.castSucc j0 ∈ logNextVert vert := fun j0 hj0 =>
    Finset.mem_union_left _ (Finset.mem_map_of_mem _ hj0)
  let g : Option {k : {j // j ∈ vert ∧ st.tauElem j ∈ q} //
      logVertexE x Y (logVerticalFamily st vert q) N nY nE k ∈ q₁} →
      {j : Fin (r + 1) // j ∈ logNextVert vert ∧ st'.tauElem j ∈ q'} := fun o =>
    match o with
    | none => ⟨Fin.last r, hlast, hT⟩
    | some k => ⟨Fin.castSucc k.1.1, hcast _ k.1.2.1, (hmemτ _).2 (by rw [hτin]; exact k.2)⟩
  have hg : Function.Bijective g := by
    constructor
    · rintro (_ | ⟨k, hk⟩) (_ | ⟨k', hk'⟩) hkk
      · rfl
      · exact absurd (congrArg Subtype.val hkk) (Fin.castSucc_ne_last _).symm
      · exact absurd (congrArg Subtype.val hkk) (Fin.castSucc_ne_last _)
      · have h1 : k.1 = k'.1 := Fin.castSucc_injective _ (congrArg Subtype.val hkk)
        have h2 : k = k' := Subtype.ext h1
        subst h2
        rfl
    · rintro ⟨j, hjv, hjq⟩
      rcases Finset.mem_union.1 hjv with hj | hj
      · obtain ⟨j0, hj0, rfl⟩ := Finset.mem_map.1 hj
        have hτ : st.tauElem j0 ∈ q := by
          by_contra hτ
          exact hτout j0 hj0 hτ hjq
        refine ⟨some ⟨⟨j0, hj0, hτ⟩, ?_⟩, Subtype.ext rfl⟩
        rw [← hτin]
        exact (hmemτ j0).1 hjq
      · rw [Finset.mem_singleton] at hj
        subst hj
        exact ⟨none, rfl⟩
  have hgV : ∀ o, e0 (logVerticalFamily st' (logNextVert vert) q' (g o)) =
      logVertexFamily x Y (logVerticalFamily st vert q) N nY nE q₁ o := by
    rintro (_ | ⟨k, hk⟩)
    · show e0 (algebraMap st'.algebra _ (st'.tauElem (Fin.last r))) = _
      rw [he0, hTimg]
      rfl
    · show e0 (algebraMap st'.algebra _ (st'.tauElem (Fin.castSucc k.1))) = _
      rw [he0, hτin]
      rfl
  let σ := (Equiv.ofBijective g hg).symm
  have hfam : ∀ j, logVerticalFamily st' (logNextVert vert) q' j =
      e0.symm.toRingEquiv (logVertexFamily x Y (logVerticalFamily st vert q) N nY nE q₁ (σ j)) := by
    intro j
    have h1 := hgV (σ j)
    rw [show g (σ j) = j from Equiv.ofBijective_apply_symm_apply g hg j] at h1
    rw [← h1]
    show _ = e0.symm (e0 _)
    exact (e0.symm_apply_apply _).symm
  have hLL' : LogLocal p₀ d (Localization.AtPrime q') (logVerticalFamily st' (logNextVert vert) q') :=
    logPhaseOneFinite_logLocal_equiv
      (fun o => e0.symm.toRingEquiv (logVertexFamily x Y (logVerticalFamily st vert q) N nY nE q₁ o))
      _ σ hfam (logPhaseOneQs4_logLocal_ringEquiv _ e0.symm.toRingEquiv hv.1)
  obtain ⟨hmuE, hvalE, -⟩ := LI.map_ringEquiv (Localization.AtPrime q') (Localization.AtPrime q₁)
    (logVerticalFamily st' (logNextVert vert) q') e0.toRingEquiv hLL'
  obtain ⟨hmuσ, hvalσ⟩ := logPhaseOneFinite_io_equiv LI
    (logVertexFamily x Y (logVerticalFamily st vert q) N nY nE q₁)
    (fun j => e0.toRingEquiv (logVerticalFamily st' (logNextVert vert) q' j)) σ
    (fun j => by
      rw [hfam j]
      show e0 (e0.symm _) = _
      exact e0.apply_symm_apply _) hv.1
  refine ⟨hLL', ?_⟩
  have hio' : LI.io (Localization.AtPrime q') (logVerticalFamily st' (logNextVert vert) q') =
      LI.io (Localization.AtPrime q₁) (logVertexFamily x Y (logVerticalFamily st vert q) N nY nE q₁) := by
    unfold LogStageInvariant.io
    rw [← hmuE, ← hvalE, hmuσ, hvalσ]
  rw [hio', ← hqio]
  exact hv.2

end Qs4Vertex

end Qs4

theorem logPhaseOneQs5_logLocal_unit_mul {p₀ d : ℕ} {O : Type u} [CommRing O] [IsLocalRing O]
    {ι : Type} [Fintype ι] (e : ι → O) (c : ι → Oˣ) (h : LogLocal p₀ d O e) :
    LogLocal p₀ d O (fun j => (c j : O) * e j) where
  isDomain := h.isDomain
  excellent := h.excellent
  dim_le := h.dim_le
  nonempty := h.nonempty
  infinite_residueField := h.infinite_residueField
  prime_residueChar := h.prime_residueChar
  le_residueChar := h.le_residueChar
  residueChar_mem := fun j => by
    rw [Ideal.span_singleton_mul_left_unit (c j).isUnit]
    exact h.residueChar_mem j
  mem_maximalIdeal := fun j => Ideal.mul_mem_left _ _ (h.mem_maximalIdeal j)
  dim_quotient := by
    have hJ : Ideal.span (Set.range fun j => (c j : O) * e j) = Ideal.span (Set.range e) := by
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
      · rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        have h1 : e j = ((c j)⁻¹ : Oˣ) * ((c j : O) * e j) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
        rw [SetLike.mem_coe, h1]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
    rw [hJ]
    exact h.dim_quotient

section Qs5Poly

open Polynomial

theorem logPhaseOneQs5_mem_map_C_iff {O : Type u} [CommRing O] [IsLocalRing O] (J : Ideal O)
    (y : O) :
    algebraMap (Polynomial O) (Localization.AtPrime ((maximalIdeal O).map (C : O →+* O[X]))) (C y) ∈
      (J.map (C : O →+* O[X])).map
        (algebraMap (Polynomial O) (Localization.AtPrime ((maximalIdeal O).map (C : O →+* O[X])))) ↔
      y ∈ J := by
  constructor
  · intro h
    rw [IsLocalization.mem_map_algebraMap_iff ((maximalIdeal O).map (C : O →+* O[X])).primeCompl]
      at h
    obtain ⟨⟨⟨a, ha⟩, ⟨s, hs⟩⟩, hsa⟩ := h
    simp only at hsa
    rw [← map_mul, IsLocalization.eq_iff_exists ((maximalIdeal O).map (C : O →+* O[X])).primeCompl]
      at hsa
    obtain ⟨⟨c, hc⟩, hc'⟩ := hsa
    simp only at hc'
    have hcs : c * s ∈ ((maximalIdeal O).map (C : O →+* O[X])).primeCompl := mul_mem hc hs
    have hmem : C y * (c * s) ∈ J.map (C : O →+* O[X]) := by
      have h2 : C y * (c * s) = c * (C y * s) := by ring
      rw [h2, hc']
      exact Ideal.mul_mem_left _ _ ha
    obtain ⟨n, hn⟩ := not_forall.1 (fun hall => hcs (Ideal.mem_map_C_iff.2 hall))
    have h1 := Ideal.mem_map_C_iff.1 hmem n
    rw [Polynomial.coeff_C_mul] at h1
    have hu : IsUnit ((c * s).coeff n) := by
      rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hn
    exact (Ideal.mul_unit_mem_iff_mem J hu).1 h1
  · intro h
    exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ h)

attribute [local instance] Polynomial.algebra

variable {R : Type u} [CommRing R] {r : ℕ} {st : AffineStage R r} {FF : ℤ → Ideal st.algebra}
  {e : Fin r → ℕ} {st' : AffineStage R (r + 1)}

theorem logPhaseOneQs5_tau_mul (hst' : IsLevelSuccessor st FF e st')
    (hhom : ∀ i, IsHomogeneousIdealOf (FF i)) (h0 : FF 0 = ⊤) (j : Fin r) :
    st'.tauElem (Fin.castSucc j) * st'.tauElem (Fin.last r) ^ e j =
      levelBase hst' hhom h0 (st.tauElem j) := by
  rw [levelBase_eq_levelElem_mul hst' hhom h0 _ (e j) (levelSucc_tau_mem hst' j)]
  congr 1
  apply Subtype.ext
  rw [levelSucc_tau_castSucc_coe]
  rfl

theorem logPhaseOneQs5_iso_of_poly {A B : Type u} [CommRing A] [CommRing B]
    (ψ : Polynomial A →+* B) (hψ : Function.Injective ψ) (q' : Ideal B) [q'.IsPrime] (q : Ideal A)
    [q.IsPrime] (hT : ψ Polynomial.X ∉ q') (hsurj : ∀ x : B, ∃ (K : ℕ) (f : Polynomial A), x * ψ Polynomial.X ^ K = ψ f)
    (hcomap : q'.comap ψ = q.map (C : A →+* Polynomial A)) :
    ∃ φ : Localization.AtPrime q' ≃+* Localization.AtPrime ((maximalIdeal
        (Localization.AtPrime q)).map (C : Localization.AtPrime q →+* Polynomial (Localization.AtPrime q))),
      ∀ f : Polynomial A, φ (algebraMap B _ (ψ f)) =
        algebraMap (Polynomial (Localization.AtPrime q)) _
          (f.map (algebraMap A (Localization.AtPrime q))) := by
  let _ : Algebra (Polynomial A) (Localization.AtPrime q') :=
    ((algebraMap B (Localization.AtPrime q')).comp ψ).toAlgebra
  have h1 := isLocalization_atPrime_of_pow_mul ψ hψ q' Polynomial.X hT hsurj
  have h1' : IsLocalization (q.map (C : A →+* Polynomial A)).primeCompl (Localization.AtPrime q') := by
    have he : (q.map (C : A →+* Polynomial A)).primeCompl = (q'.comap ψ).primeCompl := by
      ext x
      rw [Ideal.mem_primeCompl_iff, Ideal.mem_primeCompl_iff, hcomap]
    rw [he]
    exact h1
  have h2 := polynomial_isLocalization_atPrime_map_C q
  let e₀ := IsLocalization.algEquiv (q.map (C : A →+* Polynomial A)).primeCompl
    (Localization.AtPrime q') (Localization.AtPrime ((maximalIdeal (Localization.AtPrime q)).map
      (C : Localization.AtPrime q →+* Polynomial (Localization.AtPrime q))))
  refine ⟨e₀.toRingEquiv, fun f => ?_⟩
  have h3 := e₀.commutes f
  rw [IsScalarTower.algebraMap_apply (Polynomial A) (Polynomial (Localization.AtPrime q))
    (Localization.AtPrime ((maximalIdeal (Localization.AtPrime q)).map
      (C : Localization.AtPrime q →+* Polynomial (Localization.AtPrime q)))),
    Polynomial.algebraMap_def, Polynomial.coe_mapRingHom] at h3
  exact h3

theorem logPhaseOneQs5_exists_iso (hst' : IsLevelSuccessor st FF e st')
    (hhom : ∀ i, IsHomogeneousIdealOf (FF i)) (h0 : FF 0 = ⊤) (q' : Ideal st'.algebra) [q'.IsPrime]
    (hq' : IsHomogeneousIdealOf q') (hT : st'.tauElem (Fin.last r) ∉ q') :
    ∃ φ : Localization.AtPrime q' ≃+* Localization.AtPrime ((maximalIdeal (Localization.AtPrime
        (q'.comap (levelBase hst' hhom h0)))).map
          (C : Localization.AtPrime (q'.comap (levelBase hst' hhom h0)) →+* _)),
      ∀ f : Polynomial st.algebra, φ (algebraMap st'.algebra _ (levelPoly hst' hhom h0 f)) =
        algebraMap (Polynomial (Localization.AtPrime (q'.comap (levelBase hst' hhom h0)))) _
          (f.map (algebraMap st.algebra (Localization.AtPrime (q'.comap (levelBase hst' hhom h0))))) :=
  logPhaseOneQs5_iso_of_poly (levelPoly hst' hhom h0) (levelPoly_injective hst' hhom h0) q' _
    (by rw [levelPoly_X]; exact hT)
    (fun x => by rw [levelPoly_X]; exact levelPoly_exists_mul hst' hhom h0 x)
    (levelPoly_comap_eq hst' hhom h0 hq' hT)

end Qs5Poly

section Qs5Gen

theorem logPhaseOneQs5_prod_pow_mem {A : Type*} [CommRing A] {ι : Type*} [Fintype ι]
    (I : Ideal A) (Y : ι → A) (b : ι → ℕ) (j : ι) (hj : Y j ∈ I) (hb : b j ≠ 0) :
    ∏ i, Y i ^ b i ∈ I := by
  rw [← Finset.mul_prod_erase Finset.univ (fun i => Y i ^ b i) (Finset.mem_univ j)]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hj _ (Nat.pos_of_ne_zero hb))

theorem logPhaseOneQs5_ideal_le_maximalIdeal {O : Type u} [CommRing O] [IsLocalRing O] {ι : Type}
    [Fintype ι] (e : ι → O) (hL : LogLocal p₀ d O e) (hmu : 1 < LI.mu O e)
    (hw : LI.weights O e ≠ 0) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    LI.ideal O e a ≤ maximalIdeal O := by
  obtain ⟨m, k, f, x, Y, u, w, hlift, -⟩ := LI.lift O e hL hmu hw
  obtain ⟨-, hspan, -, hideal, -, -⟩ := hlift
  have hmem : ∀ z ∈ Set.range x ∪ Set.range Y ∪ Set.range u ∪ Set.range e,
      z ∈ maximalIdeal O := fun z hz => by
    rw [← hspan]
    exact Ideal.subset_span hz
  rw [hideal a ha ha1]
  refine sup_le ?_ ?_
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hmem _ (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
  · unfold logMonomialIdeal
    rw [Ideal.span_le]
    rintro _ ⟨b, c, hle, rfl⟩
    have hpos : 0 < ∑ j, (b j : ℝ) * (w j : ℝ) + ∑ j, (c j : ℝ) * (LI.weights O e j : ℝ) :=
      lt_of_lt_of_le ha hle
    rcases lt_or_ge 0 (∑ j, (b j : ℝ) * (w j : ℝ)) with h1 | h1
    · obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℝ))
        (g := fun j => (b j : ℝ) * (w j : ℝ)) (by simpa using h1)
      have hb : b j ≠ 0 := by
        rintro h
        simp [h] at hj
      exact Ideal.mul_mem_right _ _
        (logPhaseOneQs5_prod_pow_mem _ Y b j (hmem _ (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))) hb)
    · have h2 : 0 < ∑ j, (c j : ℝ) * (LI.weights O e j : ℝ) := by linarith
      obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℝ))
        (g := fun j => (c j : ℝ) * (LI.weights O e j : ℝ)) (by simpa using h2)
      have hc : c j ≠ 0 := by
        rintro h
        simp [h] at hj
      exact Ideal.mul_mem_left _ _ (logPhaseOneQs5_prod_pow_mem _ e c j (hL.mem_maximalIdeal j) hc)

theorem logPhaseOneQs5_filtration_le {r : ℕ} (vert : Finset (Fin r)) {A : Type*} [CommRing A]
    (G : ℝ → Ideal A) (T : Fin r → A) (ε : Fin r → ℝ) (Q : Ideal A)
    (hG : ∀ b, 0 < b → b ≤ 1 → G b ≤ Q) (hT : ∀ j ∈ vert, 0 < ε j → T j ∈ Q) {a : ℝ}
    (ha : 0 < a) : logGeneratedFiltration vert G T ε a ≤ Q := by
  unfold logGeneratedFiltration
  refine iSup_le fun m => iSup_le fun b => iSup_le fun γ => iSup_le fun hc => ?_
  obtain ⟨hb, hγ, hle⟩ := hc
  cases m with
  | zero =>
    simp only [Fin.prod_univ_zero, Fin.sum_univ_zero, one_mul, zero_add] at hle ⊢
    have hpos : 0 < ∑ j, (γ j : ℝ) * ε j := lt_of_lt_of_le ha hle
    obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℝ))
      (g := fun j => (γ j : ℝ) * ε j) (by simpa using hpos)
    have hγj : γ j ≠ 0 := by
      rintro h
      simp [h] at hj
    have hεj : 0 < ε j := lt_of_not_ge fun hle0 =>
      absurd hj (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hle0))
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact logPhaseOneQs5_prod_pow_mem Q T γ j (hT j (hγ j hγj) hεj) hγj
  | succ m =>
    rw [Fin.prod_univ_succ]
    exact le_trans Ideal.mul_le_left (le_trans Ideal.mul_le_left (hG _ (hb 0).1 (hb 0).2))

theorem logPhaseOneQs5_castSucc_mem {r : ℕ} (vert : Finset (Fin r)) (j : Fin r) :
    Fin.castSucc j ∈ logNextVert vert ↔ j ∈ vert := by
  constructor
  · intro h
    rcases Finset.mem_union.1 h with h | h
    · obtain ⟨j', hj', hjj⟩ := Finset.mem_map.1 h
      have hj'' : j' = j := Fin.castSucc_injective _ hjj
      exact hj'' ▸ hj'
    · exact absurd (Finset.mem_singleton.1 h) (Fin.castSucc_ne_last j)
  · intro h
    exact Finset.mem_union_left _ (Finset.mem_map.2 ⟨j, h, rfl⟩)

theorem logPhaseOneQs5_last_mem {r : ℕ} (vert : Finset (Fin r)) :
    Fin.last r ∈ logNextVert vert :=
  Finset.mem_union_right _ (Finset.mem_singleton_self _)

end Qs5Gen

section Qs5Transfer

open Polynomial

theorem logPhaseOneQs5_X_isUnit {O : Type u} [CommRing O] [IsLocalRing O] :
    IsUnit (algebraMap O[X] (Localization.AtPrime ((maximalIdeal O).map (C : O →+* O[X]))) Polynomial.X) := by
  refine IsLocalization.map_units (Localization.AtPrime ((maximalIdeal O).map (C : O →+* O[X])))
    (⟨Polynomial.X, fun h => ?_⟩ : ((maximalIdeal O).map (C : O →+* O[X])).primeCompl)
  have h1 := Ideal.mem_map_C_iff.1 h 1
  rw [Polynomial.coeff_X_one] at h1
  exact (maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).2 h1)

theorem logPhaseOneQs5_algebraMap_eq {O : Type u} [CommRing O] [IsLocalRing O] (y : O) :
    algebraMap O (Localization.AtPrime ((maximalIdeal O).map (C : O →+* O[X]))) y =
      algebraMap O[X] (Localization.AtPrime ((maximalIdeal O).map (C : O →+* O[X]))) (C y) := by
  rw [IsScalarTower.algebraMap_apply O O[X], Polynomial.algebraMap_eq]

theorem logPhaseOneQs5_map_eq {O : Type u} [CommRing O] [IsLocalRing O] (J : Ideal O) :
    J.map (algebraMap O (Localization.AtPrime ((maximalIdeal O).map (C : O →+* O[X])))) =
      (J.map (C : O →+* O[X])).map
        (algebraMap O[X] (Localization.AtPrime ((maximalIdeal O).map (C : O →+* O[X])))) := by
  rw [Ideal.map_map]
  congr 1

theorem logPhaseOneQs5_sep_transfer {O O' : Type u} [CommRing O] [IsLocalRing O] [CommRing O']
    [IsLocalRing O'] {S S' : Type} [Fintype S] [Fintype S'] (fam : S → O) (fam' : S' → O')
    (σ : S ≃ S') (k : S → ℕ)
    (φ : O' ≃+* Localization.AtPrime ((maximalIdeal O).map (C : O →+* O[X])))
    (hfam : ∀ s, φ (fam' (σ s)) * algebraMap O[X] _ Polynomial.X ^ k s = algebraMap O[X] _ (C (fam s)))
    (hL : LogLocal p₀ d O fam) :
    LogLocal p₀ d O' fam' ∧ LI.io O' fam' = LI.io O fam ∧
      (∀ s, LI.weights O' fam' (σ s) = LI.weights O fam s) ∧
      (1 < LI.mu O fam → LI.weights O fam ≠ 0 → ∀ a : ℝ, 0 < a → a ≤ 1 →
        ∀ (y : O) (y' : O') (n : ℕ),
          φ y' * algebraMap O[X] _ Polynomial.X ^ n = algebraMap O[X] _ (C y) →
            (y' ∈ LI.ideal O' fam' a ↔ y ∈ LI.ideal O fam a)) := by
  obtain ⟨hLP, hioP, hwP, hidP⟩ := LI.sep O fam hL ((maximalIdeal O).map (C : O →+* O[X])) rfl
  obtain ⟨u, hu⟩ := logPhaseOneQs5_X_isUnit (O := O)
  let c : S → (Localization.AtPrime ((maximalIdeal O).map (C : O →+* O[X])))ˣ := fun s => u⁻¹ ^ k s
  have hg2 : ∀ s, (c s : Localization.AtPrime ((maximalIdeal O).map (C : O →+* O[X]))) *
      algebraMap O _ (fam s) = φ (fam' (σ s)) := by
    intro s
    rw [logPhaseOneQs5_algebraMap_eq, ← hfam s, ← hu]
    simp only [c, Units.val_pow_eq_pow_val]
    rw [mul_comm, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]
  have hLg2 := logPhaseOneQs5_logLocal_unit_mul _ c hLP
  obtain ⟨hU1, hU2, hU3, -, hU5⟩ := LI.unit_mul _ _ c hLP
  have hM := LI.map_ringEquiv _ O' _ φ.symm hLg2
  have hLh := logPhaseOneQs4_logLocal_ringEquiv _ φ.symm hLg2
  have hfeq : (fun s => φ.symm ((c s : Localization.AtPrime ((maximalIdeal O).map
      (C : O →+* O[X]))) * algebraMap O _ (fam s))) = fam' ∘ σ := by
    funext s
    rw [hg2 s, RingEquiv.symm_apply_apply]
    rfl
  rw [hfeq] at hM hLh
  have hL' : LogLocal p₀ d O' fam' :=
    logPhaseOneFinite_logLocal_equiv (fam' ∘ σ) fam' σ.symm (fun i => by simp) hLh
  obtain ⟨hR1, hR2, hR3, -, hR5⟩ := LI.reindex O' fam' σ hL'
  refine ⟨hL', ?_, ?_, ?_⟩
  · show logIoValue (LI.mu O' fam') (LI.val O' fam') = logIoValue (LI.mu O fam) (LI.val O fam)
    rw [← hR1, ← hR2, hM.1, hM.2.1, hU1, hU2]
    exact hioP
  · intro s
    have h1 := congrFun hR5 s
    simp only [Function.comp_apply] at h1
    rw [← h1, hM.2.2.2.2, hU5, hwP]
  · intro hmu hw a ha ha1 y y' n hy
    rw [← hR3 a ha ha1, hM.2.2.1 a ha ha1, hU3 a ha ha1, hidP hmu hw a ha ha1]
    have hun : IsUnit (algebraMap O[X] (Localization.AtPrime ((maximalIdeal O).map
        (C : O →+* O[X]))) Polynomial.X ^ n) := (hu ▸ u.isUnit).pow n
    constructor
    · intro h
      obtain ⟨z, hz, hzy⟩ := (Ideal.mem_map_of_equiv φ.symm y').1 h
      have h2 : φ y' ∈ (LI.ideal O fam a).map (algebraMap O (Localization.AtPrime
          ((maximalIdeal O).map (C : O →+* O[X])))) := by
        rw [← hzy, RingEquiv.apply_symm_apply]
        exact hz
      rw [← Ideal.mul_unit_mem_iff_mem _ hun, hy, logPhaseOneQs5_map_eq] at h2
      exact (logPhaseOneQs5_mem_map_C_iff _ y).1 h2
    · intro h
      refine (Ideal.mem_map_of_equiv φ.symm y').2 ⟨φ y', ?_, RingEquiv.symm_apply_apply φ y'⟩
      rw [← Ideal.mul_unit_mem_iff_mem _ hun, hy, logPhaseOneQs5_map_eq]
      exact (logPhaseOneQs5_mem_map_C_iff _ y).2 h

end Qs5Transfer

section Qs5Point

open Polynomial

variable {R : Type u} [CommRing R] {r : ℕ} {st : AffineStage R r} {FF : ℤ → Ideal st.algebra}
  {e : Fin r → ℕ} {st' : AffineStage R (r + 1)}

theorem logPhaseOneQs5_tau_mem_iff (hst' : IsLevelSuccessor st FF e st')
    (hhom : ∀ i, IsHomogeneousIdealOf (FF i)) (h0 : FF 0 = ⊤) (q' : Ideal st'.algebra) [q'.IsPrime]
    (hT : st'.tauElem (Fin.last r) ∉ q') (j : Fin r) :
    st'.tauElem (Fin.castSucc j) ∈ q' ↔ st.tauElem j ∈ q'.comap (levelBase hst' hhom h0) := by
  rw [Ideal.mem_comap, ← logPhaseOneQs5_tau_mul hst' hhom h0 j]
  constructor
  · intro h
    exact Ideal.mul_mem_right _ _ h
  · intro h
    rcases Ideal.IsPrime.mem_or_mem ‹_› h with h1 | h1
    · exact h1
    · exact absurd (Ideal.IsPrime.mem_of_pow_mem ‹_› _ h1) hT

theorem logPhaseOneQs5_active_iff (hst' : IsLevelSuccessor st FF e st')
    (hhom : ∀ i, IsHomogeneousIdealOf (FF i)) (h0 : FF 0 = ⊤) (vert : Finset (Fin r))
    (q' : Ideal st'.algebra) [q'.IsPrime] (hT : st'.tauElem (Fin.last r) ∉ q') :
    (∃ i ∈ logNextVert vert, st'.tauElem i ∈ q') ↔
      ∃ j ∈ vert, st.tauElem j ∈ q'.comap (levelBase hst' hhom h0) := by
  constructor
  · rintro ⟨i, hi, hiq⟩
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact ⟨j, (logPhaseOneQs5_castSucc_mem vert j).1 hi,
        (logPhaseOneQs5_tau_mem_iff hst' hhom h0 q' hT j).1 hiq⟩
    · exact absurd hiq hT
  · rintro ⟨j, hj, hjq⟩
    exact ⟨Fin.castSucc j, (logPhaseOneQs5_castSucc_mem vert j).2 hj,
      (logPhaseOneQs5_tau_mem_iff hst' hhom h0 q' hT j).2 hjq⟩

set_option maxHeartbeats 4000000 in
theorem logPhaseOneQs5_point_local (hst' : IsLevelSuccessor st FF e st')
    (hhom : ∀ i, IsHomogeneousIdealOf (FF i)) (h0 : FF 0 = ⊤) (vert : Finset (Fin r))
    (q' : Ideal st'.algebra) [q'.IsPrime] (hq' : IsHomogeneousIdealOf q')
    (hT : st'.tauElem (Fin.last r) ∉ q')
    (hL : LogLocal p₀ d (Localization.AtPrime (q'.comap (levelBase hst' hhom h0)))
      (logVerticalFamily st vert (q'.comap (levelBase hst' hhom h0)))) :
    LogLocal p₀ d (Localization.AtPrime q') (logVerticalFamily st' (logNextVert vert) q') ∧
      logIoAt LI st' (logNextVert vert) q' inferInstance =
        logIoAt LI st vert (q'.comap (levelBase hst' hhom h0)) inferInstance ∧
      (1 < LI.mu (Localization.AtPrime (q'.comap (levelBase hst' hhom h0)))
          (logVerticalFamily st vert (q'.comap (levelBase hst' hhom h0))) →
        LI.weights (Localization.AtPrime (q'.comap (levelBase hst' hhom h0)))
          (logVerticalFamily st vert (q'.comap (levelBase hst' hhom h0))) ≠ 0 →
        logEpAt LI st' (logNextVert vert) q' inferInstance =
          Fin.snoc (α := fun _ => ℝ)
            (logEpAt LI st vert (q'.comap (levelBase hst' hhom h0)) inferInstance) 0) := by
  classical
  obtain ⟨φ, hφ⟩ := logPhaseOneQs5_exists_iso hst' hhom h0 q' hq' hT
  have hφX : φ (algebraMap st'.algebra _ (st'.tauElem (Fin.last r))) =
      algebraMap (Polynomial (Localization.AtPrime (q'.comap (levelBase hst' hhom h0)))) _ Polynomial.X := by
    rw [← levelPoly_X hst' hhom h0, hφ, Polynomial.map_X]
  have hφC : ∀ b : st.algebra, φ (algebraMap st'.algebra _ (levelBase hst' hhom h0 b)) =
      algebraMap (Polynomial (Localization.AtPrime (q'.comap (levelBase hst' hhom h0)))) _
        (C (algebraMap st.algebra _ b)) := by
    intro b
    have h1 := hφ (C b)
    rw [Polynomial.map_C] at h1
    exact (congrArg (fun z => φ (algebraMap st'.algebra (Localization.AtPrime q') z))
      (levelPoly_C hst' hhom h0 b)).symm.trans h1
  have hkey : ∀ j : Fin r, φ (algebraMap st'.algebra _ (st'.tauElem (Fin.castSucc j))) *
      algebraMap (Polynomial (Localization.AtPrime (q'.comap (levelBase hst' hhom h0)))) _ Polynomial.X ^ e j =
      algebraMap (Polynomial (Localization.AtPrime (q'.comap (levelBase hst' hhom h0)))) _
        (C (algebraMap st.algebra _ (st.tauElem j))) := by
    intro j
    have h1 := congrArg (fun z => φ (algebraMap st'.algebra (Localization.AtPrime q') z))
      (logPhaseOneQs5_tau_mul hst' hhom h0 j)
    simp only [map_mul, map_pow] at h1
    calc _ = φ (algebraMap st'.algebra _ (st'.tauElem (Fin.castSucc j))) *
          φ (algebraMap st'.algebra _ (st'.tauElem (Fin.last r))) ^ e j :=
          congrArg (fun z => φ (algebraMap st'.algebra (Localization.AtPrime q')
            (st'.tauElem (Fin.castSucc j))) * z ^ e j) hφX.symm
      _ = _ := h1.trans (hφC _)
  have hmemS : ∀ j : Fin r, (Fin.castSucc j ∈ logNextVert vert ∧
      st'.tauElem (Fin.castSucc j) ∈ q') ↔
      (j ∈ vert ∧ st.tauElem j ∈ q'.comap (levelBase hst' hhom h0)) := fun j =>
    and_congr (logPhaseOneQs5_castSucc_mem vert j) (logPhaseOneQs5_tau_mem_iff hst' hhom h0 q' hT j)
  let σf : {j : Fin r // j ∈ vert ∧ st.tauElem j ∈ q'.comap (levelBase hst' hhom h0)} →
      {i : Fin (r + 1) // i ∈ logNextVert vert ∧ st'.tauElem i ∈ q'} :=
    fun s => ⟨Fin.castSucc s.1, (hmemS s.1).2 s.2⟩
  have hσ : Function.Bijective σf := by
    constructor
    · intro a b hab
      exact Subtype.ext (Fin.castSucc_injective _ (congrArg Subtype.val hab))
    · rintro ⟨i, hi⟩
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · exact ⟨⟨j, (hmemS j).1 hi⟩, rfl⟩
      · exact absurd hi.2 hT
  obtain ⟨hL', hio, hw, hid⟩ := logPhaseOneQs5_sep_transfer LI
    (logVerticalFamily st vert (q'.comap (levelBase hst' hhom h0)))
    (logVerticalFamily st' (logNextVert vert) q') (Equiv.ofBijective σf hσ) (fun s => e s.1) φ
    (fun s => hkey s.1) hL
  refine ⟨hL', hio, fun hmu hw0 => ?_⟩
  funext i
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · rw [Fin.snoc_castSucc]
    unfold logEpAt
    by_cases hj : j ∈ vert
    · by_cases hjq : st.tauElem j ∈ q'.comap (levelBase hst' hhom h0)
      · rw [dif_pos ((hmemS j).2 ⟨hj, hjq⟩), dif_pos ⟨hj, hjq⟩]
        exact congrArg (fun x : ℚ => (x : ℝ)) (hw ⟨j, hj, hjq⟩)
      · rw [dif_neg (fun h => hjq ((hmemS j).1 h).2), dif_neg (fun h => hjq h.2),
          if_pos ((logPhaseOneQs5_castSucc_mem vert j).2 hj), if_pos hj]
    · rw [dif_neg (fun h => hj ((logPhaseOneQs5_castSucc_mem vert j).1 h.1)),
        dif_neg (fun h => hj h.1), if_neg (fun h => hj ((logPhaseOneQs5_castSucc_mem vert j).1 h)),
        if_neg hj]
      congr 1
      ext a
      constructor
      · rintro ⟨ha, ha1, hm⟩
        exact ⟨ha, ha1, (hid hmu hw0 a ha ha1 _ _ (e j) (hkey j)).1 hm⟩
      · rintro ⟨ha, ha1, hm⟩
        exact ⟨ha, ha1, (hid hmu hw0 a ha ha1 _ _ (e j) (hkey j)).2 hm⟩
  · rw [Fin.snoc_last]
    unfold logEpAt
    rw [dif_neg (fun h => hT h.2), if_pos (logPhaseOneQs5_last_mem vert)]

end Qs5Point

section Qs5Sigma

variable {R : Type u} [CommRing R] {r : ℕ} {st : AffineStage R r} {vert : Finset (Fin r)}
  {e : Fin r → ℕ} {st' : AffineStage R (r + 1)}

theorem logPhaseOneQs5_not_mem_sigma {io₀ : Lex (ℕᵒᵈ × LogValue)} {ep₀ : Fin r → ℝ} {N : ℕ}
    (h : LogPhaseOneSetting LI st vert io₀)
    (hP0 : ∀ (q : Ideal st.algebra) [q.IsPrime], st.IsPoint q → (∃ j ∈ vert, st.tauElem j ∈ q) →
      1 < LI.mu (Localization.AtPrime q) (logVerticalFamily st vert q) →
      LI.weights (Localization.AtPrime q) (logVerticalFamily st vert q) ≠ 0)
    (hst' : IsLevelSuccessor st (logPhaseOneFiltration LI st vert io₀ ep₀ N) e st')
    (hhom : ∀ i, IsHomogeneousIdealOf (logPhaseOneFiltration LI st vert io₀ ep₀ N i))
    (h0 : logPhaseOneFiltration LI st vert io₀ ep₀ N 0 = ⊤) (hN : 0 < N)
    (hgood : IsLevelSuccessorGood st e st') (q' : Ideal st'.algebra) [q'.IsPrime]
    (hpt : st'.IsPoint q') (hT : st'.tauElem (Fin.last r) ∉ q') :
    q'.comap (levelBase hst' hhom h0) ∉ logPhaseOneSigma LI st vert io₀ ep₀ := by
  intro hqS
  obtain ⟨hqp, hqpt, hact, hio, hep⟩ := id hqS
  have hLL := (h.v12 (q'.comap (levelBase hst' hhom h0)) hqpt hact).1
  have hmu : 1 < LI.mu (Localization.AtPrime (q'.comap (levelBase hst' hhom h0)))
      (logVerticalFamily st vert (q'.comap (levelBase hst' hhom h0))) := by
    have h1 := h.one_lt_mu
    rw [← hio] at h1
    exact h1
  have hw := hP0 (q'.comap (levelBase hst' hhom h0)) hqpt hact hmu
  have hC : ∀ b : ℝ, 0 < b → b ≤ 1 →
      logPhaseOneCentreIdeal LI st vert io₀ ep₀ b ≤ q'.comap (levelBase hst' hhom h0) := by
    intro b hb hb1 x hx
    have h1 := ((logPhaseOne_map_centreIdeal LI st vert io₀ ep₀ h ⟨_, hqS⟩).1
      (q'.comap (levelBase hst' hhom h0)) hqpt b hb hb1).1 hqS
    have h2 : algebraMap st.algebra (Localization.AtPrime (q'.comap (levelBase hst' hhom h0))) x ∈
        LI.ideal (Localization.AtPrime (q'.comap (levelBase hst' hhom h0)))
          (logVerticalFamily st vert (q'.comap (levelBase hst' hhom h0))) b := by
      rw [← h1]
      exact Ideal.mem_map_of_mem _ hx
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ _ x).1
      (logPhaseOneQs5_ideal_le_maximalIdeal LI _ hLL hmu hw hb hb1 h2)
  have hτ : ∀ j ∈ vert, 0 < ep₀ j → st.tauElem j ∈ q'.comap (levelBase hst' hhom h0) := by
    intro j hj hpos
    by_contra hjq
    have h1 : logEpAt LI st vert _ hqp j = 0 := by
      unfold logEpAt
      rw [dif_neg (fun h => hjq h.2), if_pos hj]
    rw [hep] at h1
    linarith
  obtain ⟨i, x, hx, hi, -, hxq⟩ := levelSucc_exists_pos_level hst' hhom hgood q' hpt.2.2
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ i)
  have hle : logPhaseOneFiltration LI st vert io₀ ep₀ N n ≤ q'.comap (levelBase hst' hhom h0) := by
    unfold logPhaseOneFiltration
    refine logPhaseOneQs5_filtration_le vert _ _ _ _ hC hτ ?_
    have h1 : (1 : ℝ) ≤ ((n : ℤ) : ℝ) := by exact_mod_cast hi
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    exact div_pos (by linarith) hNr
  exact hxq ((levelBase_mem_iff_of_tau_notMem hst' hhom h0 hT n x hx).1 (hle hx))

theorem logPhaseOneQs5_affine_point {io₀ : Lex (ℕᵒᵈ × LogValue)} {ep₀ : Fin r → ℝ} {N Nbig : ℕ}
    (h : LogPhaseOneSetting LI st vert io₀) (hdat : LogPhaseOneStepData LI st vert io₀ ep₀ N Nbig e)
    (hP0 : ∀ (q : Ideal st.algebra) [q.IsPrime], st.IsPoint q → (∃ j ∈ vert, st.tauElem j ∈ q) →
      1 < LI.mu (Localization.AtPrime q) (logVerticalFamily st vert q) →
      LI.weights (Localization.AtPrime q) (logVerticalFamily st vert q) ≠ 0)
    (hst' : IsLevelSuccessor st (logPhaseOneFiltration LI st vert io₀ ep₀ N) e st')
    (hgood : IsLevelSuccessorGood st e st') (q' : Ideal st'.algebra) [q'.IsPrime]
    (hpt : st'.IsPoint q') (hact : ∃ i ∈ logNextVert vert, st'.tauElem i ∈ q')
    (hT : st'.tauElem (Fin.last r) ∉ q') :
    ∃ (q : Ideal st.algebra) (hq₁ : q.IsPrime), st.IsPoint q ∧ (∃ i ∈ vert, st.tauElem i ∈ q) ∧
      logIoAt LI st vert q hq₁ = logIoAt LI st' (logNextVert vert) q' inferInstance ∧
      (logIoAt LI st vert q hq₁ = io₀ →
        logEpAt LI st' (logNextVert vert) q' inferInstance =
          Fin.snoc (α := fun _ => ℝ) (logEpAt LI st vert q hq₁) 0 ∧
        logEpAt LI st vert q hq₁ ≠ ep₀) := by
  obtain ⟨hhom, htop, -⟩ := logPhaseOne_filtration_generated LI st vert io₀ ep₀ h hdat
  have h0 := htop 0 le_rfl
  have hqpt := levelBase_comap_isPoint hst' hhom h0 hgood q' hpt
  have hqact := (logPhaseOneQs5_active_iff hst' hhom h0 vert q' hT).1 hact
  obtain ⟨-, hio, hep⟩ := logPhaseOneQs5_point_local LI hst' hhom h0 vert q' hpt.2.1 hT
    (h.v12 _ hqpt hqact).1
  refine ⟨q'.comap (levelBase hst' hhom h0), inferInstance, hqpt, hqact, hio.symm,
    fun hio₀' => ?_⟩
  have hmu' : 1 < LI.mu (Localization.AtPrime (q'.comap (levelBase hst' hhom h0)))
      (logVerticalFamily st vert (q'.comap (levelBase hst' hhom h0))) := by
    have h1 := h.one_lt_mu
    rw [← hio₀'] at h1
    exact h1
  exact ⟨hep hmu' (hP0 _ hqpt hqact hmu'), fun hep₀' =>
    logPhaseOneQs5_not_mem_sigma LI h hP0 hst' hhom h0 hdat.pos_N hgood q' hpt hT
      ⟨inferInstance, hqpt, hqact, hio₀', hep₀'⟩⟩

end Qs5Sigma

section Qs5Scheme

set_option maxHeartbeats 1000000 in
theorem logPhaseOneQs5_point_of_notMem (hX : ExcellentHypotheses d X)
    (hres : ResidueCharacteristicsZeroOrAtLeast p₀ X) (U₀ : X.Opens)
    (hU₀ : ∀ x ∈ U₀, IsRegularLocalRing (X.presheaf.stalk x)) (st : Stage X)
    (vert : Finset (Fin st.r)) (hst : IsLogPhaseOne p₀ d st vert (U₀ : Set X) (goodSetBad U₀))
    (io₀ : Lex (ℕᵒᵈ × LogValue)) (ep₀ : Fin st.r → ℝ)
    (N Nbig : ℕ) (e : Fin st.r → ℕ)
    (hD : ∀ U : X.affineOpens, LogPhaseOneSetting LI (st.affine U) vert io₀ ∧
      LogPhaseOneStepData LI (st.affine U) vert io₀ ep₀ N Nbig e)
    (F : st.Filtration) (hF1 : F.nu = 1) (hFe : F.eps = e) (M j : ℕ) (hM : 1 ≤ M)
    (hlink : ∀ U : X.affineOpens, (F.D U).Link M j hM)
    (hbridge : ∀ U : X.affineOpens, IsLevelSuccessor (st.affine U)
      (logPhaseOneFiltration LI (st.affine U) vert io₀ ep₀ N) e ((F.D U).next M j hM))
    (U : X.affineOpens) (q' : Ideal ((st.next F M j hM).affine U).algebra) (hq : q'.IsPrime)
    (hpt : ((st.next F M j hM).affine U).IsPoint q')
    (hact : ∃ i ∈ logNextVert vert, ((st.next F M j hM).affine U).tauElem i ∈ q')
    (hT : ((st.next F M j hM).affine U).tauElem (Fin.last st.r) ∉ q') :
    ∃ (q : Ideal (st.affine U).algebra) (hq₁ : q.IsPrime), (st.affine U).IsPoint q ∧
      (∃ i ∈ vert, (st.affine U).tauElem i ∈ q) ∧
      logPointIo LI st vert U q hq₁ = logPointIo LI (st.next F M j hM) (logNextVert vert) U q' hq ∧
      (logPointIo LI st vert U q hq₁ = io₀ →
        logPointEp LI (st.next F M j hM) (logNextVert vert) U q' hq =
          Fin.snoc (α := fun _ => ℝ) (logPointEp LI st vert U q hq₁) 0 ∧
        logPointEp LI st vert U q hq₁ ≠ ep₀) := by
  classical
  obtain ⟨hset, hdat⟩ := hD U
  have hnu : (F.D U).nu = 1 := (F.nu_eq U).trans hF1
  have he : (F.D U).eps = e := (F.eps_eq U).trans hFe
  have hgood := (F.D U).levelSuccessorGood_next hnu he hM (hlink U)
  have hsucc := hbridge U
  have hP0 : ∀ (q : Ideal (st.affine U).algebra) [q.IsPrime], (st.affine U).IsPoint q →
      (∃ i ∈ vert, (st.affine U).tauElem i ∈ q) →
      1 < LI.mu (Localization.AtPrime q) (logVerticalFamily (st.affine U) vert q) →
      LI.weights (Localization.AtPrime q) (logVerticalFamily (st.affine U) vert q) ≠ 0 :=
    fun q _ hqpt hqact hqmu =>
      logPhaseOne_weights_ne_zero LI hX hres U₀ hU₀ st vert hst U q hqpt hqact hqmu
  show ∃ (q : Ideal (st.affine U).algebra) (hq₁ : q.IsPrime), (st.affine U).IsPoint q ∧
      (∃ i ∈ vert, (st.affine U).tauElem i ∈ q) ∧
      logIoAt LI (st.affine U) vert q hq₁ =
        logIoAt LI ((st.next F M j hM).affine U) (logNextVert vert) q' hq ∧
      (logIoAt LI (st.affine U) vert q hq₁ = io₀ →
        logEpAt LI ((st.next F M j hM).affine U) (logNextVert vert) q' hq =
          Fin.snoc (α := fun _ => ℝ) (logEpAt LI (st.affine U) vert q hq₁) 0 ∧
        logEpAt LI (st.affine U) vert q hq₁ ≠ ep₀)
  have hA := st.affine_next F M j hM U
  generalize (st.next F M j hM).affine U = A at q' hq hpt hact hT hA ⊢
  subst hA
  exact @logPhaseOneQs5_affine_point _ _ LI _ _ _ _ _ _ _ _ _ _ _ hset hdat hP0 hsucc hgood q' hq
    hpt hact hT

theorem logPhaseOneQs5_io_lt_of_mem (hX : ExcellentHypotheses d X)
    (hres : ResidueCharacteristicsZeroOrAtLeast p₀ X) (U₀ : X.Opens)
    (hU₀ : ∀ x ∈ U₀, IsRegularLocalRing (X.presheaf.stalk x)) (st : Stage X)
    (vert : Finset (Fin st.r)) (hst : IsLogPhaseOne p₀ d st vert (U₀ : Set X) (goodSetBad U₀))
    (io₀ : Lex (ℕᵒᵈ × LogValue)) (ep₀ : Fin st.r → ℝ) (N Nbig : ℕ) (e : Fin st.r → ℕ)
    (hD : ∀ U : X.affineOpens, LogPhaseOneSetting LI (st.affine U) vert io₀ ∧
      LogPhaseOneStepData LI (st.affine U) vert io₀ ep₀ N Nbig e)
    (F : st.Filtration) (hF1 : F.nu = 1) (hFe : F.eps = e) (M j : ℕ) (hM : 1 ≤ M)
    (hlink : ∀ U : X.affineOpens, (F.D U).Link M j hM)
    (hbridge : ∀ U : X.affineOpens, IsLevelSuccessor (st.affine U)
      (logPhaseOneFiltration LI (st.affine U) vert io₀ ep₀ N) e ((F.D U).next M j hM))
    (U : X.affineOpens) (q' : Ideal ((st.next F M j hM).affine U).algebra) (hq : q'.IsPrime)
    (hpt : ((st.next F M j hM).affine U).IsPoint q')
    (hT : ((st.next F M j hM).affine U).tauElem (Fin.last st.r) ∈ q') :
    io₀ < logPointIo LI (st.next F M j hM) (logNextVert vert) U q' hq := by
  obtain ⟨hset, hdat⟩ := hD U
  have hnu : (F.D U).nu = 1 := (F.nu_eq U).trans hF1
  have he : (F.D U).eps = e := (F.eps_eq U).trans hFe
  have hgood := (F.D U).levelSuccessorGood_next hnu he hM (hlink U)
  have hsucc := hbridge U
  have hw : ∀ (q : Ideal (st.affine U).algebra) [q.IsPrime],
      q ∈ logPhaseOneSigma LI (st.affine U) vert io₀ ep₀ →
      LI.weights (Localization.AtPrime q) (logVerticalFamily (st.affine U) vert q) ≠ 0 := by
    intro q _ hqS
    obtain ⟨hqp, hqpt, hqact, hio, -⟩ := hqS
    refine logPhaseOne_weights_ne_zero LI hX hres U₀ hU₀ st vert hst U q hqpt hqact ?_
    have h1 := hset.one_lt_mu
    rw [← hio] at h1
    exact h1
  show io₀ < logIoAt LI ((st.next F M j hM).affine U) (logNextVert vert) q' hq
  have hA := st.affine_next F M j hM U
  generalize (st.next F M j hM).affine U = A at q' hq hpt hT hA ⊢
  subst hA
  exact (logPhaseOneQs4_vertex LI (st.affine U) vert io₀ ep₀ ((F.D U).next M j hM) hset hdat hw
    hsucc hgood q' (hq' := hq) hpt hT).2

end Qs5Scheme

section Qs5Progress

theorem logPhaseOneQs5_progress_of_point (hX : ExcellentHypotheses d X)
    (hres : ResidueCharacteristicsZeroOrAtLeast p₀ X) (U₀ : X.Opens)
    (hU₀ : ∀ x ∈ U₀, IsRegularLocalRing (X.presheaf.stalk x)) (st : Stage X)
    (vert : Finset (Fin st.r)) (hst : IsLogPhaseOne p₀ d st vert (U₀ : Set X) (goodSetBad U₀))
    (io₀ : Lex (ℕᵒᵈ × LogValue)) (hio₀ : IsLeast (logIoSet LI st vert) io₀)
    (hmu : 1 < logIoMu io₀) (ep₀ : Fin st.r → ℝ) (hep₀ : ep₀ ∈ logEpSet LI st vert io₀)
    (F : st.Filtration) (M j : ℕ) (hM : 1 ≤ M)
    (hst' : IsLogPhaseOne p₀ d (st.next F M j hM) (logNextVert vert) (U₀ : Set X) (goodSetBad U₀))
    (hkey : ∀ (U : X.affineOpens) (q' : Ideal ((st.next F M j hM).affine U).algebra)
      (hq : q'.IsPrime), ((st.next F M j hM).affine U).IsPoint q' →
      (∃ i ∈ logNextVert vert, ((st.next F M j hM).affine U).tauElem i ∈ q') →
      io₀ < logPointIo LI (st.next F M j hM) (logNextVert vert) U q' hq ∨
      ∃ (q : Ideal (st.affine U).algebra) (hq₁ : q.IsPrime), (st.affine U).IsPoint q ∧
        (∃ i ∈ vert, (st.affine U).tauElem i ∈ q) ∧
        logPointIo LI st vert U q hq₁ = logPointIo LI (st.next F M j hM) (logNextVert vert) U q' hq ∧
        (logPointIo LI st vert U q hq₁ = io₀ →
          logPointEp LI (st.next F M j hM) (logNextVert vert) U q' hq =
            Fin.snoc (α := fun _ => ℝ) (logPointEp LI st vert U q hq₁) 0 ∧
          logPointEp LI st vert U q hq₁ ≠ ep₀)) :
    LogPhaseOneProgress LI (st.next F M j hM) (logNextVert vert) st vert ∨
      ∀ v ∈ logIoSet LI (st.next F M j hM) (logNextVert vert), logIoMu v = 1 := by
  classical
  obtain ⟨-, hepfin⟩ := logPhaseOne_finite LI hX hres U₀ hU₀ st vert hst
  obtain ⟨hfin', -⟩ := logPhaseOne_finite LI hX hres U₀ hU₀ _ _ hst'
  by_cases hne' : (logIoSet LI (st.next F M j hM) (logNextVert vert)).Nonempty
  swap
  · exact Or.inr fun v hv => absurd ⟨v, hv⟩ hne'
  left
  have hne'' : hfin'.toFinset.Nonempty := ⟨_, hfin'.mem_toFinset.2 hne'.some_mem⟩
  have hv' : IsLeast (logIoSet LI (st.next F M j hM) (logNextVert vert))
      (hfin'.toFinset.min' hne'') :=
    ⟨hfin'.mem_toFinset.1 (Finset.min'_mem _ _),
      fun x hx => Finset.min'_le _ _ (hfin'.mem_toFinset.2 hx)⟩
  refine ⟨io₀, _, hio₀, hv', ?_⟩
  obtain ⟨U, q', hq, hpt, hact, hv'eq⟩ := hv'.1
  rcases hkey U q' hq hpt hact with hlt | ⟨q, hq₁, hqpt, hqact, hio, -⟩
  · left
    rw [← hv'eq]
    exact hlt
  · have hge : io₀ ≤ hfin'.toFinset.min' hne'' := by
      rw [← hv'eq, ← hio]
      exact hio₀.2 ⟨U, q, hq₁, hqpt, hqact, rfl⟩
    rcases lt_or_eq_of_le hge with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      have hsub : logEpSet LI (st.next F M j hM) (logNextVert vert) (hfin'.toFinset.min' hne'') ⊆
          (fun ε : Fin st.r → ℝ => (Fin.snoc (α := fun _ => ℝ) ε 0 : Fin (st.r + 1) → ℝ)) ''
            (logEpSet LI st vert io₀ \ {ep₀}) := by
        rintro ε' ⟨U', q'', hq'', hpt'', hact'', hio'', rfl⟩
        rcases hkey U' q'' hq'' hpt'' hact'' with hlt₂ | ⟨q₂, hq₂, hqpt₂, hqact₂, hio₂, hep₂⟩
        · exfalso
          rw [hio'', ← heq] at hlt₂
          exact lt_irrefl _ hlt₂
        · have hio₂' : logPointIo LI st vert U' q₂ hq₂ = io₀ := by rw [hio₂, hio'', ← heq]
          obtain ⟨hep₂a, hep₂b⟩ := hep₂ hio₂'
          exact ⟨_, ⟨⟨U', q₂, hq₂, hqpt₂, hqact₂, hio₂', rfl⟩, hep₂b⟩, hep₂a.symm⟩
      have hfinE := hepfin io₀ hmu
      have hfinD : (logEpSet LI st vert io₀ \ {ep₀}).Finite := hfinE.subset Set.sdiff_subset
      calc (logEpSet LI (st.next F M j hM) (logNextVert vert) (hfin'.toFinset.min' hne'')).ncard
          ≤ ((fun ε : Fin st.r → ℝ => (Fin.snoc (α := fun _ => ℝ) ε 0 : Fin (st.r + 1) → ℝ)) ''
              (logEpSet LI st vert io₀ \ {ep₀})).ncard := Set.ncard_le_ncard hsub (hfinD.image _)
        _ ≤ (logEpSet LI st vert io₀ \ {ep₀}).ncard := Set.ncard_image_le hfinD
        _ < (logEpSet LI st vert io₀).ncard := Set.ncard_sdiff_singleton_lt_of_mem hep₀ hfinE

end Qs5Progress

section Qs4Final

theorem logPhaseOneQs4_height_comap_C_le {A : Type*} [CommRing A]
    (P : Ideal (Polynomial A)) [P.IsPrime] :
    (P.comap (Polynomial.C : A →+* Polynomial A)).height ≤ P.height := by
  have : (P.comap (Polynomial.C : A →+* Polynomial A)).IsPrime := Ideal.comap_isPrime _ _
  let p : PrimeSpectrum A := ⟨P.comap (Polynomial.C : A →+* Polynomial A), inferInstance⟩
  let p' : PrimeSpectrum (Polynomial A) := ⟨P, inferInstance⟩
  have e1 : (P.comap (Polynomial.C : A →+* Polynomial A)).height = Order.height p :=
    PrimeSpectrum.height_eq_orderHeight p
  have e2 : P.height = Order.height p' := PrimeSpectrum.height_eq_orderHeight p'
  rw [e1, e2]
  refine Order.height_le fun l hl => ?_
  have : P.LiesOver l.last.asIdeal := ⟨by rw [hl, Ideal.under_def, Polynomial.algebraMap_eq]⟩
  obtain ⟨L, hlen, hlast, -⟩ := Ideal.exists_ltSeries_of_hasGoingDown l P
  have h := Order.length_le_height_last (p := L)
  rw [hlast, hlen] at h
  exact h

theorem logPhaseOneQs4_poly_regular {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {e : ℕ} (t : Fin e → A) (ht : Ideal.span (Set.range t) = maximalIdeal A)
    (hdim : ((e : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim A) :
    IsRegularLocalRing
        (Localization.AtPrime ((maximalIdeal A).map (Polynomial.C : A →+* Polynomial A))) ∧
      ∀ a : Fin e →
          Localization.AtPrime ((maximalIdeal A).map (Polynomial.C : A →+* Polynomial A)),
        ∑ i, a i * algebraMap (Polynomial A) _ (Polynomial.C (t i)) ∈ maximalIdeal _ ^ 2 →
          ∀ i, a i ∈ maximalIdeal _ := by
  set P := (maximalIdeal A).map (Polynomial.C : A →+* Polynomial A) with hP
  have hB : IsNoetherianRing (Localization.AtPrime P) :=
    IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  have hcomap : P.comap (Polynomial.C : A →+* Polynomial A) = maximalIdeal A := by
    apply le_antisymm
    · intro y hy
      rw [Ideal.mem_comap, hP, Ideal.mem_map_C_iff] at hy
      simpa using hy 0
    · intro y hy
      exact Ideal.mem_comap.2 (Ideal.mem_map_of_mem _ hy)
  have hspan : Ideal.span (Set.range fun i =>
      algebraMap (Polynomial A) (Localization.AtPrime P) (Polynomial.C (t i))) =
        maximalIdeal (Localization.AtPrime P) := by
    have h1 : Ideal.map (algebraMap (Polynomial A) (Localization.AtPrime P)) P =
        Ideal.map ((algebraMap (Polynomial A) (Localization.AtPrime P)).comp Polynomial.C)
          (maximalIdeal A) := by
      rw [← Ideal.map_map]
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P (Localization.AtPrime P), h1]
    have h3 : Ideal.span (Set.range fun i =>
        (algebraMap (Polynomial A) (Localization.AtPrime P)) (Polynomial.C (t i))) =
        Ideal.map ((algebraMap (Polynomial A) (Localization.AtPrime P)).comp Polynomial.C)
          (Ideal.span (Set.range t)) := by
      rw [Ideal.map_span, ← Set.range_comp]
      rfl
    rw [h3, ht]
  have hdimB : ((e : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime P) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P)]
    refine hdim.trans ?_
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← hcomap]
    exact WithBot.coe_le_coe.2 (logPhaseOneQs4_height_comap_C_le P)
  exact regularLocalCriteria_of_span_eq _ hspan hdimB

theorem logPhaseOneQs4_poly_indep {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {e r : ℕ} (t : Fin e → A) (ht : Ideal.span (Set.range t) = maximalIdeal A)
    (hdim : ((e : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim A) (p : Fin r → Prop) (τ : Fin r → A)
    (ι : ∀ j, p j → Fin e) (hι : ∀ j hj, t (ι j hj) = τ j)
    (hinj : ∀ j₁ j₂ (h₁ : p j₁) (h₂ : p j₂), ι j₁ h₁ = ι j₂ h₂ → j₁ = j₂)
    (c : Fin r →
      Localization.AtPrime ((maximalIdeal A).map (Polynomial.C : A →+* Polynomial A)))
    (hc : ∑ j ∈ Finset.univ.filter p,
        c j * algebraMap (Polynomial A) _ (Polynomial.C (τ j)) ∈ maximalIdeal _ ^ 2) :
    ∀ j, p j → c j ∈ maximalIdeal _ := by
  intro j hj
  have hepos : 0 < e := Fin.pos (ι j hj)
  let g : Fin r → Fin e := fun j' => if hj' : p j' then ι j' hj' else ⟨0, hepos⟩
  have hg : ∀ j' (hj' : p j'), g j' = ι j' hj' := fun j' hj' => dif_pos hj'
  let b : Fin e → Localization.AtPrime ((maximalIdeal A).map (Polynomial.C : A →+* Polynomial A)) :=
    fun k => ∑ j' ∈ (Finset.univ.filter p).filter (fun j' => g j' = k), c j'
  have hsum : ∑ k, b k * algebraMap (Polynomial A) _ (Polynomial.C (t k)) =
      ∑ j' ∈ Finset.univ.filter p, c j' * algebraMap (Polynomial A) _ (Polynomial.C (τ j')) := by
    have h1 : ∀ k, b k * algebraMap (Polynomial A) _ (Polynomial.C (t k)) =
        ∑ j' ∈ (Finset.univ.filter p).filter (fun j' => g j' = k),
          c j' * algebraMap (Polynomial A) _ (Polynomial.C (τ j')) := by
      intro k
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j' hj' => ?_
      obtain ⟨hj'1, hj'2⟩ := Finset.mem_filter.1 hj'
      have hp := (Finset.mem_filter.1 hj'1).2
      rw [← hj'2, hg j' hp, hι]
    simp only [h1]
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  have hind := (logPhaseOneQs4_poly_regular t ht hdim).2 b (by rw [hsum]; exact hc) (g j)
  have hb : b (g j) = c j := by
    refine Finset.sum_eq_single j (fun j' hj' hne => ?_) (fun hn => ?_)
    · exfalso
      obtain ⟨hj'1, hj'2⟩ := Finset.mem_filter.1 hj'
      have hp := (Finset.mem_filter.1 hj'1).2
      rw [hg j' hp, hg j hj] at hj'2
      exact hne (hinj _ _ hp hj hj'2)
    · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩,
        (rfl : g j = g j)⟩) hn
  rw [← hb]
  exact hind

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in

theorem logPhaseOneQs4_s6_of_iso {R : Type u} [CommRing R] {r : ℕ} (st : AffineStage R r)
    [IsNoetherianRing st.algebra] (st' : AffineStage R (r + 1)) (e : Fin r → ℕ)
    (q : Ideal st.algebra) [q.IsPrime] (hq : st.IsPoint q) (q' : Ideal st'.algebra) [q'.IsPrime]
    (hT : st'.tauElem (Fin.last r) ∉ q')
    (φ : Localization.AtPrime q' ≃+* Localization.AtPrime ((maximalIdeal (Localization.AtPrime q)).map
      (Polynomial.C : Localization.AtPrime q →+* Polynomial (Localization.AtPrime q))))
    (hφτ : ∀ j, φ (algebraMap st'.algebra _ (st'.tauElem (Fin.castSucc j))) *
        algebraMap (Polynomial (Localization.AtPrime q)) _ Polynomial.X ^ e j =
      algebraMap (Polynomial (Localization.AtPrime q)) _
        (Polynomial.C (algebraMap st.algebra _ (st.tauElem j))))
    (hiff : ∀ j, st'.tauElem (Fin.castSucc j) ∈ q' ↔ st.tauElem j ∈ q)
    (h6 : logS6At st q) : logS6At st' q' := by
  obtain ⟨hreg, hind⟩ := h6
  have hNO : IsNoetherianRing (Localization.AtPrime q) :=
    IsLocalization.isNoetherianRing q.primeCompl _ inferInstance
  obtain ⟨eN, t, dd, ι, -, hspan, hdimq, hι, hinj⟩ :=
    PhaseTwoLocal.exists_homogeneous_regular_system st q hq.2.1 hreg hind
  have hdim' : ((eN : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime q) := hdimq.ge
  obtain ⟨hregB, -⟩ := logPhaseOneQs4_poly_regular
    (fun i => algebraMap st.algebra (Localization.AtPrime q) (t i)) hspan hdim'
  refine ⟨IsRegularLocalRing.of_ringEquiv (R := Localization.AtPrime ((maximalIdeal (Localization.AtPrime q)).map
      (Polynomial.C : Localization.AtPrime q →+* Polynomial (Localization.AtPrime q)))) φ.symm, ?_⟩
  intro a ha i hi
  obtain ⟨j, rfl⟩ : ∃ j, i = Fin.castSucc j := by
    rcases Fin.eq_castSucc_or_eq_last i with h | h
    · exact h
    · subst h
      exact absurd hi hT
  have hτj : st.tauElem j ∈ q := (hiff j).1 hi
  have hXnot : (Polynomial.X : Polynomial (Localization.AtPrime q)) ∈
      ((maximalIdeal (Localization.AtPrime q)).map
        (Polynomial.C : Localization.AtPrime q →+* Polynomial (Localization.AtPrime q))).primeCompl := by
    intro hX
    have hX' : (Polynomial.X : Polynomial (Localization.AtPrime q)) ∈
        (maximalIdeal (Localization.AtPrime q)).map
          (Polynomial.C : Localization.AtPrime q →+* Polynomial (Localization.AtPrime q)) := hX
    rw [Ideal.mem_map_C_iff] at hX'
    have := hX' 1
    rw [Polynomial.coeff_X_one] at this
    exact (maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).2 this)
  have hXu : IsUnit (algebraMap (Polynomial (Localization.AtPrime q)) (Localization.AtPrime ((maximalIdeal (Localization.AtPrime q)).map
      (Polynomial.C : Localization.AtPrime q →+* Polynomial (Localization.AtPrime q))))
      Polynomial.X) := IsLocalization.map_units _ ⟨_, hXnot⟩
  have hφτ' : ∀ j', φ (algebraMap st'.algebra _ (st'.tauElem (Fin.castSucc j'))) =
      algebraMap (Polynomial (Localization.AtPrime q)) _
        (Polynomial.C (algebraMap st.algebra _ (st.tauElem j'))) * (↑(hXu.unit⁻¹) ^ e j') := by
    intro j'
    have h := hφτ j'
    calc φ (algebraMap st'.algebra _ (st'.tauElem (Fin.castSucc j')))
        = φ (algebraMap st'.algebra _ (st'.tauElem (Fin.castSucc j'))) *
            (algebraMap (Polynomial (Localization.AtPrime q)) _ Polynomial.X * ↑(hXu.unit⁻¹)) ^ e j' := by
          rw [hXu.mul_val_inv, one_pow, mul_one]
      _ = (φ (algebraMap st'.algebra _ (st'.tauElem (Fin.castSucc j'))) *
            algebraMap (Polynomial (Localization.AtPrime q)) _ Polynomial.X ^ e j') *
              ↑(hXu.unit⁻¹) ^ e j' := by ring
      _ = _ := by rw [h]
  have hmaxB : ∀ x, x ∈ maximalIdeal (Localization.AtPrime q') → φ x ∈ maximalIdeal _ := by
    intro x hx
    rw [mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
    exact fun hu => hx ((isUnit_map_iff φ _).1 hu)
  have hmax2 : ∀ x, x ∈ maximalIdeal (Localization.AtPrime q') ^ 2 → φ x ∈ maximalIdeal _ ^ 2 := by
    intro x hx
    have h1 := Ideal.mem_map_of_mem φ.toRingHom hx
    rw [Ideal.map_pow] at h1
    refine Ideal.pow_right_mono ?_ 2 h1
    rw [Ideal.map_le_iff_le_comap]
    exact fun y hy => hmaxB y hy
  set c : Fin r → Localization.AtPrime ((maximalIdeal (Localization.AtPrime q)).map
      (Polynomial.C : Localization.AtPrime q →+* Polynomial (Localization.AtPrime q))) := fun j' =>
    φ (a (Fin.castSucc j')) * (↑(hXu.unit⁻¹) ^ e j') with hc
  have hre : ∑ i ∈ Finset.univ.filter (fun i => st'.tauElem i ∈ q'),
      φ (a i * algebraMap st'.algebra (Localization.AtPrime q') (st'.tauElem i)) =
      ∑ j' ∈ Finset.univ.filter (fun j' => st.tauElem j' ∈ q),
        c j' * algebraMap (Polynomial (Localization.AtPrime q)) _
          (Polynomial.C (algebraMap st.algebra _ (st.tauElem j'))) := by
    rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc, if_neg hT, add_zero]
    refine Finset.sum_congr rfl fun j' _ => ?_
    by_cases hj' : st.tauElem j' ∈ q
    · rw [if_pos ((hiff j').2 hj'), if_pos hj', map_mul, hφτ', hc]
      ring
    · rw [if_neg (fun h => hj' ((hiff j').1 h)), if_neg hj']
  have hmem := hmax2 _ ha
  have hs : φ (∑ i ∈ Finset.univ.filter (fun i => st'.tauElem i ∈ q'),
      a i * algebraMap st'.algebra (Localization.AtPrime q') (st'.tauElem i)) =
      ∑ i ∈ Finset.univ.filter (fun i => st'.tauElem i ∈ q'),
        φ (a i * algebraMap st'.algebra (Localization.AtPrime q') (st'.tauElem i)) :=
    map_sum φ.toRingHom _ _
  rw [hs, hre] at hmem
  have hcj := logPhaseOneQs4_poly_indep (fun i => algebraMap st.algebra (Localization.AtPrime q) (t i))
    hspan hdim' (fun j' => st.tauElem j' ∈ q)
    (fun j' => algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j')) ι
    (fun j' hj' => by simp only [hι]) hinj c hmem j hτj
  have hφa : φ (a (Fin.castSucc j)) ∈ maximalIdeal _ := by
    have h1 : φ (a (Fin.castSucc j)) = c j * algebraMap (Polynomial (Localization.AtPrime q)) _
        Polynomial.X ^ e j := by
      rw [hc, mul_assoc, ← mul_pow, hXu.val_inv_mul, one_pow, mul_one]
    rw [h1]
    exact Ideal.mul_mem_right _ _ hcj
  rw [mem_maximalIdeal, mem_nonunits_iff] at hφa ⊢
  exact fun hu => hφa ((isUnit_map_iff φ _).2 hu)

section Qs4Triv

variable {R : Type u} [CommRing R] {r : ℕ}
  (st : AffineStage R r) (vert : Finset (Fin r)) (io₀ : Lex (ℕᵒᵈ × LogValue)) (ep₀ : Fin r → ℝ)

theorem logPhaseOneQs4_filtration_trivial (h : LogPhaseOneSetting LI st vert io₀) {N Nbig : ℕ}
    {e : Fin r → ℕ} (hD : LogPhaseOneStepData LI st vert io₀ ep₀ N Nbig e) (Z : Set (Ideal R))
    (hS4 : st.S4 Z) (hZ : ∀ x ∈ Z, ∀ y : Ideal R, y.IsPrime → y ≤ x → y ∈ Z)
    (hreg : ∀ x ∈ Z, ∃ _ : x.IsPrime, IsRegularLocalRing (Localization.AtPrime x)) :
    ∀ x ∈ Z, ∀ i : ℤ, ∃ s : R, s ∉ x ∧
      algebraMap R st.algebra s ∈ logPhaseOneFiltration LI st vert io₀ ep₀ N i := by
  intro x hx i
  have hxp := (hreg x hx).1
  have hnle : ¬ (logPhaseOneCentreIdeal LI st vert io₀ ep₀ 1).comap (algebraMap R st.algebra) ≤ x := by
    by_cases hne : (logPhaseOneSigma LI st vert io₀ ep₀).Nonempty
    · exact (logPhaseOne_map_centreIdeal LI st vert io₀ ep₀ h hne).2.1 Z hS4 hZ hreg 1 one_pos le_rfl
        x hx
    · have hempty : logPhaseOneSigma LI st vert io₀ ep₀ = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
      have hC : logPhaseOneCentreIdeal LI st vert io₀ ep₀ 1 = ⊤ := by
        refine eq_top_iff.2 fun y _ => ?_
        unfold logPhaseOneCentreIdeal
        rw [Submodule.mem_iInf]
        intro n
        rw [Submodule.mem_iInf]
        intro hn
        exfalso
        unfold logPhaseOneSigmaIdeal at hn
        rw [hempty, sInf_empty] at hn
        exact hn.1.1.ne_top (top_le_iff.1 hn.1.2)
      rw [hC, Ideal.comap_top]
      exact fun hle => hxp.ne_top (top_le_iff.1 hle)
  obtain ⟨s, hs, hsx⟩ := SetLike.not_le_iff_exists.1 hnle
  rw [Ideal.mem_comap] at hs
  refine ⟨s ^ i.toNat, fun hmem => hsx (hxp.mem_of_pow_mem _ hmem), ?_⟩
  unfold logPhaseOneFiltration logGeneratedFiltration
  have hlev : (∀ _t : Fin i.toNat, 0 < (1 : ℝ) ∧ (1 : ℝ) ≤ 1) ∧
      (∀ j, (0 : Fin r → ℕ) j ≠ 0 → j ∈ vert) ∧
      ((i : ℝ) / N) ≤ ∑ _t : Fin i.toNat, (1 : ℝ) + ∑ j, ((0 : Fin r → ℕ) j : ℝ) * ep₀ j := by
    refine ⟨fun _ => ⟨one_pos, le_rfl⟩, fun j hj => absurd rfl hj, ?_⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Pi.zero_apply, Nat.cast_zero, zero_mul, Finset.sum_const_zero, mul_zero, add_zero]
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast hD.pos_N
    rcases le_or_gt i 0 with hi | hi
    · have : (i : ℝ) ≤ 0 := by exact_mod_cast hi
      exact (div_nonpos_of_nonpos_of_nonneg this (by linarith)).trans (Nat.cast_nonneg _)
    · have h1 : ((i.toNat : ℕ) : ℝ) = i := by exact_mod_cast Int.toNat_of_nonneg hi.le
      rw [h1]
      exact div_le_self (show (0 : ℝ) ≤ i by exact_mod_cast hi.le) hN
  have hone : algebraMap R st.algebra (s ^ i.toNat) ∈
      (∏ _t : Fin i.toNat, logPhaseOneCentreIdeal LI st vert io₀ ep₀ 1) *
        Ideal.span {∏ j, st.tauElem j ^ (0 : Fin r → ℕ) j} := by
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, Ideal.span_singleton_one,
      Ideal.mul_top]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_pow]
    exact Ideal.pow_mem_pow hs _
  exact Ideal.mem_iSup_of_mem i.toNat (Ideal.mem_iSup_of_mem (fun _ => (1 : ℝ))
    (Ideal.mem_iSup_of_mem 0 (Ideal.mem_iSup_of_mem hlev hone)))

end Qs4Triv

section Qs4Scheme

theorem logPhaseOneQs4_primesIn_le (U₀ : X.Opens) (U : X.affineOpens) :
    ∀ x ∈ primesIn (U₀ : Set X) U, ∀ y : Ideal Γ(X, U), y.IsPrime → y ≤ x →
      y ∈ primesIn (U₀ : Set X) U := by
  rintro _ ⟨y₀, hy₀, rfl⟩ y hy hle
  let P : PrimeSpectrum Γ(X, U) := ⟨y, hy⟩
  let z : U.1 := U.2.isoSpec.inv P
  have hz : U.2.primeIdealOf z = P := Scheme.inv_hom_apply U.2.isoSpec P
  have hspec : P ⤳ U.2.primeIdealOf y₀ := (PrimeSpectrum.le_iff_specializes _ _).1 hle
  have hzy : z ⤳ y₀ := by
    have h1 := hspec.map (U.2.isoSpec.inv.continuous)
    rwa [show U.2.isoSpec.inv (U.2.primeIdealOf y₀) = y₀ from
      Scheme.hom_inv_apply U.2.isoSpec y₀] at h1
  refine ⟨z, (hzy.map continuous_subtype_val).mem_open U₀.isOpen hy₀, ?_⟩
  rw [hz]

theorem logPhaseOneQs4_primesIn_regular (U₀ : X.Opens)
    (hU₀ : ∀ x ∈ U₀, IsRegularLocalRing (X.presheaf.stalk x)) (U : X.affineOpens) :
    ∀ x ∈ primesIn (U₀ : Set X) U, ∃ _ : x.IsPrime, IsRegularLocalRing (Localization.AtPrime x) := by
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨(U.2.primeIdealOf y).isPrime, ?_⟩
  have hreg := hU₀ (y : X) hy
  have := U.2.isLocalization_stalk y
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv (U.2.primeIdealOf y).asIdeal.primeCompl
      (X.presheaf.stalk (y : X)) (Localization.AtPrime (U.2.primeIdealOf y).asIdeal)).toRingEquiv

end Qs4Scheme

section Qs4S6

variable {R : Type u} [CommRing R] {r : ℕ} {st : AffineStage R r} {FF : ℤ → Ideal st.algebra}
  {e : Fin r → ℕ} {st' : AffineStage R (r + 1)}

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in

theorem logPhaseOneQs4_s6_successor [IsNoetherianRing st.algebra]
    (hst' : IsLevelSuccessor st FF e st') (hhom : ∀ i, IsHomogeneousIdealOf (FF i)) (h0 : FF 0 = ⊤)
    (hgood : IsLevelSuccessorGood st e st') (q' : Ideal st'.algebra) [q'.IsPrime]
    (hq' : st'.IsPoint q') (hT : st'.tauElem (Fin.last r) ∉ q')
    (h6 : haveI := (levelBase_comap_isPoint hst' hhom h0 hgood q' hq').1
      logS6At st (q'.comap (levelBase hst' hhom h0))) :
    logS6At st' q' := by
  have hqpt := levelBase_comap_isPoint hst' hhom h0 hgood q' hq'
  have : (q'.comap (levelBase hst' hhom h0)).IsPrime := hqpt.1
  obtain ⟨φ, hφ⟩ := logPhaseOneQs5_exists_iso hst' hhom h0 q' hq'.2.1 hT
  refine logPhaseOneQs4_s6_of_iso st st' e _ hqpt q' hT φ (fun i0 => ?_)
    (fun i0 => logPhaseOneQs5_tau_mem_iff hst' hhom h0 q' hT i0) h6
  have hφX : φ (algebraMap st'.algebra _ (st'.tauElem (Fin.last r))) =
      algebraMap (Polynomial (Localization.AtPrime (q'.comap (levelBase hst' hhom h0)))) _
        Polynomial.X := by
    rw [← levelPoly_X hst' hhom h0, hφ, Polynomial.map_X]
  have hφC : ∀ b : st.algebra, φ (algebraMap st'.algebra _ (levelBase hst' hhom h0 b)) =
      algebraMap (Polynomial (Localization.AtPrime (q'.comap (levelBase hst' hhom h0)))) _
        (Polynomial.C (algebraMap st.algebra _ b)) := by
    intro b
    have h1 := hφ (Polynomial.C b)
    rw [Polynomial.map_C] at h1
    exact (congrArg (fun z => φ (algebraMap st'.algebra (Localization.AtPrime q') z))
      (levelPoly_C hst' hhom h0 b)).symm.trans h1
  have h1 := congrArg (fun z => φ (algebraMap st'.algebra (Localization.AtPrime q') z))
    (logPhaseOneQs5_tau_mul hst' hhom h0 i0)
  simp only [map_mul, map_pow] at h1
  calc _ = φ (algebraMap st'.algebra _ (st'.tauElem (Fin.castSucc i0))) *
        φ (algebraMap st'.algebra _ (st'.tauElem (Fin.last r))) ^ e i0 :=
        congrArg (fun z => φ (algebraMap st'.algebra (Localization.AtPrime q')
          (st'.tauElem (Fin.castSucc i0))) * z ^ e i0) hφX.symm
    _ = _ := h1.trans (hφC _)

end Qs4S6
end Qs4Final

theorem logPhaseOne_next_isLogPhaseOne (hX : ExcellentHypotheses d X)
    (hres : ResidueCharacteristicsZeroOrAtLeast p₀ X) (U₀ : X.Opens)
    (hU₀ : ∀ x ∈ U₀, IsRegularLocalRing (X.presheaf.stalk x)) (st : Stage X)
    (vert : Finset (Fin st.r)) (hst : IsLogPhaseOne p₀ d st vert (U₀ : Set X) (goodSetBad U₀))
    (io₀ : Lex (ℕᵒᵈ × LogValue)) (hio₀ : IsLeast (logIoSet LI st vert) io₀)
    (hmu : 1 < logIoMu io₀) (ep₀ : Fin st.r → ℝ) (hep₀ : ep₀ ∈ logEpSet LI st vert io₀)
    (N Nbig : ℕ) (e : Fin st.r → ℕ)
    (hD : ∀ U : X.affineOpens, LogPhaseOneSetting LI (st.affine U) vert io₀ ∧
      LogPhaseOneStepData LI (st.affine U) vert io₀ ep₀ N Nbig e)
    (F : st.Filtration) (hF1 : F.nu = 1) (hFe : F.eps = e)
    (hFF : ∀ U : X.affineOpens, (F.D U).FF = logPhaseOneFiltration LI (st.affine U) vert io₀ ep₀ N)
    (M j : ℕ) (hM : 1 ≤ M) (hj : 1 ≤ j) (hlink : ∀ U : X.affineOpens, (F.D U).Link M j hM) :
    IsLogPhaseOne p₀ d (st.next F M j hM) (logNextVert vert) (U₀ : Set X) (goodSetBad U₀) := by
  intro U
  have hl := hlink U
  obtain ⟨h1, h2, h3, h4, h5, h12, hV3, h7⟩ := hst U
  obtain ⟨hset, hdat⟩ := hD U
  have hnu : (F.D U).nu = 1 := (F.nu_eq U).trans hF1
  have he : (F.D U).eps = e := (F.eps_eq U).trans hFe
  have hRn : IsNoetherianRing Γ(X, U) :=
    Excellent.isNoetherianRing_affineOpen_of_excellent hX.2.2.1 U
  have hAn : IsNoetherianRing (st.affine U).algebra := by
    have : Algebra.FiniteType Γ(X, U) (st.affine U).algebra := (Subalgebra.fg_iff_finiteType _).1 h1
    exact Algebra.FiniteType.isNoetherianRing Γ(X, U) (st.affine U).algebra
  have hst' : IsLevelSuccessor (st.affine U) (logPhaseOneFiltration LI (st.affine U) vert io₀ ep₀ N) e
      ((F.D U).next M j hM) :=
    logPhaseOneQs4_isLevelSuccessor (st.affine U) (F.D U) (hFF U) hnu he M j hM
  have hgood : IsLevelSuccessorGood (st.affine U) e ((F.D U).next M j hM) :=
    (F.D U).levelSuccessorGood_next hnu he hM hl
  obtain ⟨hhom, hFFtop, -⟩ :=
    logPhaseOne_filtration_generated LI (st.affine U) vert io₀ ep₀ hset hdat
  have h0 : logPhaseOneFiltration LI (st.affine U) vert io₀ ep₀ N 0 = ⊤ := hFFtop 0 le_rfl
  have hS1' := (F.D U).next_S1 h1 M j hM
  have hS2' := (F.D U).next_S2 hM hl
  have hS3' := (F.D U).next_S3 h3 hM hl
  have hdim' : ∀ (q' : Ideal ((F.D U).next M j hM).algebra) [q'.IsPrime],
      ((F.D U).next M j hM).IsPoint q' → ringKrullDim (Localization.AtPrime q') ≤ (d : WithBot ℕ∞) :=
    fun q' _ hq' => (Excellent.AffineStage.ringKrullDim_localization_le _ hS1' hS2' hS3' q' hq').trans
      ((ringKrullDim_affineOpen_le U).trans hX.2.2.2)
  have hw : ∀ (q : Ideal (st.affine U).algebra) [q.IsPrime],
      q ∈ logPhaseOneSigma LI (st.affine U) vert io₀ ep₀ →
        LI.weights (Localization.AtPrime q) (logVerticalFamily (st.affine U) vert q) ≠ 0 := by
    intro q _ hq
    obtain ⟨_, hpt, hact, hio, -⟩ := hq
    refine logPhaseOne_weights_ne_zero LI hX hres U₀ hU₀ st vert hst U q hpt hact ?_
    have := hmu
    rw [← hio] at this
    exact this
  have hV12' : logV12 p₀ d ((F.D U).next M j hM) (logNextVert vert) := by
    intro q' hq'p hq' hact
    refine ⟨?_, hdim' q' hq'⟩
    by_cases hT : ((F.D U).next M j hM).tauElem (Fin.last st.r) ∈ q'
    · exact (logPhaseOneQs4_vertex LI (st.affine U) vert io₀ ep₀ _ hset hdat hw hst' hgood q' hq'
        hT).1
    · have hqpt := levelBase_comap_isPoint hst' hhom h0 hgood q' hq'
      have : (q'.comap (levelBase hst' hhom h0)).IsPrime := hqpt.1
      have hact' := (logPhaseOneQs5_active_iff hst' hhom h0 vert q' hT).1 hact
      exact (logPhaseOneQs5_point_local LI hst' hhom h0 vert q' hq'.2.1 hT
        (h12 _ hqpt hact').1).1
  have hV3' : logV3 ((F.D U).next M j hM) (logNextVert vert) := by
    intro q' hq'p hq' hnact
    have hT : ((F.D U).next M j hM).tauElem (Fin.last st.r) ∉ q' :=
      hnact _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    have hqpt := levelBase_comap_isPoint hst' hhom h0 hgood q' hq'
    have : (q'.comap (levelBase hst' hhom h0)).IsPrime := hqpt.1
    have hnact' : ∀ i0 ∈ vert, (st.affine U).tauElem i0 ∉ q'.comap (levelBase hst' hhom h0) := by
      intro i0 hi0 hi0q
      exact hnact _ ((logPhaseOneQs5_castSucc_mem vert i0).2 hi0)
        ((logPhaseOneQs5_tau_mem_iff hst' hhom h0 q' hT i0).2 hi0q)
    exact logPhaseOneQs4_s6_successor hst' hhom h0 hgood q' hq' hT (hV3 _ hqpt hnact')
  have hS4' : ((F.D U).next M j hM).S4 (primesIn (U₀ : Set X) U) := by
    refine (F.D U).next_S4 _ ?_ h4 ?_ M j hM
    · rintro x ⟨y, -, rfl⟩
      exact (U.2.primeIdealOf y).isPrime
    · intro x hx i
      rw [hFF U]
      exact logPhaseOneQs4_filtration_trivial LI (st.affine U) vert io₀ ep₀ hset hdat _ h4
        (logPhaseOneQs4_primesIn_le U₀ U) (logPhaseOneQs4_primesIn_regular U₀ hU₀ U) x hx i
  have hS5' : ((F.D U).next M j hM).S5 :=
    logPhaseOneQs4_successor_S5 LI (st.affine U) vert io₀ ep₀ hset hdat _ hst' hgood
  have hS7' := (F.D U).next_S7 _ h7 hM hl
  rw [Stage.affine_next]
  exact ⟨hS1', hS2', hS3', hS4', hS5', hV12', hV3', hS7'⟩

theorem logPhaseOne_next_progress (hX : ExcellentHypotheses d X)
    (hres : ResidueCharacteristicsZeroOrAtLeast p₀ X) (U₀ : X.Opens)
    (hU₀ : ∀ x ∈ U₀, IsRegularLocalRing (X.presheaf.stalk x)) (st : Stage X)
    (vert : Finset (Fin st.r)) (hst : IsLogPhaseOne p₀ d st vert (U₀ : Set X) (goodSetBad U₀))
    (io₀ : Lex (ℕᵒᵈ × LogValue)) (hio₀ : IsLeast (logIoSet LI st vert) io₀)
    (hmu : 1 < logIoMu io₀) (ep₀ : Fin st.r → ℝ) (hep₀ : ep₀ ∈ logEpSet LI st vert io₀)
    (N Nbig : ℕ) (e : Fin st.r → ℕ)
    (hD : ∀ U : X.affineOpens, LogPhaseOneSetting LI (st.affine U) vert io₀ ∧
      LogPhaseOneStepData LI (st.affine U) vert io₀ ep₀ N Nbig e)
    (F : st.Filtration) (hF1 : F.nu = 1) (hFe : F.eps = e)
    (hFF : ∀ U : X.affineOpens, (F.D U).FF = logPhaseOneFiltration LI (st.affine U) vert io₀ ep₀ N)
    (M j : ℕ) (hM : 1 ≤ M) (hj : 1 ≤ j) (hlink : ∀ U : X.affineOpens, (F.D U).Link M j hM) :
    LogPhaseOneProgress LI (st.next F M j hM) (logNextVert vert) st vert ∨
      ∀ v ∈ logIoSet LI (st.next F M j hM) (logNextVert vert), logIoMu v = 1 := by
  classical
  have hst' := logPhaseOne_next_isLogPhaseOne LI hX hres U₀ hU₀ st vert hst io₀ hio₀ hmu ep₀ hep₀
    N Nbig e hD F hF1 hFe hFF M j hM hj hlink
  have hbridge : ∀ U : X.affineOpens, IsLevelSuccessor (st.affine U)
      (logPhaseOneFiltration LI (st.affine U) vert io₀ ep₀ N) e ((F.D U).next M j hM) :=
    fun U => logPhaseOneQs4_isLevelSuccessor (st.affine U) (F.D U) (hFF U)
      ((F.nu_eq U).trans hF1) ((F.eps_eq U).trans hFe) M j hM
  refine logPhaseOneQs5_progress_of_point LI hX hres U₀ hU₀ st vert hst io₀ hio₀ hmu ep₀ hep₀ F M j
    hM hst' ?_
  intro U q' hq hpt hact
  by_cases hT : ((st.next F M j hM).affine U).tauElem (Fin.last st.r) ∈ q'
  · exact Or.inl (logPhaseOneQs5_io_lt_of_mem LI hX hres U₀ hU₀ st vert hst io₀ ep₀ N Nbig e hD F
      hF1 hFe M j hM hlink hbridge U q' hq hpt hT)
  · exact Or.inr (logPhaseOneQs5_point_of_notMem LI hX hres U₀ hU₀ st vert hst io₀ ep₀ N Nbig e hD
      F hF1 hFe M j hM hlink hbridge U q' hq hpt hact hT)

theorem logPhaseOne_step (hX : ExcellentHypotheses d X)
    (hres : ResidueCharacteristicsZeroOrAtLeast p₀ X) (U₀ : X.Opens)
    (hU₀ : ∀ x ∈ U₀, IsRegularLocalRing (X.presheaf.stalk x)) (st : Stage X)
    (vert : Finset (Fin st.r)) (hst : IsLogPhaseOne p₀ d st vert (U₀ : Set X) (goodSetBad U₀))
    (hmu : ∃ v ∈ logIoSet LI st vert, 1 < logIoMu v) :
    ∃ (st' : Stage X) (vert' : Finset (Fin st'.r)),
      IsLogPhaseOne p₀ d st' vert' (U₀ : Set X) (goodSetBad U₀) ∧
        (LogPhaseOneProgress LI st' vert' st vert ∨ ∀ v ∈ logIoSet LI st' vert', logIoMu v = 1) := by
  classical
  obtain ⟨hfin, -⟩ := logPhaseOne_finite LI hX hres U₀ hU₀ st vert hst
  obtain ⟨v, hv, hv1⟩ := hmu
  have hne : hfin.toFinset.Nonempty := ⟨v, hfin.mem_toFinset.2 hv⟩
  set io₀ := hfin.toFinset.min' hne with hio₀def
  have hio₀ : IsLeast (logIoSet LI st vert) io₀ :=
    ⟨hfin.mem_toFinset.1 (Finset.min'_mem _ hne),
      fun x hx => Finset.min'_le _ _ (hfin.mem_toFinset.2 hx)⟩
  have hmu₀ : 1 < logIoMu io₀ := by
    have hle : toLex (ofLex io₀) ≤ toLex (ofLex v) := hio₀.2 hv
    refine lt_of_lt_of_le hv1 ?_
    rcases (Prod.Lex.le_iff).1 hle with h1 | ⟨h1, -⟩
    · exact OrderDual.ofDual_le_ofDual.2 h1.le
    · have h2 := congrArg OrderDual.ofDual h1
      simp only [ofLex_toLex] at h2
      exact h2.symm.le
  obtain ⟨U, q, hq, hpt, hact, hqio⟩ := hio₀.1
  have hep₀ : logPointEp LI st vert U q hq ∈ logEpSet LI st vert io₀ :=
    ⟨U, q, hq, hpt, hact, hqio, rfl⟩
  obtain ⟨N, Nbig, e, hD⟩ :=
    logPhaseOne_exists_stepData LI hX hres U₀ hU₀ st vert hst io₀ hio₀ hmu₀ _ hep₀
  obtain ⟨F, hF1, hFe, hFF⟩ := logPhaseOne_exists_filtration LI hX st vert io₀ _ N Nbig e hD
  have : CompactSpace X := hX.1
  obtain ⟨M, j, hM, hj, hlink⟩ := st.exists_link F fun U => ⟨(hst U).1, (hst U).2.1⟩
  exact ⟨st.next F M j hM, logNextVert vert,
    logPhaseOne_next_isLogPhaseOne LI hX hres U₀ hU₀ st vert hst io₀ hio₀ hmu₀ _ hep₀ N Nbig e hD
      F hF1 hFe hFF M j hM hj hlink,
    logPhaseOne_next_progress LI hX hres U₀ hU₀ st vert hst io₀ hio₀ hmu₀ _ hep₀ N Nbig e hD
      F hF1 hFe hFF M j hM hj hlink⟩

end Scheme

end LargeCharacteristic.Mixed

end

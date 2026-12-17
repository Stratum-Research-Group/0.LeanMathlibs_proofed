import Foliation.AllRanks.Global.Stages.PresentationsAndZigzags
import Foliation.AllRanks.Resolution.InvariantChartTheoremsAnyUniverse
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
namespace Foliation.AllRanks.Resolution.DerivationDatum end Foliation.AllRanks.Resolution.DerivationDatum

noncomputable section

universe v

namespace Foliation.AllRanks.Global.Stages

open Resolution

def invWord (w : List ℚ) : List (WithTop ℚ) := w.map ((↑) : ℚ → WithTop ℚ) ++ [⊤]

theorem invWord_inj {a b : List ℚ} (h : invWord a = invWord b) : a = b := by
  unfold invWord at h
  have h1 := List.append_inj_left' h rfl
  exact (List.map_injective_iff.mpr WithTop.coe_injective) h1

theorem invariantLexLt_trans_of_invWord {a b c : List ℚ} (h1 : InvariantLexLt a b) (h2 : InvariantLexLt b c) : InvariantLexLt a c :=
  lt_trans (α := List (WithTop ℚ)) h1 h2

theorem invariantLexLt_irrefl_of_invWord (a : List ℚ) : ¬ InvariantLexLt a a := lt_irrefl (α := List (WithTop ℚ)) _

theorem invariantLexLt_trichotomous (a b : List ℚ) : InvariantLexLt a b ∨ a = b ∨ InvariantLexLt b a := by
  rcases lt_trichotomy (invWord a) (invWord b) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (invWord_inj h))
  · exact Or.inr (Or.inr h)

section glue
variable {M : Type*} [CommRing M]

def colonOfElement (K : Ideal M) (y : M) : Ideal M where
  carrier := {u | u * y ∈ K}
  add_mem' := fun {a b} ha hb => by
    show (a + b) * y ∈ K
    rw [add_mul]; exact K.add_mem ha hb
  zero_mem' := by show 0 * y ∈ K; rw [zero_mul]; exact K.zero_mem
  smul_mem' := fun c u hu => by
    show (c • u) * y ∈ K
    rw [smul_eq_mul, mul_assoc]; exact K.mul_mem_left c hu

theorem exists_pow_mul_mem_of_forall_prime_not_mem (K : Ideal M) (h y : M)
    (H : ∀ P : Ideal M, P.IsPrime → h ∉ P → ∃ u ∉ P, u * y ∈ K) : ∃ n : ℕ, h ^ n * y ∈ K := by
  have hr : h ∈ (colonOfElement K y).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro J ⟨hCJ, hJ⟩
    by_contra hh
    obtain ⟨u, hu, huy⟩ := H J hJ hh
    exact hu (hCJ huy)
  obtain ⟨n, hn⟩ := hr
  exact ⟨n, hn⟩

def powerSaturation (h : M) (K : Ideal M) : Ideal M where
  carrier := {f | ∃ n : ℕ, h ^ n * f ∈ K}
  add_mem' := fun {a b} ha hb => by
    obtain ⟨n, hn⟩ := ha
    obtain ⟨m, hm⟩ := hb
    refine ⟨n + m, ?_⟩
    have e : h ^ (n + m) * (a + b) = h ^ m * (h ^ n * a) + h ^ n * (h ^ m * b) := by ring
    rw [e]
    exact K.add_mem (K.mul_mem_left _ hn) (K.mul_mem_left _ hm)
  zero_mem' := ⟨0, by rw [mul_zero]; exact K.zero_mem⟩
  smul_mem' := fun c f hf => by
    obtain ⟨n, hn⟩ := hf
    refine ⟨n, ?_⟩
    rw [smul_eq_mul, mul_left_comm]
    exact K.mul_mem_left c hn

theorem _root_.Foliation.AllRanks.Resolution.DerivationDatum.mk_one_mem_S_of_mem_R (Δ : DerivationDatum M) (q : Ideal M) {r : M} (hr : r ∈ Δ.ideal) : ∀ xs, (r, (1 : ℚ)) ∈ Δ.stageGens q xs
  | [] => ⟨hr, rfl⟩
  | x :: xs => by
    show (r, (1 : ℚ)) ∈ Δ.coeffGens (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) (recipWithTop (Δ.nextInvariant (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) q))
    exact ⟨r, 1, 0, mk_one_mem_S_of_mem_R Δ q hr xs, rfl, by simp, by norm_num⟩

theorem _root_.Foliation.AllRanks.Resolution.DerivationDatum.pow_mem_J_of_mem_R (Δ : DerivationDatum M) (q : Ideal M) (xs : List M) {r : M} (hr : r ∈ Δ.ideal) (e : ℚ) (k : ℕ)
    (hk : e ≤ k) : r ^ k ∈ Δ.terminalRees q xs e := by
  show r ^ k ∈ reesOfGens (Δ.coeffGens (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) (recipWithTop ⊤)) e
  refine Ideal.subset_span ⟨List.replicate k (r, 1), ?_, ?_, ?_⟩
  · intro p hp
    rw [List.eq_of_mem_replicate hp]
    exact ⟨r, 1, 0, DerivationDatum.mk_one_mem_S_of_mem_R Δ q hr xs, rfl, by simp, by norm_num⟩
  · simpa [List.map_replicate, List.sum_replicate] using hk
  · simp [List.map_replicate, List.prod_replicate]

theorem _root_.Foliation.AllRanks.Resolution.DerivationDatum.filtrationTrivialAt_J_of_not_R_le (Δ : DerivationDatum M) (q : Ideal M) (xs : List M) {P : Ideal M} (hP : P.IsPrime)
    (hR : ¬ Δ.ideal ≤ P) : FiltrationTrivialAt P (Δ.terminalRees q xs) := by
  intro e hle
  obtain ⟨r, hr, hrP⟩ := SetLike.not_le_iff_exists.mp hR
  exact hrP (hP.mem_of_pow_mem _ (hle (DerivationDatum.pow_mem_J_of_mem_R Δ q xs hr e _ (Nat.le_ceil e))))

theorem _root_.Foliation.AllRanks.Resolution.DerivationDatum.filtrationNontrivialAt_Jq (Δ : DerivationDatum M) (hD : Δ.IsLieDatum) (P : Ideal M) (hP : P.IsPrime) (hR : Δ.ideal ≤ P) :
    FiltrationNontrivialAt P (Δ.terminalReesAt P) := by
  have hex : ∃ xs, Δ.IsCompleteContactSystem P xs := ⟨_, (AnyUniverse.contactsLeRankAndRunExists Δ P hD hP hR).2.choose_spec.1⟩
  have hJ : Δ.terminalReesAt P = Δ.terminalRees P (Classical.choose hex) := by
    unfold DerivationDatum.terminalReesAt
    rw [dif_pos hex]
  have hrun := Classical.choose_spec hex
  rw [hJ]
  have := (AnyUniverse.nextOrderAndContactExist Δ P hD hP hR _ hrun.1).2.2.1 ⊤ (by simp)
  exact this.mpr (le_of_eq hrun.2.symm)

end glue

theorem reesAlgebrasGlueAtMaxValue : ReesAlgebrasGlueAtMaxValue.{v} := by
  intro M _ Δ hD I v hRI _ hmax
  haveI : IsNoetherianRing M := hD.1
  have h6 := AnyUniverse.invariantUpperSemicontinuous Δ hD
  have hC : IsClosed {P : PrimeSpectrum M | Δ.ideal ≤ P.asIdeal ∧ InvariantLexLe v (Δ.invariantAt P.asIdeal)} := h6.2.1 v
  refine ⟨?_, ?_, ?_⟩
  ·
    obtain ⟨W, hWf, hW⟩ := AnyUniverse.invariantValuesWellOrdered.{v} Δ.rank
    by_cases hne : ∃ w ∈ W, InvariantLexLt v w
    · obtain ⟨w0', hvw0, hmin⟩ := hWf.has_min {w : W | InvariantLexLt v w.1}
        (by obtain ⟨w, hw, hvw⟩ := hne; exact ⟨⟨w, hw⟩, hvw⟩)
      obtain ⟨w0, hw0W⟩ := w0'
      have hvw0 : InvariantLexLt v w0 := hvw0
      have e : {P : PrimeSpectrum M | Δ.ideal ≤ P.asIdeal ∧ InvariantLexLt v (Δ.invariantAt P.asIdeal)} =
          {P : PrimeSpectrum M | Δ.ideal ≤ P.asIdeal ∧ InvariantLexLe w0 (Δ.invariantAt P.asIdeal)} := by
        ext P
        constructor
        · rintro ⟨hR, hlt⟩
          refine ⟨hR, ?_⟩
          have hin : Δ.invariantAt P.asIdeal ∈ W := hW Δ P.asIdeal rfl hD P.isPrime hR
          have hno : ¬ InvariantLexLt (Δ.invariantAt P.asIdeal) w0 := hmin ⟨_, hin⟩ hlt
          rcases invariantLexLt_trichotomous w0 (Δ.invariantAt P.asIdeal) with h | h | h
          · exact Or.inr h
          · exact Or.inl h
          · exact absurd h hno
        · rintro ⟨hR, hle⟩
          refine ⟨hR, ?_⟩
          rcases hle with h | h
          · rw [← h]; exact hvw0
          · exact invariantLexLt_trans_of_invWord hvw0 h
      rw [e]
      exact h6.2.1 w0
    · have e : {P : PrimeSpectrum M | Δ.ideal ≤ P.asIdeal ∧ InvariantLexLt v (Δ.invariantAt P.asIdeal)} = ∅ := by
        ext P
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hR, hlt⟩
        exact hne ⟨_, hW Δ P.asIdeal rfl hD P.isPrime hR, hlt⟩
      rw [e]
      exact isClosed_empty
  ·
    intro P hIP hlt
    rcases hmax P.asIdeal P.isPrime hIP with h | h
    · rw [h] at hlt; exact invariantLexLt_irrefl_of_invWord _ hlt
    · exact invariantLexLt_irrefl_of_invWord _ (invariantLexLt_trans_of_invWord h hlt)
  ·
    let Z : Set (PrimeSpectrum M) := {P | Δ.ideal ≤ P.asIdeal ∧ Δ.invariantAt P.asIdeal = v}
    have hloc : ∀ P : Z, ∃ xs : List M, ∃ h : M, Δ.IsCompleteContactSystem P.1.asIdeal xs ∧ h ∉ P.1.asIdeal ∧
        ∀ P' : Ideal M, P'.IsPrime → Δ.ideal ≤ P' → h ∉ P' →
          InvariantLexLe (Δ.invariantAt P') v ∧ (Δ.invariantAt P' = v → FiltrationEqAt P' (Δ.terminalRees P.1.asIdeal xs) (Δ.terminalReesAt P')) ∧
          (InvariantLexLt (Δ.invariantAt P') v → FiltrationTrivialAt P' (Δ.terminalRees P.1.asIdeal xs)) := by
      rintro ⟨P, hPR, hPv⟩
      obtain ⟨xs, hrun, -⟩ := (AnyUniverse.contactsLeRankAndRunExists Δ P.asIdeal hD P.isPrime hPR).2
      obtain ⟨h, hh, H⟩ := h6.2.2 P.asIdeal P.isPrime hPR xs hrun
      refine ⟨xs, h, hrun, hh, fun P' hP' hR' hh' => ?_⟩
      obtain ⟨a, b, c⟩ := H P' hP' hR' hh'
      rw [hPv] at a b c
      exact ⟨a, fun e => (b e).2.2, c⟩
    choose xs hh hrun hhP hH using hloc
    let K : Z → ℚ → Ideal M := fun i => Δ.terminalRees i.1.asIdeal (xs i)
    have hKR : ∀ j : Z, IsReesFiltration (K j) := fun j =>
      (AnyUniverse.reesClosureIsLeastStable Δ _ hD j.1.isPrime j.2.1 (xs j) (hrun j).1 ⊤ (by simp)).1.1
    have hZc : IsCompact Z := TopologicalSpace.NoetherianSpace.isCompact Z
    obtain ⟨t, ht⟩ := hZc.elim_finite_subcover
      (fun i : Z => ((PrimeSpectrum.basicOpen (hh i) : TopologicalSpace.Opens (PrimeSpectrum M)) : Set (PrimeSpectrum M)))
      (fun i => (PrimeSpectrum.basicOpen (hh i)).isOpen)
      (fun P hP => Set.mem_iUnion.mpr ⟨⟨P, hP⟩, (PrimeSpectrum.mem_basicOpen _ _).mpr (hhP ⟨P, hP⟩)⟩)
    have hLoc : ∀ (i : Z) (P' : Ideal M), P'.IsPrime → hh i ∉ P' →
        (Δ.ideal ≤ P' ∧ Δ.invariantAt P' = v ∧ FiltrationEqAt P' (K i) (Δ.terminalReesAt P')) ∨
        (FiltrationTrivialAt P' (K i) ∧ ¬ (Δ.ideal ≤ P' ∧ Δ.invariantAt P' = v)) := by
      intro i P' hP' hhi
      by_cases hR' : Δ.ideal ≤ P'
      · obtain ⟨a, b, c⟩ := hH i P' hP' hR' hhi
        rcases a with a | a
        · exact Or.inl ⟨hR', a, b a⟩
        · refine Or.inr ⟨c a, fun hz => ?_⟩
          rw [hz.2] at a
          exact invariantLexLt_irrefl_of_invWord v a
      · exact Or.inr ⟨DerivationDatum.filtrationTrivialAt_J_of_not_R_le Δ _ _ hP' hR', fun hz => hR' hz.1⟩
    have hB : ∀ (i j : Z) (e : ℚ), ∀ y ∈ K i e, ∃ n : ℕ, (hh i * hh j) ^ n * y ∈ K j e := by
      intro i j e y hy
      apply exists_pow_mul_mem_of_forall_prime_not_mem
      intro P' hP' hij
      have hi : hh i ∉ P' := fun h => hij (P'.mul_mem_right _ h)
      have hj : hh j ∉ P' := fun h => hij (P'.mul_mem_left _ h)
      rcases hLoc j P' hP' hj with ⟨hR', hv', hEj⟩ | ⟨hTj, -⟩
      · rcases hLoc i P' hP' hi with ⟨-, -, hEi⟩ | ⟨-, hn⟩
        · obtain ⟨u1, hu1, h1⟩ := hEi.1 e y hy
          obtain ⟨u2, hu2, h2⟩ := hEj.2 e _ h1
          refine ⟨u2 * u1, fun h => (hP'.mem_or_mem h).elim hu2 hu1, ?_⟩
          rw [mul_assoc]; exact h2
        · exact absurd ⟨hR', hv'⟩ hn
      · obtain ⟨u, hu, hnot⟩ := SetLike.not_le_iff_exists.mp (hTj e)
        exact ⟨u, hnot, (K j e).mul_mem_right y hu⟩
    let Js : ℚ → Ideal M := fun e => ⨅ j ∈ t, powerSaturation (hh j) (K j e)
    have hmemJs : ∀ e f, f ∈ Js e ↔ ∀ j ∈ t, ∃ n : ℕ, hh j ^ n * f ∈ K j e := by
      intro e f
      simp only [Js, Submodule.mem_iInf]
      rfl
    have hC' : ∀ (i : Z) (e : ℚ), ∀ y ∈ K i e, ∃ N : ℕ, hh i ^ N * y ∈ Js e := by
      intro i e y hy
      choose n hn using fun j => hB i j e y hy
      refine ⟨∑ j ∈ t, n j, (hmemJs e _).mpr fun j hj => ⟨n j, ?_⟩⟩
      have hle : n j ≤ ∑ j ∈ t, n j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
      obtain ⟨d, hd⟩ : ∃ d, ∑ j ∈ t, n j = d + n j := ⟨_, (Nat.sub_add_cancel hle).symm⟩
      rw [hd]
      have e1 : hh j ^ n j * (hh i ^ (d + n j) * y) = hh i ^ d * ((hh i * hh j) ^ n j * y) := by ring
      rw [e1]
      exact (K j e).mul_mem_left _ (hn j)
    have hJsR : IsReesFiltration Js := by
      refine ⟨fun e he => ?_, fun e e' hee' => ?_, fun e f => ?_⟩
      · rw [eq_top_iff]
        intro f _
        rw [hmemJs]
        intro j _
        exact ⟨0, by rw [(hKR j).1 e he]; exact Submodule.mem_top⟩
      · intro f hf
        rw [hmemJs] at hf ⊢
        intro j hj
        obtain ⟨n, hn⟩ := hf j hj
        exact ⟨n, (hKR j).2.1 hee' hn⟩
      · rw [Ideal.mul_le]
        intro a ha b hb
        rw [hmemJs] at ha hb ⊢
        intro j hj
        obtain ⟨n, hn⟩ := ha j hj
        obtain ⟨m, hm⟩ := hb j hj
        refine ⟨n + m, ?_⟩
        have e1 : hh j ^ (n + m) * (a * b) = (hh j ^ n * a) * (hh j ^ m * b) := by ring
        rw [e1]
        exact (hKR j).2.2 e f (Ideal.mul_mem_mul hn hm)
    refine ⟨Js, hJsR, fun P hP hU => ⟨fun hz => ?_, fun hnZ => ?_⟩⟩
    · obtain ⟨hPR, hPv⟩ := hz
      have hPZ : (⟨P, hP⟩ : PrimeSpectrum M) ∈ Z := ⟨hPR, hPv⟩
      obtain ⟨i, hit, hiP⟩ : ∃ i ∈ t, hh i ∉ P := by
        have h1 := ht hPZ
        simp only [Set.mem_iUnion] at h1
        obtain ⟨i, hi, h⟩ := h1
        exact ⟨i, hi, (PrimeSpectrum.mem_basicOpen _ _).mp h⟩
      have hEi : FiltrationEqAt P (K i) (Δ.terminalReesAt P) := by
        rcases hLoc i P hP hiP with ⟨-, -, h⟩ | ⟨-, hn⟩
        · exact h
        · exact absurd ⟨hPR, hPv⟩ hn
      have hpow : ∀ n : ℕ, hh i ^ n ∉ P := fun n h => hiP (hP.mem_of_pow_mem _ h)
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro e f hf
        obtain ⟨n, hn⟩ := (hmemJs e f).mp hf i hit
        obtain ⟨u, hu, h⟩ := hEi.1 e _ hn
        refine ⟨u * hh i ^ n, fun h' => (hP.mem_or_mem h').elim hu (hpow n), ?_⟩
        rw [mul_assoc]; exact h
      · intro e y hy
        obtain ⟨u, hu, h⟩ := hEi.2 e y hy
        obtain ⟨N, hN⟩ := hC' i e _ h
        refine ⟨hh i ^ N * u, fun h' => (hP.mem_or_mem h').elim (hpow N) hu, ?_⟩
        rw [mul_assoc]; exact hN
      · intro e he f hf
        obtain ⟨n, hn⟩ := (hmemJs e f).mp hf i hit
        obtain ⟨u, hu, h⟩ := hEi.1 e _ hn
        have hnt := DerivationDatum.filtrationNontrivialAt_Jq Δ hD P hP hPR e he h
        rcases hP.mem_or_mem hnt with h1 | h1
        · exact absurd h1 hu
        · rcases hP.mem_or_mem h1 with h2 | h2
          · exact absurd h2 (hpow n)
          · exact h2
    · intro e hle
      have hPC : (⟨P, hP⟩ : PrimeSpectrum M) ∉
          {Q : PrimeSpectrum M | Δ.ideal ≤ Q.asIdeal ∧ InvariantLexLe v (Δ.invariantAt Q.asIdeal)} := by
        rintro ⟨h1, h2 | h2⟩
        · exact hnZ ⟨h1, h2.symm⟩
        · exact hU ⟨h1, h2⟩
      rw [← hC.closure_eq, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
        PrimeSpectrum.mem_zeroLocus] at hPC
      obtain ⟨g, hgI, hgP⟩ := Set.not_subset.mp hPC
      have hgC : ∀ Q : PrimeSpectrum M, Δ.ideal ≤ Q.asIdeal → InvariantLexLe v (Δ.invariantAt Q.asIdeal) → g ∈ Q.asIdeal :=
        fun Q h1 h2 => (PrimeSpectrum.mem_vanishingIdeal _ _).mp hgI Q ⟨h1, h2⟩
      have hj : ∀ j : Z, ∃ n : ℕ, (hh j * g) ^ n * 1 ∈ K j e := by
        intro j
        apply exists_pow_mul_mem_of_forall_prime_not_mem
        intro P' hP' hjg
        have hj' : hh j ∉ P' := fun h => hjg (P'.mul_mem_right _ h)
        have hg' : g ∉ P' := fun h => hjg (P'.mul_mem_left _ h)
        rcases hLoc j P' hP' hj' with ⟨hR', hv', -⟩ | ⟨hT, -⟩
        · exact absurd (hgC ⟨P', hP'⟩ hR' (Or.inl hv'.symm)) hg'
        · obtain ⟨u, hu, hnot⟩ := SetLike.not_le_iff_exists.mp (hT e)
          exact ⟨u, hnot, by rw [mul_one]; exact hu⟩
      choose n hn using hj
      have hmem : g ^ (∑ j ∈ t, n j) ∈ Js e := by
        refine (hmemJs e _).mpr fun j hj => ⟨n j, ?_⟩
        have hle' : n j ≤ ∑ j ∈ t, n j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
        obtain ⟨d, hd⟩ : ∃ d, ∑ j ∈ t, n j = d + n j := ⟨_, (Nat.sub_add_cancel hle').symm⟩
        rw [hd]
        have e1 : hh j ^ n j * g ^ (d + n j) = g ^ d * ((hh j * g) ^ n j * 1) := by ring
        rw [e1]
        exact (K j e).mul_mem_left _ (hn j)
      exact hgP (hP.mem_of_pow_mem _ (hle hmem))

end Foliation.AllRanks.Global.Stages

end

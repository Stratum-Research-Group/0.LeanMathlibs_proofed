import LargeCharacteristic.EquivariantExcellent.Steps

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped ENNReal

namespace LargeCharacteristic.EquivariantExcellent

variable {k : Type u} [Field k] {d : ℕ} {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
  {U₀ : Set X} {II : X.IdealSheafData} [Fact (Excellent.ExcellentFiniteTypeStable k)]

theorem phaseOne_reaches_end_stable (I : Excellent.ExcStageInvariant k d)
    (hX : ExcellentHypotheses d X) (h : StageHypotheses U₀ II) (st : Stage X)
    (hst : st.IsPhaseOne U₀ II) (hs : Equivariant.IsStableStage f II st) :
    ∃ st' : Stage X, st'.IsPhaseOne U₀ II ∧ (∀ v ∈ Excellent.Stage.ioSet I f st', ioMu v = 1) ∧
      Equivariant.IsStableStage f II st' := by
  classical
  by_contra hcon0
  have hcon : ∀ s : Stage X, s.IsPhaseOne U₀ II → Equivariant.IsStableStage f II s →
      ∃ v ∈ Excellent.Stage.ioSet I f s, ioMu v ≠ 1 := by
    intro s hs hss
    by_contra hv
    push Not at hv
    exact hcon0 ⟨s, hs, hv, hss⟩
  have hmu1 : ∀ s : Stage X, s.IsPhaseOne U₀ II → ∀ v ∈ Excellent.Stage.ioSet I f s,
      1 ≤ ioMu v := by
    rintro s hs v ⟨U, q, hq, hpt, rfl⟩
    have hE := (Excellent.eftLocal_of_isPoint f hX s (Or.inl hs) U q hpt).1
    let _ : Algebra k Γ(X, U) := (baseRingHom f U).toAlgebra
    have _ := hq
    exact I.one_le_mu (Localization.AtPrime q) hE
  have hnext : ∀ s : {s : Stage X // s.IsPhaseOne U₀ II ∧ Equivariant.IsStableStage f II s},
      ∃ s' : {s : Stage X // s.IsPhaseOne U₀ II ∧ Equivariant.IsStableStage f II s},
        Excellent.PhaseOneProgress I f s'.1 s.1 := by
    rintro ⟨s, hs, hss⟩
    obtain ⟨v, hv, hv1⟩ := hcon s hs hss
    obtain ⟨s', hs', hprog, hss'⟩ := phaseOne_step_stable f I hX h s hs hss
      ⟨v, hv, lt_of_le_of_ne (hmu1 s hs v hv) (Ne.symm hv1)⟩
    exact ⟨⟨s', hs', hss'⟩, hprog⟩
  choose F hF using hnext
  let seq : ℕ → {s : Stage X // s.IsPhaseOne U₀ II ∧ Equivariant.IsStableStage f II s} :=
    fun n => F^[n] ⟨st, hst, hs⟩
  have hstep : ∀ n, Excellent.PhaseOneProgress I f (seq (n + 1)).1 (seq n).1 := fun n => by
    simp only [seq, Function.iterate_succ_apply']
    exact hF _
  have hleast : ∀ n, ∃ v, IsLeast (Excellent.Stage.ioSet I f (seq n).1) v := fun n => by
    obtain ⟨v, _, hv, _⟩ := hstep n
    exact ⟨v, hv⟩
  choose v hv using hleast
  have hprog : ∀ n, v n < v (n + 1) ∨ (v n = v (n + 1) ∧
      (Excellent.Stage.epSet I f (seq (n + 1)).1 (v (n + 1))).ncard <
        (Excellent.Stage.epSet I f (seq n).1 (v n)).ncard) := by
    intro n
    obtain ⟨a, b, ha, hb, hab⟩ := hstep n
    rw [ha.unique (hv n), hb.unique (hv (n + 1))] at hab
    exact hab
  have hmono : Monotone v := monotone_nat_of_le_succ fun n => by
    rcases hprog n with h1 | ⟨h1, -⟩
    · exact h1.le
    · exact h1.le
  have hmuanti : Antitone fun n => ioMu (v n) := fun a b hab => by
    have hle : toLex (ofLex (v a)) ≤ toLex (ofLex (v b)) := hmono hab
    rcases (Prod.Lex.le_iff).1 hle with h1 | ⟨h1, -⟩
    · exact OrderDual.ofDual_le_ofDual.2 h1.le
    · exact (congrArg OrderDual.ofDual h1).symm.le
  obtain ⟨_, ⟨N, rfl⟩, hmin⟩ := WellFounded.has_min wellFounded_lt
    (Set.range fun n => ioMu (v n)) ⟨_, 0, rfl⟩
  have hmuN : ∀ n, N ≤ n → ioMu (v n) = ioMu (v N) := fun n hn =>
    le_antisymm (hmuanti hn) (not_lt.1 (hmin _ ⟨n, rfl⟩))
  let s : ℕ → ℝ≥0∞ := fun n => (ofLex (v (N + n))).2
  have hfst : ∀ n, (ofLex (v (N + n))).1 = (ofLex (v N)).1 := fun n => by
    have := hmuN (N + n) (Nat.le_add_right N n)
    exact congrArg OrderDual.toDual this
  have hs_mono : Monotone s := fun a b hab => by
    have hle : toLex (ofLex (v (N + a))) ≤ toLex (ofLex (v (N + b))) :=
      hmono (Nat.add_le_add_left hab N)
    rcases (Prod.Lex.le_iff).1 hle with h1 | ⟨-, h1⟩
    · simp only [ofLex_toLex] at h1
      rw [hfst a, hfst b] at h1
      exact absurd h1 (lt_irrefl _)
    · exact h1
  have hs_real : ∀ n, ∃ (O : Type u) (_ : CommRing O) (_ : Algebra k O),
      Excellent.ExcLocal k d O ∧ I.mu O ≤ ioMu (v N) ∧ I.inv O = s n := by
    intro n
    obtain ⟨U, q, hq, hpt, heq⟩ := (hv (N + n)).1
    have hE := (Excellent.eftLocal_of_isPoint f hX (seq (N + n)).1
      (Or.inl (seq (N + n)).2.1) U q hpt).1
    let _ : Algebra k Γ(X, U) := (baseRingHom f U).toAlgebra
    have _ := hq
    refine ⟨Localization.AtPrime q, inferInstance, inferInstance, hE, ?_, ?_⟩
    · have h1 : ioMu (v (N + n)) = I.mu (Localization.AtPrime q) := by
        rw [← heq]
        rfl
      rw [← h1, hmuN (N + n) (Nat.le_add_right N n)]
    · show I.inv (Localization.AtPrime q) = (ofLex (v (N + n))).2
      rw [← heq]
      rfl
  obtain ⟨N₂, hN₂⟩ := I.acc (ioMu (v N)) s hs_real hs_mono
  have hconst : ∀ n, N + N₂ ≤ n → v n = v (n + 1) := by
    intro n hn
    have e1 : ∀ m, N + N₂ ≤ m → ofLex (v m) = ofLex (v (N + N₂)) := by
      intro m hm
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right N N₂) hm)
      have hc : N₂ ≤ c := by omega
      refine Prod.ext ?_ ?_
      · rw [hfst c, hfst N₂]
      · exact (hN₂ c hc).trans (hN₂ N₂ le_rfl).symm
    have := (e1 n hn).trans (e1 (n + 1) (by omega)).symm
    exact congrArg toLex this
  let c : ℕ → ℕ := fun n => (Excellent.Stage.epSet I f (seq n).1 (v n)).ncard
  have hdec : ∀ n, N + N₂ ≤ n → c (n + 1) < c n := by
    intro n hn
    rcases hprog n with h1 | ⟨-, h1⟩
    · exact absurd (hconst n hn) (ne_of_lt h1)
    · exact h1
  have hbound : ∀ j, c (N + N₂ + j) + j ≤ c (N + N₂) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := hdec (N + N₂ + j) (Nat.le_add_right _ _)
      have e : N + N₂ + (j + 1) = N + N₂ + j + 1 := by omega
      rw [e]
      omega
  have := hbound (c (N + N₂) + 1)
  omega

theorem phaseTwo_reaches_last_stable (hX : ExcellentHypotheses d X) (h : StageHypotheses U₀ II)
    (st : Stage X) (hst : st.IsPhaseTwo U₀ II) (hs : Equivariant.IsStableStage f II st) :
    ∃ st' : Stage X, st'.IsLast U₀ II ∧ Equivariant.IsStableStage f II st' := by
  classical
  let μ : Stage X → Lex (ℕ × ℕ) := fun s =>
    toLex (sSup s.indexSet, (s.groupsOfIndex (sSup s.indexSet)).ncard)
  suffices H : ∀ n : Lex (ℕ × ℕ), ∀ s : Stage X, μ s = n → s.IsPhaseTwo U₀ II →
      Equivariant.IsStableStage f II s →
        ∃ st' : Stage X, st'.IsLast U₀ II ∧ Equivariant.IsStableStage f II st' from
    H _ st rfl hst hs
  intro n
  induction n using WellFoundedLT.induction with
  | _ n ih =>
    intro s hs hs2 hss
    by_cases hfree : ∀ U : X.affineOpens, (s.affine U).IsFree
    · exact ⟨s, ⟨hs2, hfree⟩, hss⟩
    · obtain ⟨s', hs'2, ⟨m, m', hm, hm', hlt⟩, hss'⟩ :=
        phaseTwo_step_stable f hX h s hs2 hss hfree
      refine ih (μ s') ?_ s' rfl hs'2 hss'
      rw [← hs]
      have e1 : sSup s.indexSet = m := hm.csSup_eq
      have e2 : sSup s'.indexSet = m' := hm'.csSup_eq
      simp only [μ, e1, e2, Prod.Lex.toLex_lt_toLex]
      rcases hlt with hlt | ⟨rfl, hlt⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨rfl, hlt⟩

theorem exists_lastStage_stable (I : Excellent.ExcStageInvariant k d)
    (hX : ExcellentHypotheses d X) (h : StageHypotheses U₀ II) :
    ∃ st : Stage X, st.IsLast U₀ II ∧ Equivariant.IsStableStage f II st := by
  obtain ⟨st₁, -, h₁, s₁⟩ := exists_firstStage_stable f hX h
  obtain ⟨st₂, h₂, hmu, s₂⟩ := phaseOne_reaches_end_stable f I hX h st₁ h₁ s₁
  exact phaseTwo_reaches_last_stable f hX h st₂
    (Excellent.isPhaseTwo_of_forall_ioMu_eq_one f I hX h st₂ h₂ hmu) s₂

end LargeCharacteristic.EquivariantExcellent

end

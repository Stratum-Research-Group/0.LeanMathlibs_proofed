import LargeCharacteristic.Mixed.LogStage.PhaseOneStep

noncomputable section

universe u

open scoped Classical

open AlgebraicGeometry CategoryTheory Topology IsLocalRing

namespace LargeCharacteristic.Mixed

variable {p₀ d : ℕ} (LI : LogStageInvariant.{u} p₀ d) {X : Scheme.{u}}

theorem logPhaseOne_reaches_end (hX : ExcellentHypotheses d X)
    (hres : ResidueCharacteristicsZeroOrAtLeast p₀ X) (U₀ : X.Opens)
    (hU₀ : ∀ x ∈ U₀, IsRegularLocalRing (X.presheaf.stalk x)) (st : Stage X)
    (vert : Finset (Fin st.r)) (hst : IsLogPhaseOne p₀ d st vert (U₀ : Set X) (goodSetBad U₀)) :
    ∃ (st' : Stage X) (vert' : Finset (Fin st'.r)),
      IsLogPhaseOne p₀ d st' vert' (U₀ : Set X) (goodSetBad U₀) ∧
        ∀ v ∈ logIoSet LI st' vert', logIoMu v = 1 := by
  by_contra hcon
  push Not at hcon
  have hval : ∀ (s : Stage X) (vs : Finset (Fin s.r)),
      IsLogPhaseOne p₀ d s vs (U₀ : Set X) (goodSetBad U₀) → ∀ v ∈ logIoSet LI s vs,
        1 ≤ logIoMu v ∧ ∃ (O : Type u) (_ : CommRing O) (_ : IsLocalRing O) (ι : Type)
          (_ : Fintype ι) (e : ι → O), LogLocal p₀ d O e ∧ LI.mu O e = logIoMu v ∧
            LI.val O e = (ofLex v).2 := by
    rintro s vs hs v ⟨U, q, hq, hpt, hact, rfl⟩
    have hLL := ((hs U).2.2.2.2.2.1 q hpt hact).1
    exact ⟨LI.one_le_mu _ _ hLL, _, _, _, _, _, _, hLL, rfl, rfl⟩
  have hstep : ∀ s : Σ s : Stage X, Finset (Fin s.r),
      IsLogPhaseOne p₀ d s.1 s.2 (U₀ : Set X) (goodSetBad U₀) →
      ∃ t : Σ s : Stage X, Finset (Fin s.r),
        IsLogPhaseOne p₀ d t.1 t.2 (U₀ : Set X) (goodSetBad U₀) ∧
          LogPhaseOneProgress LI t.1 t.2 s.1 s.2 := by
    rintro ⟨s, vs⟩ hs
    obtain ⟨v, hv, hne⟩ := hcon s vs hs
    obtain ⟨st', vert', hP', hprog | hend⟩ := logPhaseOne_step LI hX hres U₀ hU₀ s vs hs
      ⟨v, hv, lt_of_le_of_ne (hval s vs hs v hv).1 (Ne.symm hne)⟩
    · exact ⟨⟨st', vert'⟩, hP', hprog⟩
    · obtain ⟨v', hv', hne'⟩ := hcon st' vert' hP'
      exact absurd (hend v' hv') hne'
  choose! nxt hnxtP hnxtProg using hstep
  let sq : ℕ → Σ s : Stage X, Finset (Fin s.r) := fun n => nxt^[n] ⟨st, vert⟩
  have hsq : ∀ n, sq (n + 1) = nxt (sq n) := fun n => Function.iterate_succ_apply' _ _ _
  have hsqP : ∀ n, IsLogPhaseOne p₀ d (sq n).1 (sq n).2 (U₀ : Set X) (goodSetBad U₀) := by
    intro n
    induction n with
    | zero => exact hst
    | succ n ih => rw [hsq]; exact hnxtP _ ih
  have hprog : ∀ n, LogPhaseOneProgress LI (sq (n + 1)).1 (sq (n + 1)).2 (sq n).1 (sq n).2 := by
    intro n
    rw [hsq]
    exact hnxtProg _ (hsqP n)
  have hleast : ∀ n, ∃ v, IsLeast (logIoSet LI (sq n).1 (sq n).2) v := fun n => by
    obtain ⟨v, -, hv, -⟩ := hprog n
    exact ⟨v, hv⟩
  choose m hm using hleast
  let c : ℕ → ℕ := fun n => (logEpSet LI (sq n).1 (sq n).2 (m n)).ncard
  have hrel : ∀ n, m n < m (n + 1) ∨ (m n = m (n + 1) ∧ c (n + 1) < c n) := by
    intro n
    obtain ⟨v, v', hv, hv', h⟩ := hprog n
    rw [hv.unique (hm n), hv'.unique (hm (n + 1))] at h
    exact h
  have hmono : Monotone m := monotone_nat_of_le_succ fun n => (hrel n).elim le_of_lt fun h => h.1.le
  have hfst : ∀ {x y : Lex (ℕᵒᵈ × LogValue)}, x ≤ y → (ofLex x).1 ≤ (ofLex y).1 := by
    intro x y h
    rcases (Prod.Lex.le_iff).1 h with h | h
    · exact h.le
    · exact h.1.le
  let a : ℕ → ℕ := fun n => logIoMu (m n)
  have hanti : Antitone a := fun n n' h => hfst (hmono h)
  obtain ⟨N, hN⟩ : ∃ N, ∀ n, N ≤ n → a n = a N := by
    obtain ⟨N, hNa⟩ := Nat.sInf_mem (s := Set.range a) ⟨a 0, 0, rfl⟩
    refine ⟨N, fun n hn => le_antisymm ?_ ?_⟩
    · exact hanti hn
    · rw [hNa]
      exact Nat.sInf_le ⟨n, rfl⟩
  have hfsteq : ∀ n, N ≤ n → (ofLex (m n)).1 = (ofLex (m N)).1 := fun n hn =>
    congrArg OrderDual.toDual (hN n hn)
  let s : ℕ → LogValue := fun k => (ofLex (m (N + k))).2
  have hsmono : Monotone s := by
    intro k k' hk
    rcases (Prod.Lex.le_iff).1 (hmono (Nat.add_le_add_left hk N)) with h | h
    · rw [hfsteq _ (Nat.le_add_right _ _), hfsteq _ (Nat.le_add_right _ _)] at h
      exact absurd h (lt_irrefl _)
    · exact h.2
  have hreal : ∀ k, ∃ (O : Type u) (_ : CommRing O) (_ : IsLocalRing O) (ι : Type)
      (_ : Fintype ι) (e : ι → O), LogLocal p₀ d O e ∧ LI.mu O e ≤ a N ∧ LI.val O e = s k := by
    intro k
    obtain ⟨-, O, i1, i2, ι, i3, e, hLL, hmu, hv⟩ :=
      hval (sq (N + k)).1 (sq (N + k)).2 (hsqP _) (m (N + k)) (hm (N + k)).1
    exact ⟨O, i1, i2, ι, i3, e, hLL, (hmu.trans (hN _ (Nat.le_add_right _ _))).le, hv⟩
  obtain ⟨K, hK⟩ := LI.acc (a N) s hreal hsmono
  have hconst : ∀ n, N + K ≤ n → m n = m (N + K) := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    apply ofLex.injective
    refine Prod.ext ?_ ?_
    · exact (hfsteq _ (by omega)).trans (hfsteq _ (by omega)).symm
    · have h1 : s (K + k) = s K := hK _ (Nat.le_add_right _ _)
      simpa [s, Nat.add_assoc] using h1
  have hdrop : ∀ j, c (N + K + j) + j ≤ c (N + K) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hr := hrel (N + K + j)
      have heq : m (N + K + j) = m (N + K + j + 1) := by
        exact (hconst _ (Nat.le_add_right _ _)).trans (hconst (N + K + j + 1) (by omega)).symm
      rcases hr with hr | hr
      · exact absurd (heq ▸ hr) (lt_irrefl _)
      · have := hr.2
        have e : N + K + (j + 1) = N + K + j + 1 := by omega
        rw [e]
        omega
  have := hdrop (c (N + K) + 1)
  omega

end LargeCharacteristic.Mixed

end

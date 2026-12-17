import LargeCharacteristic.CharZero.StageChain
import LargeCharacteristic.Equivariant.Steps
import LargeCharacteristic.Equivariant.FirstStage

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped ENNReal

namespace LargeCharacteristic.CharZero

variable {k : Type u} [Field k] {d : ℕ} {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
  {U₀ : Set X} {II : X.IdealSheafData}

theorem exists_firstStage_stable (hX : ResolutionHypotheses d f) (h : StageHypotheses U₀ II) :
    ∃ st : Stage X, 1 ≤ st.r ∧ st.IsPhaseOne U₀ II ∧ Equivariant.IsStableStage f II st := by
  refine ⟨firstStageOn f hX II, le_rfl, fun U => ?_, Equivariant.firstStageOn_isStableStage f hX II⟩
  obtain ⟨hN, -⟩ := isNoetherianRing_isReduced_of_resolutionHypotheses f hX U
  exact ⟨FirstStage.S1 (II.ideal U), FirstStage.S2 (II.ideal U), FirstStage.S3 (II.ideal U),
    CharZero.firstStageOn_S4 f hX h U, FirstStage.S5 (II.ideal U), FirstStage.S7 (II.ideal U),
    FirstStage.S8 (II.ideal U)⟩

theorem phaseOne_step_stable (I : StageInvariant k d) (hX : ResolutionHypotheses d f)
    (h : StageHypotheses U₀ II) (st : Stage X) (hst : st.IsPhaseOne U₀ II)
    (hs : Equivariant.IsStableStage f II st) (hmu : ∃ v ∈ st.ioSet I f, 1 < ioMu v) :
    ∃ st' : Stage X, st'.IsPhaseOne U₀ II ∧ PhaseOneProgress I f st' st ∧
      Equivariant.IsStableStage f II st' := by
  classical
  obtain ⟨hfin, -⟩ := CharZero.ioSet_finite f I hX h st hst
  obtain ⟨v, hv, hv1⟩ := hmu
  have hne : hfin.toFinset.Nonempty := ⟨v, hfin.mem_toFinset.2 hv⟩
  set io₀ := hfin.toFinset.min' hne with hio₀def
  have hio₀ : IsLeast (st.ioSet I f) io₀ :=
    ⟨hfin.mem_toFinset.1 (Finset.min'_mem _ hne),
      fun x hx => Finset.min'_le _ _ (hfin.mem_toFinset.2 hx)⟩
  have hmu₀ : 1 < ioMu io₀ := by
    have hle : toLex (ofLex io₀) ≤ toLex (ofLex v) := hio₀.2 hv
    refine lt_of_lt_of_le hv1 ?_
    rcases (Prod.Lex.le_iff).1 hle with h1 | ⟨h1, -⟩
    · exact OrderDual.ofDual_le_ofDual.2 h1.le
    · have h2 := congrArg OrderDual.ofDual h1
      simp only [ofLex_toLex] at h2
      exact h2.symm.le
  obtain ⟨U, q, hq, hpt, hqio⟩ := hio₀.1
  have hep₀ : st.pointEp I f U q hq ∈ st.epSet I f io₀ := ⟨U, q, hq, hpt, hqio, rfl⟩
  obtain ⟨N, e, hD⟩ := CharZero.phaseOne_exists_stepData f I hX h st hst io₀ hio₀ hmu₀ _ hep₀
  obtain ⟨F, hF1, hFN, hFe, hFF⟩ :=
    CharZero.phaseOne_exists_filtration f I hX h st hst io₀ hio₀ hmu₀ _ hep₀ N e hD
  have _ : QuasiCompact f := hX.2.2.2.1
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨M, j, hM, hj, hlink⟩ := st.exists_link F fun U => ⟨(hst U).1, (hst U).2.1⟩
  refine ⟨st.next F M j hM,
    CharZero.phaseOne_next_isPhaseOne f I hX h st hst io₀ hio₀ hmu₀ _ hep₀ N e hD F hF1 hFN hFe
      hFF M j hM hj hlink,
    CharZero.phaseOne_next_progress f I hX h st hst io₀ hio₀ hmu₀ _ hep₀ N e hD F hF1 hFN hFe
      hFF M j hM hj hlink,
    Equivariant.isStableStage_next f st hs F (fun φ hφ hf hIφ U V hUV ψ hψ i => ?_) M j hM⟩
  have := hφ
  let _ : Algebra k Γ(X, U) := (baseRingHom f U).toAlgebra
  let _ : Algebra k Γ(X, V) := (baseRingHom f V).toAlgebra
  rw [hFF V, hFF U]
  exact Equivariant.phaseOneFiltration_map I (φ.appLE U V hUV.le).hom (Equivariant.appLE_bijective φ U V hUV)
    (fun c => Equivariant.appLE_baseRingHom f φ hf U V hUV.le c)
    (fun l => ((Equivariant.inverseImageIdeal_eq_iff _ _ φ).1 (hs φ hφ hf hIφ l) U V hUV).symm)
    rfl ψ hψ _ _ (hD U).1 (hD V).1 N i

theorem phaseTwo_step_stable (hX : ResolutionHypotheses d f) (h : StageHypotheses U₀ II)
    (st : Stage X) (hst : st.IsPhaseTwo U₀ II) (hs : Equivariant.IsStableStage f II st)
    (hfree : ¬ ∀ U : X.affineOpens, (st.affine U).IsFree) :
    ∃ st' : Stage X, st'.IsPhaseTwo U₀ II ∧ PhaseTwoProgress st' st ∧
      Equivariant.IsStableStage f II st' := by
  classical
  obtain ⟨hfinI, h0, -⟩ := CharZero.indexSet_finite f hX st hst
  simp only [AffineStage.IsFree, not_forall] at hfree
  obtain ⟨U, q, hq, hne⟩ := hfree
  have hne' : st.indexSet.Nonempty := ⟨_, U, q, hq, rfl⟩
  have hm : IsGreatest st.indexSet (sSup st.indexSet) :=
    ⟨hne'.csSup_mem hfinI, fun x hx => le_csSup hfinI.bddAbove hx⟩
  set m := sSup st.indexSet with hmdef
  obtain ⟨U', q', hq', hindex⟩ := hm.1
  have hqi : (degreeGroup q).index ∈ st.indexSet := ⟨U, q, hq, rfl⟩
  have hqi0 : (degreeGroup q).index ≠ 0 := fun h => h0 (h ▸ hqi)
  have hqi1 : (degreeGroup q).index ≠ 1 := fun h => hne (AddSubgroup.index_eq_one.1 h)
  have hm2 : 2 ≤ m := le_trans (by omega) (hm.2 hqi)
  have hM₀ : degreeGroup q' ≠ ⊤ := by
    intro h
    rw [h, AddSubgroup.index_top] at hindex
    omega
  obtain ⟨n, hn, χ, hχ, hχ₀⟩ := exists_chi_of_ne_top (degreeGroup q') hM₀ (by omega)
  have _ : NeZero n := ⟨by omega⟩
  obtain ⟨F, hF⟩ := phaseTwo_exists_filtration f hX st hst χ
  have _ : QuasiCompact f := hX.2.2.2.1
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨M, j, hM, hj, hlink⟩ := st.exists_link F fun U => ⟨(hst U).1, (hst U).2.1⟩
  refine ⟨st.next F M j hM,
    CharZero.phaseTwo_next_isPhaseTwo f hX h st hst hn χ hχ F hF M j hM hj hlink,
    CharZero.phaseTwo_next_progress f hX h st hst hn χ hχ F hF M j hM hj hlink m hm
      (degreeGroup q') ⟨U', q', hq', rfl, hindex⟩ hχ₀,
    Equivariant.isStableStage_next f st hs F (fun φ hφ hf hIφ U V hUV ψ hψ i => ?_) M j hM⟩
  have := hφ
  rw [hF V, hF U]
  exact Equivariant.chiFiltration_map (st.affine U) (st.affine V) χ (φ.appLE U V hUV.le).hom
    (Equivariant.appLE_bijective φ U V hUV)
    (fun l => ((Equivariant.inverseImageIdeal_eq_iff _ _ φ).1 (hs φ hφ hf hIφ l) U V hUV).symm) ψ hψ i

theorem phaseOne_reaches_end_stable (I : StageInvariant k d) (hX : ResolutionHypotheses d f)
    (h : StageHypotheses U₀ II) (st : Stage X) (hst : st.IsPhaseOne U₀ II)
    (hs : Equivariant.IsStableStage f II st) :
    ∃ st' : Stage X, st'.IsPhaseOne U₀ II ∧ (∀ v ∈ st'.ioSet I f, ioMu v = 1) ∧
      Equivariant.IsStableStage f II st' := by
  classical
  by_contra hcon0
  have hcon : ∀ s : Stage X, s.IsPhaseOne U₀ II → Equivariant.IsStableStage f II s →
      ∃ v ∈ s.ioSet I f, ioMu v ≠ 1 := by
    intro s hs hss
    by_contra hv
    push Not at hv
    exact hcon0 ⟨s, hs, hv, hss⟩
  have hmu1 : ∀ s : Stage X, s.IsPhaseOne U₀ II → ∀ v ∈ s.ioSet I f, 1 ≤ ioMu v := by
    rintro s hs v ⟨U, q, hq, hpt, rfl⟩
    have hE := (CharZero.eftLocal_of_isPoint f hX s (Or.inl hs) U q hpt).1
    let _ : Algebra k Γ(X, U) := (baseRingHom f U).toAlgebra
    have _ := hq
    exact I.one_le_mu (Localization.AtPrime q) hE
  have hnext : ∀ s : {s : Stage X // s.IsPhaseOne U₀ II ∧ Equivariant.IsStableStage f II s},
      ∃ s' : {s : Stage X // s.IsPhaseOne U₀ II ∧ Equivariant.IsStableStage f II s},
        PhaseOneProgress I f s'.1 s.1 := by
    rintro ⟨s, hs, hss⟩
    obtain ⟨v, hv, hv1⟩ := hcon s hs hss
    obtain ⟨s', hs', hprog, hss'⟩ := CharZero.phaseOne_step_stable f I hX h s hs hss
      ⟨v, hv, lt_of_le_of_ne (hmu1 s hs v hv) (Ne.symm hv1)⟩
    exact ⟨⟨s', hs', hss'⟩, hprog⟩
  choose F hF using hnext
  let seq : ℕ → {s : Stage X // s.IsPhaseOne U₀ II ∧ Equivariant.IsStableStage f II s} :=
    fun n => F^[n] ⟨st, hst, hs⟩
  have hstep : ∀ n, PhaseOneProgress I f (seq (n + 1)).1 (seq n).1 := fun n => by
    simp only [seq, Function.iterate_succ_apply']
    exact hF _
  have hleast : ∀ n, ∃ v, IsLeast ((seq n).1.ioSet I f) v := fun n => by
    obtain ⟨v, _, hv, _⟩ := hstep n
    exact ⟨v, hv⟩
  choose v hv using hleast
  have hprog : ∀ n, v n < v (n + 1) ∨ (v n = v (n + 1) ∧
      ((seq (n + 1)).1.epSet I f (v (n + 1))).ncard < ((seq n).1.epSet I f (v n)).ncard) := by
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
  let s : ℕ → ENNReal := fun n => (ofLex (v (N + n))).2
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
  have hs_real : ∀ n, ∃ (O : Type u) (_ : CommRing O) (_ : Algebra k O), EFTLocal k d O ∧
      I.mu O ≤ ioMu (v N) ∧ I.inv O = s n := by
    intro n
    obtain ⟨U, q, hq, hpt, heq⟩ := (hv (N + n)).1
    have hE := (CharZero.eftLocal_of_isPoint f hX (seq (N + n)).1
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
  let c : ℕ → ℕ := fun n => ((seq n).1.epSet I f (v n)).ncard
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

theorem phaseTwo_reaches_last_stable (hX : ResolutionHypotheses d f) (h : StageHypotheses U₀ II)
    (st : Stage X) (hst : st.IsPhaseTwo U₀ II) (hs : Equivariant.IsStableStage f II st) :
    ∃ st' : Stage X, st'.IsLast U₀ II ∧ Equivariant.IsStableStage f II st' := by
  classical
  let μ : Stage X → Lex (ℕ × ℕ) := fun s =>
    toLex (sSup s.indexSet, (s.groupsOfIndex (sSup s.indexSet)).ncard)
  suffices H : ∀ n : Lex (ℕ × ℕ), ∀ s : Stage X, μ s = n → s.IsPhaseTwo U₀ II →
      Equivariant.IsStableStage f II s → ∃ st' : Stage X, st'.IsLast U₀ II ∧ Equivariant.IsStableStage f II st' from
    H _ st rfl hst hs
  intro n
  induction n using WellFoundedLT.induction with
  | _ n ih =>
    intro s hs hs2 hss
    by_cases hfree : ∀ U : X.affineOpens, (s.affine U).IsFree
    · exact ⟨s, ⟨hs2, hfree⟩, hss⟩
    · obtain ⟨s', hs'2, ⟨m, m', hm, hm', hlt⟩, hss'⟩ :=
        CharZero.phaseTwo_step_stable f hX h s hs2 hss hfree
      refine ih (μ s') ?_ s' rfl hs'2 hss'
      rw [← hs]
      have e1 : sSup s.indexSet = m := hm.csSup_eq
      have e2 : sSup s'.indexSet = m' := hm'.csSup_eq
      simp only [μ, e1, e2, Prod.Lex.toLex_lt_toLex]
      rcases hlt with hlt | ⟨rfl, hlt⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨rfl, hlt⟩

theorem exists_lastStage_stable (I : StageInvariant k d) (hX : ResolutionHypotheses d f)
    (h : StageHypotheses U₀ II) :
    ∃ st : Stage X, st.IsLast U₀ II ∧ Equivariant.IsStableStage f II st := by
  obtain ⟨st₁, -, h₁, s₁⟩ := exists_firstStage_stable f hX h
  obtain ⟨st₂, h₂, hmu, s₂⟩ := phaseOne_reaches_end_stable f I hX h st₁ h₁ s₁
  exact phaseTwo_reaches_last_stable f hX h st₂
    (isPhaseTwo_of_forall_ioMu_eq_one f I hX h st₂ h₂ hmu) s₂

end LargeCharacteristic.CharZero

end

import Foliation.Curves.Local.BoundedCase.GoodChartOfNormalisation

universe u

namespace Foliation.Curves.Local.BoundedCase

open Derivations NormalModule

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem lt_toReal_of_coe_lt {a : ℝ} {b : EReal} (h : (a : EReal) < b) (hb : b ≠ ⊤) : a < b.toReal := by
  have hb' : b ≠ ⊥ := ne_bot_of_gt h
  rw [← EReal.coe_toReal hb hb'] at h
  exact EReal.coe_lt_coe_iff.mp h

theorem lt_addValReal_of_coe_lt_nu {a : ℝ} {g : Ω} (hg : g ≠ 0) (h : (a : EReal) < addVal g) : a < addValReal g := by
  rw [nu_eq_neg_log_norm hg] at h
  exact EReal.coe_lt_coe_iff.mp h

theorem mem_caseExponents {cs : ExponentCase} {c2 : ℕ} {G : Fin c2 → Ω} {pL0 : EReal}
    {rm C σ Ns s0 φ γT γ e : ℝ} (he : e ∈ caseExponents cs G pL0 rm C σ Ns s0 φ γT γ) :
    e = rm - C - σ - γ ∨ e = Ns - γ ∨ (s0 ≠ 0 ∧ e = |s0|) ∨
    (cs = .phiEqBaseField ∧ ∃ i, G i ≠ 0 ∧ e = addValReal (G i)) ∨
    ((cs = .exponentBelowPhi ∨ cs = .exponentEqPhi) ∧ ((∃ i, G i ≠ 0 ∧ e = addValReal (G i) - s0) ∨
      (pL0 ≠ ⊤ ∧ e = pL0.toReal - s0) ∨ (cs = .exponentEqPhi ∧ φ < γT ∧ e = γT - φ))) ∨
    (cs = .exponentAbovePhi ∧ ((∃ i, G i ≠ 0 ∧ e = addValReal (G i) - γ) ∨ e = s0 - γ ∨
      (pL0 ≠ ⊤ ∧ e = pL0.toReal - γ))) := by
  classical
  unfold caseExponents at he
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with (he | he) | he
  · rcases he with he | he
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
  · split_ifs at he with h0
    · exact Or.inr (Or.inr (Or.inl ⟨h0, by simpa using he⟩))
    · simp at he
  · cases cs with
    | phiEqBaseField =>
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he
      obtain ⟨i, hi, rfl⟩ := he
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, i, hi, rfl⟩)))
    | exponentBelowPhi =>
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and] at he
      rcases he with ⟨i, hi, rfl⟩ | he
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, Or.inl ⟨i, hi, rfl⟩⟩))))
      · split_ifs at he with h1
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl,
            Or.inr (Or.inl ⟨h1, by simpa using he⟩)⟩))))
        · simp at he
    | exponentEqPhi =>
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and] at he
      rcases he with (⟨i, hi, rfl⟩ | he) | he
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, Or.inl ⟨i, hi, rfl⟩⟩))))
      · split_ifs at he with h1
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr rfl,
            Or.inr (Or.inl ⟨h1, by simpa using he⟩)⟩))))
        · simp at he
      · split_ifs at he with h1
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr rfl,
            Or.inr (Or.inr ⟨rfl, h1, by simpa using he⟩)⟩))))
        · simp at he
    | exponentAbovePhi =>
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_singleton] at he
      rcases he with (⟨i, hi, rfl⟩ | he) | he
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl ⟨i, hi, rfl⟩⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inl he)⟩))))
      · split_ifs at he with h1
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,
            Or.inr (Or.inr ⟨h1, by simpa using he⟩)⟩))))
        · simp at he

theorem caseExponents_pos_of_phiEqBaseField (c2 : ℕ) (M s0 C σ etaF phi tau rho0 : ℝ) (mg : Fin c2 → ℝ)
    (hstd : StandingArithmeticHypotheses c2 M s0 C σ etaF phi tau rho0 mg) (s pL0 : EReal) (G : Fin c2 → Ω)
    (hphi : phi = 0) (hL0 : pL0 = 0) (hs : (0 : EReal) ≤ s) (hs0 : s0 = 0)
    (hG : ∀ i, ((min (min phi s0 + finMin c2 hstd.one_le_c2 mg) (M - lossBound c2 s0 C etaF) : ℝ) : EReal) ≤ addVal (G i))
    (γT : ℝ) : ∀ e ∈ caseExponents .phiEqBaseField G pL0 (denseExponentSeqMin c2 M s0) C σ (thresholdExponent c2 M s0 C σ) s0 phi γT 0,
      0 < e := by
  obtain ⟨-, -, hGpos, -, -, h1, h2⟩ := bounds_phiLeExponentAndPhiEqBaseField c2 M s0 C σ etaF phi tau rho0 mg hstd s pL0
    (fun i => addVal (G i)) hphi hL0 hs hs0 hG 0 rfl
  intro e he
  rcases mem_caseExponents he with rfl | rfl | ⟨h0, rfl⟩ | ⟨-, i, hi, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · exact h1
  · exact h2
  · exact abs_pos.mpr h0
  · exact lt_addValReal_of_coe_lt_nu hi (by simpa using hGpos i)
  · rcases h with h | h <;> cases h
  · cases h

theorem caseExponents_pos_of_exponentBelowPhi (c2 : ℕ) (M s0 C σ etaF phi tau rho0 : ℝ) (mg : Fin c2 → ℝ)
    (hstd : StandingArithmeticHypotheses c2 M s0 C σ etaF phi tau rho0 mg) (s pL0 : EReal) (G : Fin c2 → Ω)
    (hs : s = s0) (hsphi : s0 < phi) (hphiL0 : (phi : EReal) ≤ pL0)
    (hG : ∀ i, ((min (min phi s0 + finMin c2 hstd.one_le_c2 mg) (M - lossBound c2 s0 C etaF) : ℝ) : EReal) ≤ addVal (G i))
    (γT : ℝ) : ∀ e ∈ caseExponents .exponentBelowPhi G pL0 (denseExponentSeqMin c2 M s0) C σ (thresholdExponent c2 M s0 C σ) s0 phi γT s0,
      0 < e := by
  obtain ⟨-, -, -, -, -, hGs, hL0s, -, h1, h2⟩ := bounds_exponentLtPhi c2 M s0 C σ etaF phi tau rho0 mg hstd
    s pL0 (fun i => addVal (G i)) hs hsphi hphiL0 hG s0 rfl
  intro e he
  rcases mem_caseExponents he with rfl | rfl | ⟨h0, rfl⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
  · exact h1
  · exact h2
  · exact abs_pos.mpr h0
  · cases h
  · rcases h with ⟨i, hi, rfl⟩ | ⟨hne, rfl⟩ | ⟨h, -⟩
    · exact sub_pos.mpr (lt_addValReal_of_coe_lt_nu hi (hGs i))
    · exact sub_pos.mpr (lt_toReal_of_coe_lt hL0s hne)
    · cases h
  · cases h

theorem caseExponents_pos_of_exponentEqPhi (c2 : ℕ) (M s0 C σ etaF phi tau rho0 : ℝ) (mg : Fin c2 → ℝ)
    (hstd : StandingArithmeticHypotheses c2 M s0 C σ etaF phi tau rho0 mg) (s pL0 : EReal) (G : Fin c2 → Ω)
    (hs : s = phi) (hs0 : s0 = phi) (hL0 : (phi : EReal) < pL0)
    (hG : ∀ i, ((min (min phi s0 + finMin c2 hstd.one_le_c2 mg) (M - lossBound c2 s0 C etaF) : ℝ) : EReal) ≤ addVal (G i))
    (γT : ℝ) (hγT : phi ≤ γT ∧ γT < phi + 1) :
    ∀ e ∈ caseExponents .exponentEqPhi G pL0 (denseExponentSeqMin c2 M s0) C σ (thresholdExponent c2 M s0 C σ) s0 phi γT phi, 0 < e := by
  obtain ⟨-, -, -, -, -, -, hGs, hL0s, -, h1, h2⟩ := bounds_exponentEqPhiLtBaseField c2 M s0 C σ etaF phi tau rho0 mg
    hstd s pL0 (fun i => addVal (G i)) hs hs0 hL0 hG γT hγT phi rfl
  intro e he
  rcases mem_caseExponents he with rfl | rfl | ⟨h0, rfl⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
  · exact h1
  · exact h2
  · exact abs_pos.mpr h0
  · cases h
  · rcases h with ⟨i, hi, rfl⟩ | ⟨hne, rfl⟩ | ⟨-, hlt, rfl⟩
    · rw [hs0]; exact sub_pos.mpr (lt_addValReal_of_coe_lt_nu hi (hGs i))
    · rw [hs0]; exact sub_pos.mpr (lt_toReal_of_coe_lt hL0s hne)
    · exact sub_pos.mpr hlt
  · cases h

theorem caseExponents_pos_of_exponentAbovePhi (c2 : ℕ) (M s0 C σ etaF phi tau rho0 : ℝ) (mg : Fin c2 → ℝ)
    (hstd : StandingArithmeticHypotheses c2 M s0 C σ etaF phi tau rho0 mg) (s pL0 : EReal) (G : Fin c2 → Ω)
    (hlt : phi < s0) (hs : (s0 : EReal) ≤ s) (hL0 : (s0 : EReal) ≤ pL0)
    (hG : ∀ i, ((min (min phi s0 + finMin c2 hstd.one_le_c2 mg) (M - lossBound c2 s0 C etaF) : ℝ) : EReal) ≤ addVal (G i))
    (e0 : ℝ) (he0 : e0 = min (s0 - phi) (min (finMin c2 hstd.one_le_c2 mg) 1))
    (γ γT : ℝ) (hγ : phi ≤ γ ∧ γ < phi + e0) :
    ∀ e ∈ caseExponents .exponentAbovePhi G pL0 (denseExponentSeqMin c2 M s0) C σ (thresholdExponent c2 M s0 C σ) s0 phi γT γ, 0 < e := by
  obtain ⟨-, -, -, -, hGs, hs0γ, hL0γ, -, h1, h2⟩ := bounds_phiLtExponentAndPhiLtBaseField c2 M s0 C σ etaF phi tau rho0 mg
    hstd s pL0 (fun i => addVal (G i)) hlt hs hL0 hG e0 he0 γ hγ
  intro e he
  rcases mem_caseExponents he with rfl | rfl | ⟨h0, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
  · exact h1
  · exact h2
  · exact abs_pos.mpr h0
  · cases h
  · rcases h with h | h <;> cases h
  · rcases h with ⟨i, hi, rfl⟩ | rfl | ⟨hne, rfl⟩
    · exact sub_pos.mpr (lt_addValReal_of_coe_lt_nu hi (hGs i))
    · exact hs0γ
    · exact sub_pos.mpr (lt_toReal_of_coe_lt hL0γ hne)

end Foliation.Curves.Local.BoundedCase

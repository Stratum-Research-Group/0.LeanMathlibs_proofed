import Foliation.AllRanks.Resolution.RunExistenceAndFreeBasis

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution.Symmetries

open Resolution Finset ContactStages

variable {M : Type*} [CommRing M] (Δ : DerivationDatum M)

lemma memNear_mul {q : Ideal M} [hq : q.IsPrime] {I J : Ideal M} {a b : M} (ha : MemNear q I a)
    (hb : MemNear q J b) : MemNear q (I * J) (a * b) := by
  obtain ⟨u, hu, hua⟩ := ha
  obtain ⟨v, hv, hvb⟩ := hb
  refine ⟨u * v, fun h => (hq.mem_or_mem h).elim hu hv, ?_⟩
  rw [show u * v * (a * b) = (u * a) * (v * b) by ring]
  exact Ideal.mul_mem_mul hua hvb

lemma c_le_c_cons (q : Ideal M) (y : M) (ys : List M) (e : ℚ) : Δ.stageRees q ys e ≤ Δ.stageRees q (y :: ys) e :=
  C_le_Cof Δ q ys (Δ.nextStageInvariant q ys) e

lemma get_mem_c_of_isContactSystem (q : Ideal M) : ∀ (xs : List M), Δ.IsContactSystem q xs → ∀ l : Fin xs.length,
    xs.get l ∈ Δ.stageRees q xs (recipWithTop (Δ.stageInvariant q (xs.drop l)))
  | [], _, l => l.elim0
  | _ :: _, hc, ⟨0, _⟩ => hc.2.2.1
  | x :: ys, hc, ⟨l + 1, hl⟩ =>
    c_le_c_cons Δ q x ys _ (get_mem_c_of_isContactSystem q ys hc.1 ⟨l, by simpa using hl⟩)

variable {Δ}

theorem hasDegreeAt_c_nil_zero (q : Ideal M) [q.IsPrime] (Θ : Fin Δ.rank → M) (hΘ : ∀ f ∈ Δ.ideal, Δ.action Θ f ∈ Δ.ideal) :
    Δ.HasDegreeAt q (Δ.stageRees q []) Θ 0 := by
  refine hasDegreeAt_of_hasDegree Δ q (hasDegree_rees_of_gens Δ _ Θ le_rfl ?_)
  rintro p ⟨hp1, hp2⟩
  have hmem : (Δ.action Θ p.1, (1 : ℚ)) ∈ Δ.stageGens q [] := by exact ⟨hΘ _ hp1, rfl⟩
  exact fst_mem_rees_of_mem_gens _ hmem (by rw [hp2]; norm_num)

theorem hasDegreeAt_rees_coeffGens_zero_of_hasDegreeAt_c_zero (q : Ideal M) [hq : q.IsPrime] (hD : Δ.IsLieDatum) (hR : Δ.ideal ≤ q) (Θ : Fin Δ.rank → M)
    (xs : List M) (hc : Δ.IsContactSystem q xs) (hP : Δ.HasDegreeAt q (Δ.stageRees q xs) Θ 0) :
    Δ.HasDegreeAt q (reesOfGens (Δ.coeffGens (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) (recipWithTop (Δ.nextStageInvariant q xs)))) Θ 0 := by
  have g := condIIAndOrderGrowth_drop_of_isContactSystem Δ q hD hR xs hc
  have g0 := g 0
  rw [List.drop_zero] at g0
  have hA : Δ.NontrivialStableAt q xs (Δ.stageRees q xs) := g0.1
  have ha1 : 1 ≤ Δ.nextStageInvariant q xs := le_trans (le_max_right _ _) g0.2
  have ha : 0 < Δ.nextStageInvariant q xs := lt_of_lt_of_le (by norm_num) ha1
  have hpos := (a_drop_pos_and_antitone_of_condIIAndOrderGrowth Δ q xs g).1
  obtain ⟨-, u0, hu0, Y, -, -, -, hY, -⟩ := hasAdaptedBasis_of_isContactSystem Δ q xs hc
  have hι : 0 ≤ recipWithTop (Δ.nextStageInvariant q xs) := recipWithTop_nonneg ha.le
  have hanti : Antitone (reesOfGens (Δ.coeffGens (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) (recipWithTop (Δ.nextStageInvariant q xs)))) := rees_antitone _
  have hgl : ∀ θ ∈ Δ.fieldsVanishingOn xs,
      Δ.HasDegree (reesOfGens (Δ.coeffGens (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) (recipWithTop (Δ.nextStageInvariant q xs)))) θ (recipWithTop (Δ.nextStageInvariant q xs)) :=
    fun θ hθ => hasDegree_rees_coeffGens Δ _ hι hθ
  have hCK : ∀ e, Δ.stageRees q xs e ≤ reesOfGens (Δ.coeffGens (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) (recipWithTop (Δ.nextStageInvariant q xs))) e :=
    fun e => C_le_Cof Δ q xs (Δ.nextStageInvariant q xs) e
  have hYd : ∀ l : Fin xs.length, Δ.HasDegreeAt q (reesOfGens (Δ.coeffGens (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) (recipWithTop (Δ.nextStageInvariant q xs))))
      (Y l) (recipWithTop (Δ.stageInvariant q (xs.drop l))) := fun l =>
    hasDegreeAt_cof_of_dual_to_contacts Δ q hD xs hA hu0 hY ha l (recipWithTop_nonneg (hpos l l.isLt).le)
  have hx : ∀ l : Fin xs.length, MemNear q (reesOfGens (Δ.coeffGens (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) (recipWithTop (Δ.nextStageInvariant q xs)))
      (recipWithTop (Δ.stageInvariant q (xs.drop l)))) (Δ.action Θ (xs.get l)) := by
    intro l
    obtain ⟨v, hv, hv'⟩ := hP _ _ (get_mem_c_of_isContactSystem Δ q xs hc l)
    exact ⟨v, hv, hCK _ (by simpa using hv')⟩
  have claim : ∀ (g : M) (b : ℚ), (g, b) ∈ Δ.stageGens q xs → ∀ (m : ℕ) (y : M),
      y ∈ Δ.iteratedActions (Δ.fieldsVanishingOn xs) g m → MemNear q (reesOfGens (Δ.coeffGens (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) (recipWithTop (Δ.nextStageInvariant q xs)))
        (b - m * recipWithTop (Δ.nextStageInvariant q xs))) (Δ.action Θ y) := by
    intro g b hgb m
    induction m with
    | zero =>
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      obtain ⟨v, hv, hv'⟩ := hP b g (fst_mem_rees_of_mem_gens _ hgb le_rfl)
      exact ⟨v, hv, hCK _ (by simpa using hv')⟩
    | succ m ih =>
      rintro _ ⟨θ, hθ, z, hz, rfl⟩
      have hIH := ih z hz
      have hzK : z ∈ reesOfGens (Δ.coeffGens (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) (recipWithTop (Δ.nextStageInvariant q xs)))
          (b - m * recipWithTop (Δ.nextStageInvariant q xs)) := mem_rees_coeffGens_of_mem_words Δ hgb hz
      have e1 : MemNear q (reesOfGens (Δ.coeffGens (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) (recipWithTop (Δ.nextStageInvariant q xs)))
          (b - ((m + 1 : ℕ) : ℚ) * recipWithTop (Δ.nextStageInvariant q xs))) (Δ.action θ (Δ.action Θ z)) :=
        memNear_of_degree_eq (by push_cast; ring)
          (memNear_act_of_hasDegreeAt Δ q (hanti (by linarith)) (hasDegreeAt_of_hasDegree Δ q (hgl θ hθ)) hIH)
      let θ' : Fin Δ.rank → M :=
        u0 • Δ.bracket Θ θ - ∑ l : Fin xs.length, Δ.action (Δ.bracket Θ θ) (xs.get l) • Y l
      have hθ' : θ' ∈ Δ.fieldsVanishingOn xs := by
        intro x hx
        obtain ⟨i, rfl⟩ := List.get_of_mem hx
        simp only [θ', act_sub_left, act_smul_left, act_sum_left, hY, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
        ring
      have hid : u0 * Δ.action (Δ.bracket Θ θ) z = Δ.action θ' z +
          ∑ l : Fin xs.length, Δ.action (Δ.bracket Θ θ) (xs.get l) * Δ.action (Y l) z := by
        simp only [θ', act_sub_left, act_smul_left, act_sum_left]; ring
      have hBx : ∀ l : Fin xs.length,
          Δ.action (Δ.bracket Θ θ) (xs.get l) = - Δ.action θ (Δ.action Θ (xs.get l)) := by
        intro l
        rw [hD.2.2, hθ _ (List.get_mem xs l), act_zero_right, zero_sub]
      have e2 : MemNear q (reesOfGens (Δ.coeffGens (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) (recipWithTop (Δ.nextStageInvariant q xs)))
          (b - ((m + 1 : ℕ) : ℚ) * recipWithTop (Δ.nextStageInvariant q xs))) (Δ.action (Δ.bracket Θ θ) z) := by
        refine memNear_of_mul_of_not_mem hu0 (hid ▸ memNear_add (memNear_of_mem ?_) (memNear_sum _ _ fun l _ => ?_))
        · exact hanti (by push_cast; linarith) (hgl θ' hθ' _ z hzK)
        · rw [hBx l]
          have t1 := memNear_neg (memNear_act_of_hasDegreeAt Δ q (hanti (by linarith)) (hasDegreeAt_of_hasDegree Δ q (hgl θ hθ)) (hx l))
          have hιl : 0 ≤ recipWithTop (Δ.stageInvariant q (xs.drop l)) := recipWithTop_nonneg (hpos l l.isLt).le
          have t2 := memNear_act_of_hasDegreeAt Δ q (hanti (by linarith)) (hYd l) (memNear_of_mem (q := q) hzK)
          exact memNear_of_degree_eq (by push_cast; ring) (memNear_mono (rees_mul_le _ _ _) (memNear_mul t1 t2))
      have e0 : Δ.action Θ (Δ.action θ z) = Δ.action θ (Δ.action Θ z) + Δ.action (Δ.bracket Θ θ) z := by
        rw [hD.2.2]; ring
      rw [e0]
      exact memNear_add e1 e2
  refine hasDegreeAt_rees_of_gens Δ q _ Θ le_rfl ?_
  rintro p ⟨g, b, m, hgb, hy, hp2, -⟩
  rw [hp2, sub_zero]
  exact claim g b hgb m p.1 hy

theorem hasDegreeAt_c_zero (q : Ideal M) [q.IsPrime] (hD : Δ.IsLieDatum) (hR : Δ.ideal ≤ q) (Θ : Fin Δ.rank → M)
    (hΘ : ∀ f ∈ Δ.ideal, Δ.action Θ f ∈ Δ.ideal) : ∀ xs, Δ.IsContactSystem q xs → Δ.HasDegreeAt q (Δ.stageRees q xs) Θ 0
  | [], _ => hasDegreeAt_c_nil_zero q Θ hΘ
  | _ :: ys, hc => hasDegreeAt_rees_coeffGens_zero_of_hasDegreeAt_c_zero q hD hR Θ ys hc.1 (hasDegreeAt_c_zero q hD hR Θ hΘ ys hc.1)

end Foliation.AllRanks.Resolution.Symmetries

namespace Foliation.AllRanks.Resolution

open Resolution Symmetries

theorem symmetryHasDegreeZero : AnyUniverse.SymmetryHasDegreeZero.{u} := by
  intro M _ Δ q hD hq hR Θ hΘ
  have hJ : ∀ xs, Δ.IsContactSystem q xs → Δ.nextStageInvariant q xs = ⊤ → Δ.HasDegreeAt q (Δ.terminalRees q xs) Θ 0 := by
    intro xs hc hN
    have := hasDegreeAt_rees_coeffGens_zero_of_hasDegreeAt_c_zero q hD hR Θ xs hc (hasDegreeAt_c_zero q hD hR Θ hΘ xs hc)
    rw [hN] at this
    exact this
  refine ⟨fun xs hc => ⟨hasDegreeAt_c_zero q hD hR Θ hΘ xs hc, hJ xs hc⟩, ?_⟩
  unfold DerivationDatum.terminalReesAt
  split_ifs with h
  · exact hJ _ (Classical.choose_spec h).1 (Classical.choose_spec h).2
  · intro e y _
    exact ⟨1, fun h1 => hq.ne_top ((Ideal.eq_top_iff_one q).mpr h1), by simp⟩

end Foliation.AllRanks.Resolution

end

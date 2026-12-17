import Foliation.AllRanks.Global.Stages.StageSystemAssembly
import Foliation.AllRanks.Global.Stages.FinishedEquivalence
import Foliation.AllRanks.Resolution.InvariantChartTheoremsAnyUniverse

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Resolution

universe u

theorem one_le_of_mem_invariantList_of_isContactSystem {M : Type u} [CommRing M] (Δ : DerivationDatum M) (hD : Δ.IsLieDatum) (q : Ideal M)
    (hq : q.IsPrime) (hR : Δ.ideal ≤ q) : ∀ xs, Δ.IsContactSystem q xs → ∀ b ∈ Δ.invariantList q xs, 1 ≤ b := by
  intro xs
  induction xs with
  | nil => intro _ b hb; simp [DerivationDatum.invariantList] at hb
  | cons x xs ih =>
    intro hc b hb
    have hc0 : Δ.IsContactSystem q xs := hc.1
    have hne : Δ.nextStageInvariant q xs ≠ ⊤ := hc.2.1
    simp only [DerivationDatum.invariantList, List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact ih hc0 b hb
    · have hmax := (AnyUniverse.nextOrderAndContactExist Δ q hD hq hR xs hc0).2.2.2.1
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hne
      rw [← ht] at hmax ⊢
      have h1 : ((1 : ℚ) : WithTop ℚ) ≤ (t : WithTop ℚ) := le_trans (by simp) hmax
      exact WithTop.coe_le_coe.mp h1

theorem one_le_of_mem_inv {M : Type u} [CommRing M] (Δ : DerivationDatum M) (hD : Δ.IsLieDatum) (q : Ideal M)
    (hq : q.IsPrime) (hR : Δ.ideal ≤ q) : ∀ b ∈ Δ.invariantAt q, 1 ≤ b := by
  intro b hb
  rw [DerivationDatum.invariantAt] at hb
  split_ifs at hb with h
  · exact one_le_of_mem_invariantList_of_isContactSystem Δ hD q hq hR _ (Classical.choose_spec h).1 b hb
  · simp at hb

def invariantKey (v : List ℚ) : List (WithTop ℚ) := v.map ((↑) : ℚ → WithTop ℚ) ++ [⊤]

theorem invariantKey_injective : Function.Injective invariantKey := by
  intro v w h
  unfold invariantKey at h
  have h2 := List.append_inj_left' h rfl
  exact List.map_injective_iff.mpr WithTop.coe_injective h2

theorem invariantLexLt_iff_invariantKey_lt (v w : List ℚ) : InvariantLexLt v w ↔ invariantKey v < invariantKey w := Iff.rfl

theorem invariantLexLt_trans {u v w : List ℚ} (h1 : InvariantLexLt u v) (h2 : InvariantLexLt v w) : InvariantLexLt u w := by
  rw [invariantLexLt_iff_invariantKey_lt] at *; exact lt_trans h1 h2

theorem invariantLexLt_irrefl (v : List ℚ) : ¬ InvariantLexLt v v := by
  rw [invariantLexLt_iff_invariantKey_lt]; exact lt_irrefl _

theorem invariantLexLe_trans {u v w : List ℚ} (h1 : InvariantLexLe u v) (h2 : InvariantLexLe v w) : InvariantLexLe u w := by
  rcases h1 with rfl | h1
  · exact h2
  rcases h2 with rfl | h2
  · exact Or.inr h1
  exact Or.inr (invariantLexLt_trans h1 h2)

theorem invariantLexLe_iff_invariantKey_le (v w : List ℚ) : InvariantLexLe v w ↔ invariantKey v ≤ invariantKey w := by
  unfold InvariantLexLe
  rw [invariantLexLt_iff_invariantKey_lt, le_iff_eq_or_lt]
  constructor
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl (invariantKey_injective h)
    · exact Or.inr h

theorem not_invariantLexLt_of_invariantLexLe {v w : List ℚ} (h : InvariantLexLe v w) : ¬ InvariantLexLt w v := by
  rw [invariantLexLe_iff_invariantKey_le] at h; rw [invariantLexLt_iff_invariantKey_lt]; exact not_lt.mpr h

theorem maxValueExists_holds {k E : Type u} [Field k] [Field E] [Algebra k E] (Good : CoverGoodness k E) : MaxValueExists Good := by
  intro _ _ _ K _ F X π V Y CS _ ρ n P _ Yi sys hs _ hnf

  have hmaxa : ∀ a, ∃ v, (∃ q : Ideal (sys.datum a).M, q.IsPrime ∧ RingHom.ker (sys.datum a).π ≤ q ∧
      (sys.datum a).Δ.invariantAt q = v) ∧ ∀ q : Ideal (sys.datum a).M, q.IsPrime → RingHom.ker (sys.datum a).π ≤ q →
      InvariantLexLe ((sys.datum a).Δ.invariantAt q) v := by
    intro a
    have hst := hs.1 a
    have hD : (sys.datum a).Δ.IsLieDatum := hst.1
    have hR : (sys.datum a).Δ.ideal ≤ RingHom.ker (sys.datum a).π := hst.2.2.2.2.2.2.1
    exact (AnyUniverse.invariantUpperSemicontinuous (sys.datum a).Δ hD).1 _ hR ⟨_, RingHom.ker_isPrime _, le_rfl⟩
  choose va hva using hmaxa

  simp only [StageSystem.AllFinished, not_forall] at hnf
  obtain ⟨a1, q1, hq1, hk1, hnf1⟩ := hnf

  obtain ⟨a0, -, ha0⟩ := Finset.exists_max_image Finset.univ (fun a => invariantKey (va a)) ⟨a1, Finset.mem_univ _⟩
  have hle : ∀ a, InvariantLexLe (va a) (va a0) := fun a => (invariantLexLe_iff_invariantKey_le _ _).2 (ha0 a (Finset.mem_univ _))
  have hIsMax : sys.IsMaxValue K (va a0) :=
    ⟨⟨a0, (hva a0).1⟩, fun a q hq hk => invariantLexLe_trans ((hva a).2 q hq hk) (hle a)⟩
  refine ⟨va a0, hIsMax, fun hfin => ?_⟩
  have hst := hs.1 a1
  have hD : (sys.datum a1).Δ.IsLieDatum := hst.1
  have hR : (sys.datum a1).Δ.ideal ≤ RingHom.ker (sys.datum a1).π := hst.2.2.2.2.2.2.1
  have hlt : InvariantLexLt (va a0) ((sys.datum a1).Δ.invariantAt q1) :=
    invariantLexLt_of_finished_of_not_finished n _ _ hfin hnf1 (one_le_of_mem_inv _ hD q1 hq1 (le_trans hR hk1))
  exact not_invariantLexLt_of_invariantLexLe (hIsMax.2 a1 q1 hq1 hk1) hlt

end Foliation.AllRanks.Global.Stages

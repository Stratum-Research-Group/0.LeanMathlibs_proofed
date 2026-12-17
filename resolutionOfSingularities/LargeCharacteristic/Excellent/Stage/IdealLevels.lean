import LargeCharacteristic.Excellent.Defs

noncomputable section

universe u

namespace LargeCharacteristic.Excellent

theorem ExcStageInvariant.idealLevels_eq_of_den {k : Type u} [Field k] {d : ℕ} (I : ExcStageInvariant k d)
    (O : Type u) [CommRing O] [Algebra k O] [IsLocalRing O]
    (hE : ExcLocal k d O) (i : ℕ) (a : ℝ)
    (ha : (i : ℝ) / I.den (I.inv O) < a) (ha' : a ≤ (i + 1 : ℝ) / I.den (I.inv O))
    (h1 : (i + 1 : ℝ) / I.den (I.inv O) ≤ 1) :
    I.ideal O a = I.ideal O ((i + 1 : ℝ) / I.den (I.inv O)) := by
  classical
  obtain ⟨m, e, f, x, Y, u, w, hL⟩ := I.lift O hE
  have hden := I.den_spec O hE m e f x Y u w hL
  have hDpos' := I.den_pos (I.inv O)
  generalize I.den (I.inv O) = D at ha ha' h1 hden hDpos' ⊢
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hDpos'
  have ha0 : 0 < a := lt_of_le_of_lt (by positivity) ha
  have hb0 : (0 : ℝ) < (i + 1 : ℝ) / D := by positivity
  rw [hL.2.2.2.2.1 a ha0 (ha'.trans h1), hL.2.2.2.2.1 _ hb0 h1]
  congr 1
  unfold weightedMonomialIdeal
  congr 1
  ext g
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun b => and_congr_left fun _ => ?_
  choose z hz using hden
  have hw : ∑ j, (b j : ℝ) * (w j : ℝ) = ((∑ j, (b j : ℤ) * z j : ℤ) : ℝ) / D := by
    rw [eq_div_iff hDpos.ne', Finset.sum_mul]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := congrArg (fun q : ℚ => (q : ℝ)) (hz j)
    push_cast at h
    rw [← h]
    ring
  rw [hw]
  constructor
  · intro h
    have h2 : (i : ℝ) < ((∑ j, (b j : ℤ) * z j : ℤ) : ℝ) := by
      have h3 := ha.trans_le h
      rwa [div_lt_div_iff_of_pos_right hDpos] at h3
    have h4 : ((i : ℤ) : ℝ) < ((∑ j, (b j : ℤ) * z j : ℤ) : ℝ) := by exact_mod_cast h2
    have h5 : (i : ℤ) + 1 ≤ ∑ j, (b j : ℤ) * z j := Int.cast_lt.1 h4
    have h6 : ((i : ℝ) + 1) ≤ ((∑ j, (b j : ℤ) * z j : ℤ) : ℝ) := by exact_mod_cast h5
    exact div_le_div_of_nonneg_right h6 hDpos.le
  · intro h
    exact ha'.trans h

end LargeCharacteristic.Excellent

end

import Foliation.AllRanks.Global.PrincipalizationRule.KollarPrincipalization

open AlgebraicGeometry CategoryTheory Limits Hironaka

universe u

namespace Foliation.AllRanks.Global.PrincipalizationRule

theorem eq_self_of_strictMono_of_map_eq (r : ℕ → ℕ) (n : ℕ)
    (hmono : ∀ i j, j ≤ n → i < j → r i < r j) (hn : r n = n) :
    ∀ j, j ≤ n → r j = j := by
  have hge : ∀ j, j ≤ n → j ≤ r j := by
    intro j
    induction j with
    | zero => intro _; exact Nat.zero_le _
    | succ j ih =>
      intro hj
      have h1 := ih (Nat.le_of_succ_le hj)
      have h2 := hmono j (j + 1) hj (Nat.lt_succ_self j)
      omega
  have hle : ∀ t, t ≤ n → r (n - t) + t ≤ n := by
    intro t
    induction t with
    | zero => intro _; simp [hn]
    | succ t ih =>
      intro ht
      have h1 := ih (Nat.le_of_succ_le ht)
      have h2 := hmono (n - (t + 1)) (n - t) (Nat.sub_le n t) (by omega)
      omega
  intro j hj
  have h1 := hge j hj
  have h2 := hle (n - j) (Nat.sub_le n j)
  have h3 : n - (n - j) = j := by omega
  rw [h3] at h2
  omega

theorem centers_nonempty_of_isPullbackSeq_id {X : Scheme.{u}} (S : BlowupSeq X)
    (h : IsPullbackSeq (𝟙 X) S S) :
    ∀ i, i < S.length → ((S.center i).support : Set (S.obj i)).Nonempty := by
  obtain ⟨r, e, h1, h2, h3, h4, -, -, -⟩ := h
  intro i hi
  have hr : r i = i := eq_self_of_strictMono_of_map_eq r S.length h2 h3 i hi.le
  obtain ⟨x, hx⟩ := (h4 i hi).mpr ⟨i, hi, hr⟩
  refine ⟨(pullback.snd (𝟙 X) (S.structMap i)).base x, ?_⟩
  rw [Scheme.IdealSheafData.support_comap] at hx
  exact hx

theorem kollarMarkedSeq_centers_nonempty (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] [LocallyOfFiniteType p] [QuasiCompact p]
    (I : X.IdealSheafData) (hI : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor I) :
    ∀ i, i < (kollarMarkedSeq k X p I hI).toBlowupSeq.length →
      (((kollarMarkedSeq k X p I hI).toBlowupSeq.center i).support : Set ((kollarMarkedSeq k X p I hI).toBlowupSeq.obj i)).Nonempty := by
  have hcomap : I.comap (𝟙 X) = I := Scheme.IdealSheafData.comap_id I
  have hI' : NonzeroOnComponents (I.comap (𝟙 X)) := by
    rw [hcomap]; exact effectiveCartierNoComponent X I hI
  have hP := isPrincAlg_kollarPrincipalization.smooth_pullback k X p I
    (effectiveCartierNoComponent X I hI) [] (isSNCPosition_nil p) X p (𝟙 X)
    (Category.id_comp p) hI' (isSNCPosition_nil p)
  have gen : ∀ (J : X.IdealSheafData) (hJ : NonzeroOnComponents J)
      (hEJ : IsSNCPosition p ([] : List X.IdealSheafData)), J = I →
      IsPullbackSeq (𝟙 X) (kollarPrincipalization k X p J hJ [] hEJ).toBlowupSeq
        (kollarMarkedSeq k X p I hI).toBlowupSeq →
      IsPullbackSeq (𝟙 X) (kollarMarkedSeq k X p I hI).toBlowupSeq (kollarMarkedSeq k X p I hI).toBlowupSeq := by
    rintro J hJ hEJ rfl h
    exact h
  exact centers_nonempty_of_isPullbackSeq_id _ (gen _ hI' _ hcomap hP)

end Foliation.AllRanks.Global.PrincipalizationRule

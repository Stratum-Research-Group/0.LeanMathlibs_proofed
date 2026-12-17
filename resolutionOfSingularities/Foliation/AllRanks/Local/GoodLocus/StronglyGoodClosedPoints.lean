import Mathlib
import Foliation.AllRanks.Local.GoodLocus.NonStronglyGoodSpreading
import Foliation.AllRanks.Local.GoodLocus.NilpotentPencilSpecialization

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing Statement.RationalCharts Foliation.Statement

theorem nilpotentPencilSpecializes : NilpotentPencilSpecializes.{u} := fun _ _ _ _ _ _ _ φ hφ ψ _ _ Γ ξ hξ hN =>
  exists_isNilpotent_pencil_of_specialization φ hφ ψ Γ ξ hξ hN

theorem StronglyGoodLocus.notStronglyGoodSpreads : NotStronglyGoodSpreads.{u} := notStronglyGoodSpreads_of_nilpotentPencilSpecializes nilpotentPencilSpecializes

theorem StronglyGoodLocus.stronglyGoodConstantOnDenseOpen : StronglyGoodConstantOnDenseOpen.{u} := stronglyGoodConstantOnDenseOpen_of_nilpotentPencilSpecializes nilpotentPencilSpecializes

theorem stronglyGoodIffAtClosedPoints_of_constantOnDenseOpen (hL : StronglyGoodConstantOnDenseOpen.{u}) : StronglyGoodIffAtClosedPoints.{u} := by
  intro k _ _ _ B _ _ _ _ hreg TT hF hFin hI P hPp
  have : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := k)
  obtain ⟨g, hg, h1, h2⟩ := hL k B hreg TT hF hFin hI P
  refine ⟨g, hg, ⟨fun hP => ?_, fun ⟨M, hM, hPM, hgM, hSM⟩ => ?_⟩, ⟨fun hP => let ⟨h, hh, hall⟩ := h2 hP; ⟨h, hh, fun M _ hPM hgM hhM => hall M hPM hgM hhM⟩,
    fun ⟨h, hh, hall⟩ => ?_⟩⟩
  · obtain ⟨h, hh, hall⟩ := h2 hP
    obtain ⟨M, hM, hPM, hghM⟩ := exists_isMaximal_le_not_mem_of_isJacobsonRing P (h := g * h) (Ideal.IsPrime.mul_notMem hPp hg hh)
    exact ⟨M, hM, hPM, fun h' => hghM (Ideal.mul_mem_right _ _ h'),
      @hall M hM.isPrime hPM (fun h' => hghM (Ideal.mul_mem_right _ _ h')) (fun h' => hghM (Ideal.mul_mem_left _ _ h'))⟩
  · by_contra hnP
    exact @h1 hnP M hM.isPrime hPM hgM hSM
  · by_contra hnP
    obtain ⟨M, hM, hPM, hghM⟩ := exists_isMaximal_le_not_mem_of_isJacobsonRing P (h := g * h) (Ideal.IsPrime.mul_notMem hPp hg hh)
    exact @h1 hnP M hM.isPrime hPM (fun h' => hghM (Ideal.mul_mem_right _ _ h'))
      (@hall M hM hPM (fun h' => hghM (Ideal.mul_mem_right _ _ h')) (fun h' => hghM (Ideal.mul_mem_left _ _ h')))

theorem closedStronglyGoodPointsConstructible_of_constantOnDenseOpen (hL : StronglyGoodConstantOnDenseOpen.{u}) : ClosedStronglyGoodPointsConstructible.{u} := by
  intro k _ _ _ B _ _ _ _ hreg TT hF hFin hI
  classical
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have hlt : ∀ (J : Ideal B) (a : B), a ∉ J → J < J ⊔ Ideal.span {a} := fun J a ha =>
    lt_of_le_of_ne le_sup_left fun e => ha (by rw [e]; exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self a))
  have hle : ∀ (J M : Ideal B) (a : B), J ≤ M → a ∈ M → J ⊔ Ideal.span {a} ≤ M := fun J M a hJM haM =>
    sup_le hJM ((Ideal.span_singleton_le_iff_mem _).2 haM)
  have key : ∀ J : Ideal B, ∃ F : List (Ideal B × B),
      (∀ (M : Ideal B) [M.IsMaximal], ∀ x ∈ F, x.1 ≤ M → x.2 ∉ M → IsStronglyGood (localizeDerivationModule TT M)) ∧
      (∀ (M : Ideal B) [M.IsMaximal], J ≤ M → IsStronglyGood (localizeDerivationModule TT M) → ∃ x ∈ F, x.1 ≤ M ∧ x.2 ∉ M) := by
    intro J0
    induction J0 using WellFoundedGT.induction with | _ J ih => ?_
    by_cases hJt : J = ⊤
    · refine ⟨[], fun M _ x hx => by simp at hx, fun M hM hJM _ => ?_⟩
      exact absurd (top_le_iff.1 (hJt ▸ hJM)) hM.ne_top
    by_cases hJp : J.IsPrime
    · obtain ⟨g, hg, h1, h2⟩ := hL k B hreg TT hF hFin hI J
      by_cases hP : IsStronglyGood (localizeDerivationModule TT J)
      · obtain ⟨h, hh, hall⟩ := h2 hP
        have hgh : g * h ∉ J := Ideal.IsPrime.mul_notMem hJp hg hh
        obtain ⟨F, hs, hc⟩ := ih _ (hlt J _ hgh)
        refine ⟨(J, g * h) :: F, fun M _ x hx hxM hgx => ?_, fun M _ hJM hSM => ?_⟩
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact hall M hxM (fun h' => hgx (Ideal.mul_mem_right _ _ h')) (fun h' => hgx (Ideal.mul_mem_left _ _ h'))
          · exact hs M x hx hxM hgx
        · by_cases hghM : g * h ∈ M
          · obtain ⟨x, hx, h3⟩ := hc M (hle J M _ hJM hghM) hSM
            exact ⟨x, List.mem_cons_of_mem _ hx, h3⟩
          · exact ⟨(J, g * h), List.mem_cons_self, hJM, hghM⟩
      · obtain ⟨F, hs, hc⟩ := ih _ (hlt J g hg)
        refine ⟨F, hs, fun M _ hJM hSM => hc M (hle J M g hJM ?_) hSM⟩
        by_contra hgM
        exact h1 hP M hJM hgM hSM
    · obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b : B, a * b ∈ J ∧ a ∉ J ∧ b ∉ J := by
        rw [Ideal.isPrime_iff, not_and_or] at hJp
        rcases hJp with h | h
        · exact absurd hJt h
        · push_neg at h; exact h
      obtain ⟨F1, hs1, hc1⟩ := ih _ (hlt J a ha)
      obtain ⟨F2, hs2, hc2⟩ := ih _ (hlt J b hb)
      refine ⟨F1 ++ F2, fun M _ x hx => (List.mem_append.1 hx).elim (hs1 M x) (hs2 M x), fun M hM hJM hSM => ?_⟩
      rcases hM.isPrime.mem_or_mem (hJM hab) with haM | hbM
      · obtain ⟨x, hx, h3⟩ := hc1 M (hle J M a hJM haM) hSM
        exact ⟨x, List.mem_append_left _ hx, h3⟩
      · obtain ⟨x, hx, h3⟩ := hc2 M (hle J M b hJM hbM) hSM
        exact ⟨x, List.mem_append_right _ hx, h3⟩
  obtain ⟨F, hs, hc⟩ := key ⊥
  refine ⟨F.length, fun i => (F.get i).1, fun i => (F.get i).2, fun M _ => ⟨fun hSM => ?_, ?_⟩⟩
  · obtain ⟨x, hx, h1, h2⟩ := hc M bot_le hSM
    obtain ⟨i, rfl⟩ := List.get_of_mem hx
    exact ⟨i, h1, h2⟩
  · rintro ⟨i, hi, hgi⟩
    exact hs M _ (List.get_mem F i) hi hgi

theorem StronglyGoodLocus.stronglyGoodIffAtClosedPoints : StronglyGoodIffAtClosedPoints.{u} := stronglyGoodIffAtClosedPoints_of_constantOnDenseOpen StronglyGoodLocus.stronglyGoodConstantOnDenseOpen

theorem StronglyGoodLocus.closedStronglyGoodPointsConstructible : ClosedStronglyGoodPointsConstructible.{u} := closedStronglyGoodPointsConstructible_of_constantOnDenseOpen StronglyGoodLocus.stronglyGoodConstantOnDenseOpen

end Foliation.AllRanks.Local.GoodLocus

namespace Foliation.AllRanks.Local.GoodLocus

theorem stronglyGoodConstantOnDenseOpen : StronglyGoodConstantOnDenseOpen.{u} := StronglyGoodLocus.stronglyGoodConstantOnDenseOpen

theorem notStronglyGoodSpreads : NotStronglyGoodSpreads.{u} := StronglyGoodLocus.notStronglyGoodSpreads

theorem stronglyGoodIffAtClosedPoints : StronglyGoodIffAtClosedPoints.{u} := StronglyGoodLocus.stronglyGoodIffAtClosedPoints

theorem closedStronglyGoodPointsConstructible : ClosedStronglyGoodPointsConstructible.{u} := StronglyGoodLocus.closedStronglyGoodPointsConstructible

end Foliation.AllRanks.Local.GoodLocus

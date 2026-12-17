import LargeCharacteristic.Stage.PhaseOneA
import LargeCharacteristic.Stage.GradedLocal

noncomputable section

universe u

namespace LargeCharacteristic

variable {k : Type u} [Field k] {d : ℕ} (I : StageInvariant k d)
variable {R : Type u} [CommRing R] [Algebra k R] {r : ℕ} (st : AffineStage R r)

def phaseOneEnd_evenGroup (q : Ideal st.algebra) : AddSubgroup (Fin r → ℤ) where
  carrier := {l | ∀ j, st.tauElem j ∈ q → Even (l j)}
  zero_mem' := fun j _ => by simp
  add_mem' := fun {a b} ha hb j hj => by simpa using (ha j hj).add (hb j hj)
  neg_mem' := fun {a} ha j hj => by simpa using (ha j hj).neg

theorem phaseOneEnd_S6 [IsNoetherianRing R] (hS1 : st.S1) (hS5 : st.S5)
    (hEFT : ∀ (q : Ideal st.algebra) [q.IsPrime], st.IsPoint q →
      EFTLocal k d (Localization.AtPrime q))
    (hmu : ∀ (q : Ideal st.algebra) [q.IsPrime], st.IsPoint q →
      I.mu (Localization.AtPrime q) = 1) : st.S6 := by
  classical
  intro q _ hq
  have hE := hEFT q hq
  have : IsDomain (Localization.AtPrime q) := hE.isDomain
  refine ⟨(I.reg _ hE).1 (hmu q hq), ?_⟩
  intro a hsum j hj
  set L := phaseOneEnd_evenGroup st q with hLdef
  have hL : degreeGroup q ≤ L := fun l hl j hj =>
    phaseOne_degreeGroup_even st hS5 q hq j hj l hl
  set J := Finset.univ.filter (fun j => st.tauElem j ∈ q) with hJ
  let c : Fin r → (Fin r → ℤ) ⧸ L := fun j => QuotientAddGroup.mk (Pi.single j 1)
  have hc : ∀ i ∈ J, ∀ i' ∈ J, c i = c i' → i = i' := by
    intro i hi i' hi' h
    by_contra hne
    have hmem : Pi.single i (1 : ℤ) - Pi.single i' 1 ∈ L := by
      have := (QuotientAddGroup.eq (s := L)).1 h.symm
      simpa [sub_eq_neg_add] using this
    have hiq : st.tauElem i ∈ q := (Finset.mem_filter.1 hi).2
    have := hmem i hiq
    simp [hne] at this
  let y : (Fin r → ℤ) ⧸ L → Localization.AtPrime q := fun cc =>
    ∑ i ∈ J.filter (fun i => c i = cc), a i * algebraMap st.algebra (Localization.AtPrime q) (st.tauElem i)
  have hsumy : ∑ cc ∈ J.image c, y cc =
      ∑ i ∈ J, a i * algebraMap st.algebra (Localization.AtPrime q) (st.tauElem i) :=
    Finset.sum_image' _ (fun _ _ => rfl)
  have hy : ∀ cc ∈ J.image c, y cc ∈ Ideal.span {x | ∃ h : st.algebra, h ∈ q ∧ ∃ l,
      (h : Laurent R r).IsHomogeneousOfDegree l ∧
        (QuotientAddGroup.mk l : (Fin r → ℤ) ⧸ L) = cc ∧
          algebraMap st.algebra (Localization.AtPrime q) h = x} := by
    intro cc _
    refine Ideal.sum_mem _ fun i hi => Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
    obtain ⟨hiJ, hci⟩ := Finset.mem_filter.1 hi
    exact ⟨st.tauElem i, (Finset.mem_filter.1 hiJ).2, Pi.single i 1,
      Laurent.monomial_isHomogeneousOfDegree _ _, hci, rfl⟩
  have hjJ : j ∈ J := Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩
  have hall := mem_maximalIdeal_sq_of_sum_mem (st.algebra_isGraded) q hq.2.1 L hL (J.image c) y hy
    (by rw [hsumy]; exact hsum) (c j) (Finset.mem_image_of_mem _ hjJ)
  have hyj : y (c j) = a j * algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j) := by
    have : J.filter (fun i => c i = c j) = {j} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => hc i h.1 j hjJ h.2, fun h => by subst h; exact ⟨hjJ, rfl⟩⟩
    simp only [y, this, Finset.sum_singleton]
  rw [hyj] at hall
  by_contra hnot
  have hu : IsUnit (a j) := (IsLocalRing.mem_maximalIdeal _ |>.not.1 hnot) |> not_not.1
  apply phaseOne_tau_notMem_sq st hS1 hS5 q hq j hj
  obtain ⟨v, hv⟩ := hu
  have : algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j) =
      (↑v⁻¹ : Localization.AtPrime q) * (a j * algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j)) := by
    rw [← hv, ← mul_assoc, Units.inv_mul, one_mul]
  rw [this]
  exact Ideal.mul_mem_left _ _ hall

end LargeCharacteristic

end

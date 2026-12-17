import Desingularization.SemistableReduction.LevelModels.PolytopeMonoid.WeylFinsetCone

open scoped BigOperators

namespace Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids

theorem weyl_indexed_cone.mem_univ_eq_true.{u_1} {α : Type u_1} [Fintype α] (x : α) :
    (x ∈ (Finset.univ : Finset α)) = True :=
  eq_true (Finset.mem_univ x)

theorem weyl_indexed_cone {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (gf : ι → Fin n → ℚ) : ∃ U : Finset (Fin n → ℚ), ∀ x : Fin n → ℚ,
    (∃ l : ι → ℚ, (∀ g, 0 ≤ l g) ∧ ∑ g, l g • gf g = x) ↔ ∀ u ∈ U, 0 ≤ ∑ i, u i * x i := by
  classical
  let pos : ι → Fin n ⊕ ι → ℚ := fun g => Pi.single (Sum.inr g) 1
  let eqf : Fin n → Fin n ⊕ ι → ℚ := fun i j => Sum.elim (fun i' => if i' = i then 1 else 0) (fun g : ι => -(gf g i)) j
  let A : Finset (Fin n ⊕ ι → ℚ) := (Finset.univ.image pos ∪ Finset.univ.image eqf) ∪ Finset.univ.image (fun i => -eqf i)
  obtain ⟨B, -, hBe⟩ := exists_fourierMotzkin_elimination (Finset.univ.image (Sum.inr : ι → Fin n ⊕ ι)) A
  have hdotE : ∀ (i : Fin n) (w : Fin n ⊕ ι → ℚ), dotProduct (eqf i) w = w (Sum.inl i) - ∑ g, gf g i * w (Sum.inr g) := by
    intro i w
    simp only [dotProduct, eqf, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, neg_mul, Finset.sum_neg_distrib]
    ring
  have hdotN : ∀ (i : Fin n) (w : Fin n ⊕ ι → ℚ), dotProduct (-eqf i) w = -dotProduct (eqf i) w := by
    intro i w; simp only [dotProduct, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  have hdotP : ∀ (g : ι) (w : Fin n ⊕ ι → ℚ), dotProduct (pos g) w = w (Sum.inr g) := by
    intro g w
    simp only [dotProduct, pos]
    rw [Finset.sum_eq_single (Sum.inr g)]
    · simp
    · intro j _ hj; simp [Pi.single_apply, hj]
    · simp
  refine ⟨B.image (fun b i => b (Sum.inl i)), fun x => ?_⟩
  have hz : ∀ b ∈ B, dotProduct b (Sum.elim x 0) = ∑ i, b (Sum.inl i) * x i := by
    intro b _
    simp [dotProduct, Fintype.sum_sum_type]
  have hU : (∀ u ∈ B.image (fun b i => b (Sum.inl i)), 0 ≤ ∑ i, u i * x i) ↔ ∀ b ∈ B, 0 ≤ dotProduct b (Sum.elim x 0) := by
    constructor
    · intro h b hb; rw [hz b hb]; exact h _ (Finset.mem_image_of_mem _ hb)
    · intro h u hu
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hu
      rw [← hz b hb]; exact h b hb
  rw [hU, ← hBe]
  constructor
  · rintro ⟨l, hl, hx⟩
    have hcomp : ∀ i, x i = ∑ g, gf g i * l g := by
      intro i
      rw [← hx, Finset.sum_apply]
      refine Finset.sum_congr rfl fun g _ => ?_
      simp [mul_comm]
    refine ⟨Sum.elim x l, fun i hi => ?_, fun a ha => ?_⟩
    · rcases i with i | g
      · rfl
      · exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ g)) hi
    · rcases Finset.mem_union.1 ha with ha | ha
      · rcases Finset.mem_union.1 ha with ha | ha
        · obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 ha
          rw [hdotP]; exact hl g
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
          rw [hdotE]; simp [hcomp i]
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
        rw [hdotN, hdotE]; simp [hcomp i]
  · rintro ⟨w, hw, hA⟩
    refine ⟨fun g => w (Sum.inr g), fun g => ?_, ?_⟩
    · have := hA (pos g) (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
      rwa [hdotP] at this
    · funext i
      have h1 := hA (eqf i) (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
      have h2 := hA (-eqf i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      rw [hdotN, hdotE] at h2
      rw [hdotE] at h1
      have hwi : w (Sum.inl i) = x i := hw (Sum.inl i) (by simp)
      rw [Finset.sum_apply]
      have : ∑ g, w (Sum.inr g) • gf g i = ∑ g, gf g i * w (Sum.inr g) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        simp [mul_comm]
      simp only [Pi.smul_apply] at this ⊢
      rw [this]
      linarith

theorem exists_nat_mul_eq_of_nonneg {ι : Type*} [Fintype ι] (l : ι → ℚ) (hl : ∀ i, 0 ≤ l i) :
    ∃ D : ℕ, 0 < D ∧ ∃ μ : ι → ℕ, ∀ i, (μ i : ℚ) = D * l i := by
  classical
  refine ⟨∏ i, (l i).den, Finset.prod_pos fun i _ => (l i).pos, ?_⟩
  have hR : ∀ i, ∃ R : ℕ, ∏ j, (l j).den = (l i).den * R := fun i =>
    Finset.dvd_prod_of_mem (fun j => (l j).den) (Finset.mem_univ i)
  choose R hR using hR
  refine ⟨fun i => ((R i : ℤ) * (l i).num).toNat, fun i => ?_⟩
  have hnn : 0 ≤ (R i : ℤ) * (l i).num := mul_nonneg (Nat.cast_nonneg _) (Rat.num_nonneg.2 (hl i))
  have e1 : (((R i : ℤ) * (l i).num).toNat : ℚ) = ((R i : ℤ) * (l i).num : ℤ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
  rw [e1, hR i]
  push_cast
  rw [← Rat.den_mul_eq_num (l i)]
  ring

end Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids

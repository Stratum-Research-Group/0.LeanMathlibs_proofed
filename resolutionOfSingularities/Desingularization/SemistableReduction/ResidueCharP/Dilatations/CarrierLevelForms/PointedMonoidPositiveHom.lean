import Desingularization.SemistableReduction.LevelModels.PolytopeMonoid.WeylIndexedCone

open scoped BigOperators
noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation
open Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids

theorem exists_pos_mul_eq_intCast {n : ℕ} (W : Fin n → ℚ) : ∃ D : ℚ, 0 < D ∧ ∃ w : Fin n → ℤ, ∀ i, (w i : ℚ) = D * W i := by
  classical
  refine ⟨(∏ i, ((W i).den : ℚ)), Finset.prod_pos fun i _ => by exact_mod_cast (W i).pos,
    fun i => (W i).num * ∏ i' ∈ Finset.univ.erase i, ((W i').den : ℤ), fun i => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun i => ((W i).den : ℚ)) (Finset.mem_univ i)]
  push_cast
  have h := Rat.mul_den_eq_num (W i)
  rw [← h]
  ring

theorem exists_addMonoidHom_pos_of_pointed {r l : ℕ} (q : Fin l → ℤ × (Fin r → ℤ))
    (hpt : ∀ μ : Fin l → ℕ, ∑ k, μ k • q k = 0 → ∀ k, μ k = 0) :
    ∃ ℓ0 : ℤ × (Fin r → ℤ) →+ ℤ, ∀ k, 0 < ℓ0 (q k) := by
  classical
  let G : Fin l → Fin (r + 1) → ℚ := fun k => Fin.cons ((q k).1 : ℚ) (fun i => ((q k).2 i : ℚ))
  obtain ⟨U, hU⟩ := weyl_indexed_cone G
  have hUG : ∀ u ∈ U, ∀ j, 0 ≤ ∑ i, u i * G j i := fun u hu j =>
    (hU (G j)).1 ⟨Pi.single j 1, fun g => by by_cases h : g = j <;> simp [h], by simp [Pi.single_apply, ite_smul]⟩ u hu
  have hUk : ∀ k, ∃ u ∈ U, 0 < ∑ i, u i * G k i := fun k => by
    by_contra hne
    push Not at hne
    have hneg : ∀ u ∈ U, 0 ≤ ∑ i, u i * (-G k) i := fun u hu => by
      have := hne u hu
      simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
      linarith
    obtain ⟨lam, hl0, hlsum⟩ := (hU (-G k)).2 hneg
    obtain ⟨D, hD, μ, hμ⟩ := exists_nat_mul_eq_of_nonneg lam hl0
    have hQ : ∀ c, ∑ g, (μ g : ℚ) * G g c + (D : ℚ) * G k c = 0 := fun c => by
      have h := congrFun hlsum c
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at h
      simp only [hμ, mul_assoc, ← Finset.mul_sum, h]
      ring
    have hsum2 : ∑ g, μ g • q g + D • q k = 0 := by
      apply Prod.ext
      · have h0 := hQ 0
        simp only [G, Fin.cons_zero] at h0
        have e : ((∑ g, μ g • q g + D • q k).1 : ℤ) = ∑ g, (μ g : ℤ) * (q g).1 + (D : ℤ) * (q k).1 := by
          simp [Prod.fst_sum, nsmul_eq_mul]
        rw [e]
        exact_mod_cast h0
      · funext i
        have h0 := hQ i.succ
        simp only [G, Fin.cons_succ] at h0
        have e : ((∑ g, μ g • q g + D • q k).2 i : ℤ) = ∑ g, (μ g : ℤ) * (q g).2 i + (D : ℤ) * (q k).2 i := by
          simp [Prod.snd_sum, Finset.sum_apply, nsmul_eq_mul]
        rw [e]
        exact_mod_cast h0
    have hsum : ∑ g, (μ g + if g = k then D else 0) • q g = 0 := by
      rw [← hsum2]
      simp [add_smul, Finset.sum_add_distrib, ite_smul]
    have := hpt _ hsum k
    simp at this
    omega
  choose u hu hpos using hUk
  obtain ⟨D, hD, w, hw⟩ := exists_pos_mul_eq_intCast (∑ k, u k)
  let ℓ0 : ℤ × (Fin r → ℤ) →+ ℤ :=
    { toFun := fun x => w 0 * x.1 + ∑ i, w i.succ * x.2 i
      map_zero' := by simp
      map_add' := fun x y => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring }
  refine ⟨ℓ0, fun j => ?_⟩
  have hcast : ((ℓ0 (q j) : ℤ) : ℚ) = D * ∑ k, ∑ i, u k i * G j i := by
    show ((w 0 * (q j).1 + ∑ i, w i.succ * (q j).2 i : ℤ) : ℚ) = _
    push_cast
    simp only [hw, Finset.sum_apply]
    rw [Finset.sum_comm, Fin.sum_univ_succ]
    simp only [G, Fin.cons_zero, Fin.cons_succ, Finset.mul_sum, Finset.sum_mul, mul_add, mul_assoc]
  have hge : u j ∈ U → ∑ i, u j i * G j i ≤ ∑ k, ∑ i, u k i * G j i := fun _ =>
    Finset.single_le_sum (f := fun k => ∑ i, u k i * G j i) (fun k _ => hUG _ (hu k) j) (Finset.mem_univ j)
  have : (0 : ℚ) < ((ℓ0 (q j) : ℤ) : ℚ) := by
    rw [hcast]
    exact mul_pos hD (lt_of_lt_of_le (hpos j) (hge (hu j)))
  exact_mod_cast this

end Desingularization.SemistableReduction.LevelIdeals.Dilatation

import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.FaceLatticeConditions
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem unitFaceCharacter : ExistsCharacterOfQuasiMultiplicative.{u} := by
  intro G _ C r' Q χ hcl hmul
  classical
  let π : G →* G ⧸ C := QuotientGroup.mk' C
  have hm : ∀ b ∈ Q, ∀ b' ∈ Q, π (χ (b + b')) = π (χ b) * π (χ b') := by
    intro b hb b' hb'
    obtain ⟨c, hc, h⟩ := hmul b hb b' hb'
    have hc1 : π c = 1 := (QuotientGroup.eq_one_iff c).2 hc
    rw [h, map_mul, map_mul, hc1, one_mul]
  have h0 : π (χ 0) = 1 := by
    have h := hm 0 Q.zero_mem 0 Q.zero_mem
    rw [add_zero] at h
    exact mul_left_cancel (a := π (χ 0)) (h.symm.trans (mul_one _).symm)
  have hdiff : ∀ v : Fin r' → ℤ, ∃ x ∈ Q, ∃ y ∈ Q, v = x - y := by
    intro v
    have hv : v ∈ AddSubgroup.closure (Q : Set (Fin r' → ℤ)) := hcl ▸ AddSubgroup.mem_top v
    induction hv using AddSubgroup.closure_induction with
    | mem x hx => exact ⟨x, hx, 0, Q.zero_mem, by simp⟩
    | zero => exact ⟨0, Q.zero_mem, 0, Q.zero_mem, by simp⟩
    | add v w _ _ hv hw =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hv
      obtain ⟨x', hx', y', hy', rfl⟩ := hw
      exact ⟨x + x', Q.add_mem hx hx', y + y', Q.add_mem hy hy', by abel⟩
    | neg v _ hv =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hv
      exact ⟨y, hy, x, hx, by abel⟩
  choose X hX Y hY hXY using hdiff
  have hwd : ∀ x ∈ Q, ∀ y ∈ Q, ∀ x' ∈ Q, ∀ y' ∈ Q, x - y = x' - y' →
      π (χ x) / π (χ y) = π (χ x') / π (χ y') := by
    intro x hx y hy x' hx' y' hy' h
    rw [sub_eq_sub_iff_add_eq_add] at h
    rw [div_eq_div_iff_mul_eq_mul, ← hm _ hx _ hy', ← hm _ hx' _ hy, h]
  let Ψ : (Fin r' → ℤ) → G ⧸ C := fun v => π (χ (X v)) / π (χ (Y v))
  have hΨQ : ∀ a ∈ Q, Ψ a = π (χ a) := by
    intro a ha
    show π (χ (X a)) / π (χ (Y a)) = _
    rw [hwd _ (hX a) _ (hY a) a ha 0 Q.zero_mem (by rw [← hXY, sub_zero]), h0, div_one]
  have hΨadd : ∀ v w, Ψ (v + w) = Ψ v * Ψ w := by
    intro v w
    have hs : X (v + w) - Y (v + w) = (X v + X w) - (Y v + Y w) := by
      linear_combination hXY v + hXY w - hXY (v + w)
    show π (χ (X (v + w))) / π (χ (Y (v + w))) = _
    rw [hwd _ (hX _) _ (hY _) _ (Q.add_mem (hX v) (hX w)) _ (Q.add_mem (hY v) (hY w)) hs,
      hm _ (hX v) _ (hX w), hm _ (hY v) _ (hY w), div_mul_div_comm]
  let Ψa : (Fin r' → ℤ) →+ Additive (G ⧸ C) :=
    { toFun := fun v => Additive.ofMul (Ψ v)
      map_zero' := by
        show Additive.ofMul (Ψ 0) = 0
        rw [hΨQ 0 Q.zero_mem, h0]; rfl
      map_add' := fun v w => by
        show Additive.ofMul (Ψ (v + w)) = Additive.ofMul (Ψ v) + Additive.ofMul (Ψ w)
        rw [hΨadd]; rfl }
  let ei : Fin r' → Fin r' → ℤ := fun i j => if i = j then 1 else 0
  refine ⟨fun i => χ (X (ei i)) / χ (Y (ei i)), fun b hb => ?_⟩
  have hsum := LinearMap.pi_apply_eq_sum_univ Ψa.toIntLinearMap b
  have hprod : π (χ b) = ∏ i, π (χ (X (ei i)) / χ (Y (ei i))) ^ b i := by
    rw [← hΨQ b hb]
    have : Additive.toMul (Ψa b) = Additive.toMul (∑ i, b i • Ψa (ei i)) :=
      congrArg Additive.toMul hsum
    rw [toMul_sum] at this
    refine this.trans (Finset.prod_congr rfl fun i _ => ?_)
    rw [toMul_zsmul, map_div]
    rfl
  refine ⟨χ b * (∏ i, (χ (X (ei i)) / χ (Y (ei i))) ^ b i)⁻¹, ?_, by rw [inv_mul_cancel_right]⟩
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  change π (χ b) * (π (∏ i, (χ (X (ei i)) / χ (Y (ei i))) ^ b i))⁻¹ = 1
  rw [map_prod, hprod, mul_inv_eq_one]
  exact Finset.prod_congr rfl fun i _ => by rw [map_zpow]

end Desingularization.SemistableReduction.LevelIdeals

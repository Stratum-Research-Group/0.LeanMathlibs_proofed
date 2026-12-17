import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

structure IsFace {r : ℕ} (Q' : AddSubmonoid (Fin r → ℤ)) (F' : Set (Fin r → ℤ)) : Prop where
  sub : F' ⊆ Q'
  zero : (0 : Fin r → ℤ) ∈ F'
  add : ∀ a ∈ Q', ∀ b ∈ Q', a + b ∈ F' ↔ a ∈ F' ∧ b ∈ F'

variable {r : ℕ}

theorem IsFace.add_mem {Q' : AddSubmonoid (Fin r → ℤ)} {F' : Set (Fin r → ℤ)} (hF : IsFace Q' F') {a b : Fin r → ℤ}
    (ha : a ∈ F') (hb : b ∈ F') : a + b ∈ F' :=
  (hF.add a (hF.sub ha) b (hF.sub hb)).2 ⟨ha, hb⟩

theorem IsFace.nsmul_mem {Q' : AddSubmonoid (Fin r → ℤ)} {F' : Set (Fin r → ℤ)} (hF : IsFace Q' F') {a : Fin r → ℤ}
    (ha : a ∈ F') (n : ℕ) : n • a ∈ F' := by
  induction n with
  | zero => rw [zero_smul]; exact hF.zero
  | succ m ih => rw [succ_nsmul]; exact hF.add_mem ih ha

theorem IsFace.inter_of_le {Q Q' : AddSubmonoid (Fin r → ℤ)} {F' : Set (Fin r → ℤ)} (hF : IsFace Q' F') (hQQ' : Q ≤ Q') :
    IsFace Q {q | q ∈ Q ∧ q ∈ F'} where
  sub := fun _ h => h.1
  zero := ⟨Q.zero_mem, hF.zero⟩
  add := fun a ha b hb => by
    constructor
    · rintro ⟨-, h⟩
      have := (hF.add a (hQQ' ha) b (hQQ' hb)).1 h
      exact ⟨⟨ha, this.1⟩, ⟨hb, this.2⟩⟩
    · rintro ⟨⟨-, h1⟩, ⟨-, h2⟩⟩
      exact ⟨Q.add_mem ha hb, hF.add_mem h1 h2⟩

theorem exists_eq_sub_of_mem_span {Q' : AddSubmonoid (Fin r → ℤ)} {F' : Set (Fin r → ℤ)} (hF : IsFace Q' F') {x : Fin r → ℤ}
    (hx : x ∈ Submodule.span ℤ F') : ∃ a ∈ F', ∃ b ∈ F', x = a - b := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact ⟨y, hy, 0, hF.zero, by simp⟩
  | zero => exact ⟨0, hF.zero, 0, hF.zero, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hy
    obtain ⟨a', ha', b', hb', rfl⟩ := hz
    exact ⟨a + a', hF.add_mem ha ha', b + b', hF.add_mem hb hb', by abel⟩
  | smul n y _ hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hy
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · refine ⟨m • a, hF.nsmul_mem ha _, m • b, hF.nsmul_mem hb _, ?_⟩
      rw [smul_sub, natCast_zsmul, natCast_zsmul]
    · refine ⟨m • b, hF.nsmul_mem hb _, m • a, hF.nsmul_mem ha _, ?_⟩
      rw [smul_sub, neg_smul, neg_smul, natCast_zsmul, natCast_zsmul]; abel

theorem mem_span_inter_of_nsmul_mem {Q Q' : AddSubmonoid (Fin r → ℤ)} {F' : Set (Fin r → ℤ)} (hF : IsFace Q' F') (hQQ' : Q ≤ Q')
    (hsat : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q) {x : Fin r → ℤ} (hx : x ∈ Submodule.span ℤ F') {m : ℕ}
    (hm : 0 < m) (hmx : m • x ∈ Submodule.span ℤ {q | q ∈ Q ∧ q ∈ F'}) :
    x ∈ Submodule.span ℤ {q | q ∈ Q ∧ q ∈ F'} := by
  have hF1 := hF.inter_of_le hQQ'
  obtain ⟨f, hf, g, hg, hfg⟩ := exists_eq_sub_of_mem_span hF1 hmx
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_eq_sub_of_mem_span hF hx
  have hy : m • (a - b + g) = f + (m - 1) • g := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [smul_add, hfg, Nat.add_sub_cancel, succ_nsmul]; abel
  have hyF1 : m • (a - b + g) ∈ {q | q ∈ Q ∧ q ∈ F'} := by
    rw [hy]; exact hF1.add_mem hf (hF1.nsmul_mem hg _)
  have hyQ : a - b + g ∈ Q := hsat _ m hm hyF1.1
  have hyF : a - b + g ∈ F' := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have h2 := hyF1.2
    rw [succ_nsmul] at h2
    exact ((hF.add _ (hQQ' (nsmul_mem hyQ m')) _ (hQQ' hyQ)).1 h2).2
  have : a - b = (a - b + g) - g := by abel
  rw [this]
  exact Submodule.sub_mem _ (Submodule.subset_span ⟨hyQ, hyF⟩) (Submodule.subset_span hg)

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace

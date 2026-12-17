import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.ValuationBalls.ValuationRingData
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.DerivationBases.AdaptedBasis
open scoped NNReal
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Tilting Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower

theorem exists_dependent_sequence {S : ℕ → Type*} (s₀ : S 0) (R : ∀ N, S N → S (N + 1) → Prop)
    (h : ∀ N s, ∃ s', R N s s') : ∃ f : ∀ N, S N, f 0 = s₀ ∧ ∀ N, R N (f N) (f (N + 1)) := by
  choose g hg using h
  exact ⟨fun N => Nat.rec s₀ g N, rfl, fun N => hg N _⟩

noncomputable def semistableExtension (p : ℕ) (E : ℝ≥0) : ℕ → ℝ≥0
  | 0 => E
  | N + 1 => semistableExtension p E N ^ ((p : ℝ)⁻¹)

theorem towerField_succ_pow {p : ℕ} (hp : p ≠ 0) (E : ℝ≥0) (N : ℕ) : semistableExtension p E (N + 1) ^ p = semistableExtension p E N :=
  NNReal.rpow_inv_natCast_pow _ hp

theorem towerField_bounds {p : ℕ} (hp : p ≠ 0) {E : ℝ≥0} (hE : 1 ≤ E) (N : ℕ) :
    1 ≤ semistableExtension p E N ∧ semistableExtension p E N ≤ E := by
  induction N with
  | zero => exact ⟨hE, le_rfl⟩
  | succ N ih =>
    have h1 : 1 ≤ semistableExtension p E (N + 1) := by
      rw [← one_le_pow_iff hp, towerField_succ_pow hp]
      exact ih.1
    refine ⟨h1, le_trans ?_ ih.2⟩
    rw [← towerField_succ_pow hp E N]
    exact le_self_pow₀ h1 hp

theorem exists_towerField_of_dependent_sequence : towerOfSemistable.{u} := by
  intro p hp k Ω _ _ _ w _ L n τb E d₀ B₀ G₀ hsm H1 H2
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hroot : ∀ N i, tauPow τb (N + 1) i ^ p = tauPow τb N i := by
    intro N i
    have := congrArg (fun z : integers w => (z : Ω)) (root_succ_pow N (τb i))
    simpa [tauPow] using this
  have hsmN : ∀ N, semistableExtension p E N ^ constantSeq p n * tiltToQuotient p w < 1 := by
    intro N
    refine lt_of_le_of_lt ?_ hsm
    have := (towerField_bounds hp0 G₀.one_le N).2
    gcongr
  obtain ⟨f, hf0, hf⟩ := exists_dependent_sequence
    (S := fun N => {d : Fin n → Derivation k (level L τb N) (level L τb N) //
      GoodBasisData w (level L τb N) (tauPow τb N) (semistableExtension p E N) d ∧
      GoodFrame w (level L τb N) (tauPow τb N) (semistableExtension p E N) d})
    ⟨d₀, B₀, G₀⟩
    (fun N s s' => denseGenerationOf w p (level L τb N) (tauPow τb N) (tauPow τb (N + 1)) (semistableExtension p E N)
      (semistableExtension p E (N + 1)) s.1 s'.1)
    (fun N s => by
      obtain ⟨d₁, h1, h2, h3⟩ :=
        (H1 _ _ _ _ s.1 s.2.1 (hroot N) (hsmN N)).2.2 _ (towerField_succ_pow hp0 E N)
      exact ⟨⟨d₁, H2 _ _ _ _ _ s.1 d₁ s.2.1 (hroot N) h1, h1⟩, h1, h2, h3⟩)
  refine ⟨semistableExtension p E, fun N => (f N).1, congrArg Subtype.val hf0, hsm, rfl, towerField_succ_pow hp0 E,
    fun N => (f N).2.2,
    fun N => (H1 _ _ _ _ (f N).1 (f N).2.1 (hroot N) (hsmN N)).1,
    fun N => (H1 _ _ _ _ (f N).1 (f N).2.1 (hroot N) (hsmN N)).2.1, hf⟩

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower

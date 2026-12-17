import LargeCharacteristic.Stage.Chain

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

namespace LargeCharacteristic

theorem exists_lastStage {k : Type u} [Field k] {p d : ℕ} [Fact p.Prime] [CharP k p] (I : StageInvariant k d) {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) (hX : ResolutionHypotheses d f) (U₀ : Set X)
    (II : X.IdealSheafData) (h : StageHypotheses U₀ II) :
    ∃ st : Stage X, st.IsLast U₀ II := by
  obtain ⟨st₁, -, h₁⟩ := exists_firstStage f hX h
  obtain ⟨st₂, h₂, hmu⟩ := phaseOne_reaches_end f I hX h st₁ h₁
  exact phaseTwo_reaches_last f hX h st₂ (isPhaseTwo_of_forall_ioMu_eq_one f I hX h st₂ h₂ hmu)

theorem exists_lastStage_top {k : Type u} [Field k] {p d : ℕ} [Fact p.Prime] [CharP k p] (I : StageInvariant k d)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) (hX : ResolutionHypotheses d f) (U₀ : Set X)
    (hreg : ∀ x ∈ U₀, IsRegularLocalRing (X.presheaf.stalk x))
    (hgen : ∀ x ∈ U₀, ∀ y : X, y ⤳ x → y ∈ U₀) :
    ∃ st : Stage X, st.IsLast U₀ ⊤ := by
  have hbot : ∀ x : X, x ∉ (⊤ : X.IdealSheafData).support := fun x => by
    simp only [Scheme.IdealSheafData.support_top]
    rw [← SetLike.mem_coe, TopologicalSpace.Closeds.coe_bot]
    exact Set.notMem_empty x
  exact exists_lastStage I f hX U₀ ⊤ ⟨hreg, fun x _ => hbot x, hgen, fun x _ => hbot x⟩

end LargeCharacteristic

end

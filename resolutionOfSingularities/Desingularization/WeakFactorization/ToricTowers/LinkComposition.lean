import Desingularization.WeakFactorization.ToricTowers.WallSideData
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem subalgebra_dominates_refl (R : Subalgebra k K) : _root_.Desingularization.LogRegularModels.Dominates R R := by
  unfold _root_.Desingularization.LogRegularModels.Dominates
  exact ⟨le_rfl, subset_rfl⟩

theorem subalgebra_dominates_trans {A B C : Subalgebra k K} (h1 : _root_.Desingularization.LogRegularModels.Dominates A B) (h2 : _root_.Desingularization.LogRegularModels.Dominates B C) : _root_.Desingularization.LogRegularModels.Dominates A C := by
  unfold _root_.Desingularization.LogRegularModels.Dominates at h1 h2 ⊢
  exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem blowup_point_dominates {W : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W J) :
    ∃ R0 ∈ W, _root_.Desingularization.LogRegularModels.Dominates R R0 := by
  unfold _root_.Desingularization.LogRegularModels.normalizedBlowup at h
  obtain ⟨R0, hR0, -, -, -, -, -, -, hd⟩ := h
  exact ⟨R0, hR0, hd⟩

theorem tower_point_dominates_base {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : MonomialTowers.BlowupTower X π) :
    ∀ q, ∀ R ∈ T.spaces q, ∃ R0 ∈ X, _root_.Desingularization.LogRegularModels.Dominates R R0 := by
  intro q
  induction q using Fin.induction with
  | zero =>
    intro R hR
    rw [T.space_zero] at hR
    exact ⟨R, hR, subalgebra_dominates_refl R⟩
  | succ i ih =>
    intro R hR
    rw [T.blowup i] at hR
    obtain ⟨R1, hR1, hd1⟩ := blowup_point_dominates hR
    obtain ⟨R0, hR0, hd0⟩ := ih R1 hR1
    exact ⟨R0, hR0, subalgebra_dominates_trans hd1 hd0⟩

def emptyTower (X : _root_.Desingularization.LogRegularModels.Model k K) (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K) : MonomialTowers.BlowupTower X π where
  length := 0
  spaces := fun _ => X
  divisors := fun _ => π
  centers := Fin.elim0
  space_zero := rfl
  divisor_zero := rfl
  blowup := fun i => i.elim0
  boundary := fun i => i.elim0
  permissible := fun i => i.elim0

theorem resolvedModel_spec_of_ok {L : Type u} [Field L] [Algebra k L] {S : WallSideData k K L} (h : S.Admissible) :
    IsChamberResolution S.fieldMap S.chamber S.restrictedSpace S.restrictedDivisor := by
  unfold WallSideData.Admissible at h
  exact h.2.2.2.2.2.1

end

section
variable (k : Type u) [Field k] [PerfectField k]

theorem exists_tower_after_rounds (hS : InitialToric k) (hH : LevelStep' k) (K L : Type u) [Field K] [Algebra k K] [Field L]
    [Algebra k L] (S : WallSideData k K L) (hOK : S.Admissible) (hIdl : _root_.Desingularization.LogRegularModels.IsCoherentIdeal S.baseSpace S.centerIdeal) (hVar : _root_.Desingularization.LogRegularModels.IsNormalVariety S.baseSpace)
    (hReg : IsRegularSpace S.restrictedSpace) :
    ∀ r, r ≤ S.weights.card → ∃ T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor, (∀ q, IsRegularSpace (T.spaces q) ∧ _root_.Desingularization.LogRegularModels.IsNormalVariety (T.spaces q)) ∧
      (∀ q : Fin T.length, Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem (T.spaces q.castSucc) (_root_.Desingularization.LogRegularModels.pullback S.baseSpace S.centerIdeal) (T.centers q)) ∧ S.LiesOver T.last ∧
      S.ToricEverywhere T.last T.lastDivisor ∧ S.AllLevelsGood T.last T.lastDivisor r ∧ S.ToricAlongTower T := by
  intro r
  induction r with
  | zero =>
    intro _
    obtain ⟨hLies, hTor⟩ := hS K L S hOK
    have hCR := resolvedModel_spec_of_ok hOK
    unfold IsChamberResolution at hCR
    refine ⟨emptyTower S.restrictedSpace S.restrictedDivisor, fun _ => ⟨hReg, hCR.1⟩,
      fun q => q.elim0, hLies, hTor, ?_, ?_⟩
    · unfold WallSideData.ToricEverywhere at hTor
      unfold WallSideData.AllLevelsGood
      intro x hx R hR hd
      obtain ⟨T⟩ := hTor x hx R hR hd
      refine ⟨T, ?_⟩
      unfold LevelCondition
      intro U hU hcard
      have := Finset.card_le_card hU
      omega
    · unfold WallSideData.ToricAlongTower
      intro _
      exact hTor
  | succ r ih =>
    intro hr
    obtain ⟨T, hreg, hone, hlies, htor, hgood, halong⟩ := ih (Nat.le_of_succ_le hr)
    obtain ⟨T', -, -, hreg', hone', hlies', htor', hgood', halong'⟩ :=
      hH K L S T r hOK hIdl hVar hr hreg hone hlies htor hgood
    exact ⟨T', hreg', hone', hlies', htor', hgood', halong' halong⟩

theorem exists_toroidalizing_tower_of_links (hS : InitialToric k) (hH : LevelStep' k) (hE : CanonicalToroidal k)
    (hZ : haveI := Desingularization.PerfectBaseField.of_perfectField k; Desingularization.WeakFactorization.MonomialTowers.TowerZigzag k)
    (hPB : haveI := Desingularization.PerfectBaseField.of_perfectField k; Desingularization.WeakFactorization.MonomialTowers.PermissibleBlowup k) : ToricOutcome k := by
  intro K L _ _ _ _ S hOK hWD hIdl hVar hMod hReg
  obtain ⟨T, hreg, hone, hlies, htor, hgood, halong⟩ :=
    exists_tower_after_rounds k hS hH K L S hOK hIdl hVar hReg S.weights.card le_rfl
  have hCR := resolvedModel_spec_of_ok hOK
  unfold IsChamberResolution at hCR
  obtain ⟨hN, hC, hNC, hP, ⟨J, -, hJ, -⟩, -⟩ := hCR
  have hSnc : MonomialTowers.SncSpace S.restrictedSpace S.restrictedDivisor := ⟨hN, hC, hP, hNC⟩
  have hZig := hZ hPB K S.baseSpace S.centerIdeal S.restrictedSpace S.restrictedDivisor T hVar hIdl hMod hSnc hone
  refine ⟨T, hreg, hone, hZig, halong, hgood, ?_⟩
  have hdom : ∀ R ∈ T.last, ∃ R' ∈ S.chamber.space, _root_.Desingularization.LogRegularModels.Dominates R R' := by
    intro R hR
    obtain ⟨R1, hR1, hd1⟩ := tower_point_dominates_base T (Fin.last _) R hR
    rw [hJ] at hR1
    obtain ⟨R0, hR0, hd0⟩ := blowup_point_dominates hR1
    exact ⟨R0, hR0, subalgebra_dominates_trans hd1 hd0⟩
  exact hE K L S T.last T.lastDivisor hOK hWD (hreg (Fin.last _)).2 hdom hlies htor hgood

end

end Desingularization.WeakFactorization.ToricTowers

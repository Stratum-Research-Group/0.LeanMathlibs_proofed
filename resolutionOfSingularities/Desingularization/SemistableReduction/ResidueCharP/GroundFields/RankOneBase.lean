import Desingularization.SemistableReduction.ResidueCharP.GroundFields.ValuedAlgClosureExists
import Desingularization.SemistableReduction.ResidueCharP.GroundFields.AlgClosureResidueField
import Desingularization.SemistableReduction.ResidueCharP.GroundFields.SubfieldSurjectingOnResidueField
noncomputable section
open scoped NNReal
namespace Desingularization.SemistableReduction.LevelIdeals.ValuedAlgebraicClosure
universe u

def rankOneBaseOfValuedAlgClosure {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (P : ValuedAlgClosure O) (E₀ : Subfield P.Eb) (hle : P.F₀ ≤ E₀)
    (hunif : ∀ x ∈ E₀, P.vE x < 1 → ∃ y ∈ E₀, P.vE y ≤ 1 ∧ x = P.ι P.ϖ * y)
    (hfull : ∀ x : P.Eb, P.vE x ≤ 1 → ∃ c ∈ E₀, P.vE (x - c) < 1) : RankOneBase (residueField P.vE) where
  Eb := P.Eb
  vE := P.vE
  ground := by
    have hn := P.nrm
    refine ⟨inferInstance, ⟨P.ι P.ϖ, fun h => ?_, fun h => ?_⟩, P.cnt⟩
    · rw [h, NNReal.coe_zero] at hn; exact (Real.exp_pos _).ne hn
    · rw [h, NNReal.coe_one] at hn
      have h2 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
      linarith
  ρ := residue P.vE
  ρ_surj := residue_surjective P.vE
  ρ_ker := residue_eq_zero_iff P.vE
  F₀ := P.F₀
  E₀ := E₀
  le₀ := hle
  algc := P.algc
  π := P.ι P.ϖ
  π_mem := (P.frac _).2 ⟨P.ϖ, 1, one_ne_zero, by simp⟩
  π_ne := (map_ne_zero_iff _ P.inj).2 P.irr.ne_zero
  π_lt := ((P.le1 P.ϖ).2).2 ((IsLocalRing.mem_maximalIdeal _).2 P.irr.not_isUnit)
  nrm := P.nrm
  unif := hunif
  full := hfull

theorem exists_rankOneBaseFor : Desingularization.SemistableReduction.LevelIdeals.ExistsRankOneBaseFor.{u} := by
  intro p _ O _ _ _ hp
  obtain ⟨P⟩ := valuedAlgClosure_nonempty O
  have hπm : P.ι P.ϖ ∈ P.F₀ := (P.frac _).2 ⟨P.ϖ, 1, one_ne_zero, by simp⟩
  have hπ0 : P.ι P.ϖ ≠ 0 := (map_ne_zero_iff _ P.inj).2 P.irr.ne_zero
  have hπ1 : P.vE (P.ι P.ϖ) < 1 :=
    ((P.le1 P.ϖ).2).2 ((IsLocalRing.mem_maximalIdeal _).2 P.irr.not_isUnit)
  obtain ⟨E₀, hle, hunif, hfull⟩ :=
    exists_subfield_surjecting_on_residueField P.Eb P.vE P.F₀ (P.ι P.ϖ) hπm hπ0 hπ1 P.algc P.disc
  have hpv : P.vE ((p : ℕ) : P.Eb) < 1 := by
    have := ((P.le1 (p : O)).2).2 hp
    simpa using this
  exact ⟨residueField P.vE, inferInstance, inferInstance, charP_residueField P.vE p hpv,
    rankOneBaseOfValuedAlgClosure P E₀ hle hunif hfull, P.ι, P.inj, P.frac, P.le1, P.int, P.ϖ, P.irr, rfl⟩

end Desingularization.SemistableReduction.LevelIdeals.ValuedAlgebraicClosure

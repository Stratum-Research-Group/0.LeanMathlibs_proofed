import Foliation.Curves.LocalToGlobal.DerivationExtAlgebraicClosure
import Foliation.Curves.LocalToGlobal.StrictHenselDerivationFacts
import Foliation.Curves.Local.Uniformization.DescentStandingDataExists
import Foliation.Curves.Local.Derivations.ResidueFieldLift

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.ThickTowers Local.BoundedCase

variable {k Ω : Type u} [Field k] [CharZero k] [NormedField Ω] [Algebra k Ω]

theorem self_le_Ka (K : IntermediateField k Ω) : K ≤ algClosureInCompletion K := fun a ha => by
  show a ∈ (algebraicClosure K Ω).restrictScalars k
  rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
  exact isAlgebraic_algebraMap (⟨a, ha⟩ : K)

theorem exists_Ka_derivation_extend (K : IntermediateField k Ω) (δ : Derivation k K K) :
    ∃ D' : Derivation k (algClosureInCompletion K) (algClosureInCompletion K), ∀ x : K, derivationToFun D' x = δ x := by
  classical
  have hle := self_le_Ka K
  letI : Algebra K (algClosureInCompletion K) := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  haveI : IsScalarTower k K (algClosureInCompletion K) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  haveI : Algebra.IsAlgebraic K (algClosureInCompletion K) := by
    constructor
    intro y
    have hy : IsAlgebraic K (y : Ω) := by
      have h0 := y.2
      change (y : Ω) ∈ (algebraicClosure K Ω).restrictScalars k at h0
      rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff] at h0
      exact h0
    haveI : IsScalarTower K (algClosureInCompletion K) Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom K (algClosureInCompletion K) Ω) Subtype.val_injective).mp hy
  let D0 : Derivation k K (algClosureInCompletion K) := (Algebra.linearMap K (algClosureInCompletion K)).compDer δ
  obtain ⟨D', hD', -⟩ := Algebra.derivationExtendsUniquelyAlgebraic k K (algClosureInCompletion K) (algClosureInCompletion K) D0
  refine ⟨D', fun x => ?_⟩
  have h := congrArg (fun E : Derivation k K (algClosureInCompletion K) => E x) hD'
  simp only [Derivation.compAlgebraMap_apply] at h
  unfold derivationToFun
  rw [dif_pos (hle x.2)]
  have : (⟨(x : Ω), hle x.2⟩ : algClosureInCompletion K) = algebraMap K (algClosureInCompletion K) x := rfl
  rw [this, h]
  rfl

variable [IsUltrametricDist Ω]

theorem not_isAlgebraic_of_setup {K : IntermediateField k Ω} (h : IsCompletedAlgClosureSetup K) : ¬ Algebra.IsAlgebraic k K := by
  intro halg
  obtain ⟨a, haK, ha0, ha1⟩ := h.exists_norm_ne_one
  have h1 : IsAlgebraic k (⟨a, haK⟩ : K) := halg.isAlgebraic _
  have h2 : IsAlgebraic k a := (isAlgebraic_algHom_iff K.val Subtype.val_injective).mpr h1
  have hbot : IsTrivialNormOn (⊥ : IntermediateField k Ω) := by
    intro e he hne
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp he
    have hc : c ≠ 0 := by rintro rfl; exact hne (map_zero _)
    exact h.norm_algebraMap_eq_one c hc
  have h3 : IsIntegral (⊥ : IntermediateField k Ω) a := (h2.tower_top (⊥ : IntermediateField k Ω)).isIntegral
  exact ha1 (norm_eq_one_of_isIntegral hbot h3 ha0)

theorem exists_tower_for_derivation (hC4 : Local.Uniformization.ForallScaledGoodChartExists.{u}) (hND : ExistsNonzeroDerivation.{u}) (KT : IntermediateField k Ω)
    (Fr : MonomialFrame KT) (hStd : IsStandardFramedSetup KT Fr) (δT : Derivation k KT KT) :
    ∃ (Dt : Derivation k (algClosureInCompletion KT) (algClosureInCompletion KT)) (T : BlockTower Ω) (n : ℕ) (z : Fin n → Ω) (T' : BlockTower Ω),
      (∀ x : KT, derivationToFun Dt x = δT x) ∧ IsMaxThickTowerWithDenseBlock KT Fr T z T' ∧
      (Dt ≠ 0 → ∀ Q : ℝ → RequirementRules T', (∀ γ, (Q γ).IsAdmissible Fr) → GammaOnlyAtLevelZero Q →
        ∃ c : TowerChart Fr T', c.IsTowerChart ∧ ∃ γ : ℝ, γ ∈ divisibleValueGroup KT ∧ γ ∈ c.lattice ∧ (Q γ).Meets c ∧
          c.IsMonomialTimesUnit T'.numBlocks (addValReal (maxFrameCoeff Fr Dt)) (maxFrameCoeff Fr Dt) ∧
          ∃ θ : Derivation k (T'.stageField Fr T'.numBlocks) (T'.stageField Fr T'.numBlocks),
            (∀ h : T'.stageField Fr T'.numBlocks, (θ h : Ω) = Fr.valuePow (-γ) * derivationToFun Dt (h : Ω) / maxFrameCoeff Fr Dt) ∧ IsGoodLogDerivation c θ) := by
  classical
  have hle := self_le_Ka KT

  have hstd_of : ∀ (δ : Derivation k KT KT) (D' : Derivation k (algClosureInCompletion KT) (algClosureInCompletion KT)),
      (∀ x : KT, derivationToFun D' x = δ x) → δ ≠ 0 → RestrictsToNonzeroDerivation KT D' := by
    intro δ D' hD' hδ
    refine ⟨fun a ha => ?_, ?_⟩
    · have e := hD' ⟨a, ha⟩
      unfold derivationToFun at e
      rw [dif_pos (hle ha)] at e
      rw [show ((D' a : algClosureInCompletion KT) : Ω) = ((D' ⟨(a : Ω), hle ha⟩ : algClosureInCompletion KT) : Ω) from rfl, e]
      exact (δ ⟨a, ha⟩).2
    · obtain ⟨x, hx⟩ : ∃ x, δ x ≠ 0 := by
        by_contra h
        exact hδ (Derivation.ext fun x => by_contra fun hx => h ⟨x, hx⟩)
      refine ⟨⟨x, hle x.2⟩, x.2, fun h0 => hx ?_⟩
      have e := hD' x
      unfold derivationToFun at e
      rw [dif_pos (hle x.2)] at e
      apply Subtype.ext
      rw [← e, show (⟨(x : Ω), hle x.2⟩ : algClosureInCompletion KT) = ⟨x, hle x.2⟩ from rfl, h0]; rfl
  obtain ⟨Dt, hDt⟩ := exists_Ka_derivation_extend KT δT
  by_cases hD0 : Dt = 0
  ·
    have hfg : (⊤ : IntermediateField k KT).FG :=
      IntermediateField.fg_top_iff.mpr (IntermediateField.essFiniteType_iff.mpr hStd.1.2.2.fg)
    obtain ⟨δ1, hδ1⟩ := hND k KT hfg (not_isAlgebraic_of_setup hStd.1.2.2)
    obtain ⟨D1, hD1⟩ := exists_Ka_derivation_extend KT δ1
    obtain ⟨T, n, z, T', hT, -⟩ := hC4 KT Fr hStd D1 (hstd_of δ1 D1 hD1 hδ1)
    exact ⟨Dt, T, n, z, T', hDt, hT, fun h => absurd hD0 h⟩
  · have hδ : δT ≠ 0 := by
      rintro rfl
      apply hD0
      apply Ka_derivation_ext
      intro a ha
      have e := hDt ⟨a, ha⟩
      rw [e]
      unfold derivationToFun
      rw [dif_pos (hle ha)]
      simp
    obtain ⟨T, n, z, T', hT, hall⟩ := hC4 KT Fr hStd Dt (hstd_of δT Dt hDt hδ)
    exact ⟨Dt, T, n, z, T', hDt, hT, fun _ => hall⟩

end Foliation.Curves.LocalToGlobal

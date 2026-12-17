import Desingularization.SemistableReduction.LevelModels.HahnEmbedding.AmbientHahnField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelSubrings.HahnEmbedding
open Desingularization.SemistableReduction.LevelSubrings Desingularization.SemistableReduction.EquivariantActions Desingularization.AbsorbingWords

theorem exists_valuation_embedding_of_trivial_on_base (k : Type u) [Field k] (κ : Type u) [Field κ] [Algebra k κ] [IsAlgClosed κ]
    (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite Set.univ)
    (K : Type u) [Field K] [Algebra k K] (htr : Algebra.trdeg k K < Cardinal.aleph0)
    (v : Valuation K ℝ≥0) (hv : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1) :
    ∃ P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ, ∀ f, ‖P f‖₊ = v f := by
  obtain ⟨S, _, _, _, _, f, hf⟩ := Desingularization.NonarchimedeanAnalysis.Amalgamation.existsIsometricCompleteAlgClosed (ImmediateExtensions.AlgClosedValuationExtension.ValuedWithAbs v)
  let g : K →+* S := f.comp (WithAbs.equiv (ImmediateExtensions.AlgClosedValuationExtension.toAbsoluteValue v)).symm.toRingHom
  have hg : ∀ a, ‖g a‖ = v a := fun a => by
    simp only [g, RingHom.comp_apply, hf, ImmediateExtensions.AlgClosedValuationExtension.norm_valuedWithAbs]
    rfl
  letI : Algebra k S := (g.comp (algebraMap k K)).toAlgebra
  let gA : K →ₐ[k] S := { g with commutes' := fun c => rfl }
  have hS : ∀ c : k, c ≠ 0 → ‖algebraMap k S c‖ = 1 := fun c hc => by
    change ‖g (algebraMap k K c)‖ = 1
    rw [hg, hv c hc]; rfl
  let e : K →ₐ[k] gA.fieldRange := gA.codRestrict gA.fieldRange.toSubalgebra (fun a => ⟨a, rfl⟩)
  have he : Function.Surjective e := by
    rintro ⟨y, a, rfl⟩; exact ⟨a, rfl⟩
  have hE₀ : Algebra.trdeg k gA.fieldRange < Cardinal.aleph0 :=
    (trdeg_le_of_surjective e he).trans_lt htr
  obtain ⟨σ, hσ⟩ := HahnSeriesEmbedding.exists_isometric_algHom_realHahnSeries hinf hS gA.fieldRange hE₀
  refine ⟨σ.comp e, fun a => ?_⟩
  apply NNReal.coe_injective
  rw [coe_nnnorm]
  change ‖σ (e a)‖ = (v a : ℝ)
  rw [hσ]
  exact hg a

variable {kk : Type u} [Field kk] (g : ValuedGround kk) (κ : Type u) [Field κ] [Algebra kk κ]

theorem exists_valuation_embedding_of_isCompatibleHahnEmbedding [IsAlgClosed kk] [IsAlgClosed κ] (p : ℕ) [Fact p.Prime] [CharP kk p]
    (hinf : ¬ (AlgebraicIndependent.matroid kk κ).IsRkFinite Set.univ)
    [Algebra g.Eb (Desingularization.AbsorbingWords.RealHahnSeries κ)] (hE : IsCompatibleHahnEmbedding g κ)
    (K : Type u) [Field K] [Algebra g.Eb K] (htr : Algebra.trdeg g.Eb K < Cardinal.aleph0)
    (v : Valuation K ℝ≥0) (hv : ∀ c : g.Eb, v (algebraMap g.Eb K c) = g.vE c) :
    ∃ P : K →ₐ[g.Eb] Desingularization.AbsorbingWords.RealHahnSeries κ, ∀ f, ‖P f‖₊ = v f := by
  letI : Algebra kk K := ((algebraMap g.Eb K).comp (algebraMap kk g.Eb)).toAlgebra
  have tw : IsScalarTower kk g.Eb K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have tw' : IsScalarTower kk g.Eb (Desingularization.AbsorbingWords.RealHahnSeries κ) :=
    IsScalarTower.of_algebraMap_eq (fun c => (hE.tower c).symm)
  have htr' : Algebra.trdeg kk K < Cardinal.aleph0 := by
    have h2 := _root_.trdeg_add_eq kk g.Eb (A := K)
    rw [trdeg_carrier_eq_one kk g] at h2
    rw [← h2]; exact Cardinal.add_lt_aleph0 Cardinal.one_lt_aleph0 htr
  obtain ⟨P₀, hP₀⟩ := exists_valuation_embedding_of_trivial_on_base kk κ hinf K htr' v (fun c hc => by
    show v (algebraMap g.Eb K (algebraMap kk g.Eb c)) = 1
    rw [hv]; exact g.triv c hc)
  let ι₀ : g.Eb →ₐ[kk] Desingularization.AbsorbingWords.RealHahnSeries κ := P₀.comp (IsScalarTower.toAlgHom kk g.Eb K)
  let ι : g.Eb →ₐ[kk] Desingularization.AbsorbingWords.RealHahnSeries κ := IsScalarTower.toAlgHom kk g.Eb (Desingularization.AbsorbingWords.RealHahnSeries κ)
  let e₀ : g.Eb ≃ₐ[kk] ι₀.fieldRange := AlgEquiv.ofInjectiveField ι₀
  let σ : ι₀.fieldRange →ₐ[kk] Desingularization.AbsorbingWords.RealHahnSeries κ := ι.comp e₀.symm.toAlgHom
  have hσe : ∀ c : g.Eb, σ (e₀ c) = algebraMap g.Eb (Desingularization.AbsorbingWords.RealHahnSeries κ) c := fun c => by
    show ι (e₀.symm (e₀ c)) = _
    rw [AlgEquiv.symm_apply_apply]; rfl
  have he₀ : ∀ c : g.Eb, ((e₀ c : ι₀.fieldRange) : Desingularization.AbsorbingWords.RealHahnSeries κ) = P₀ (algebraMap g.Eb K c) :=
    fun c => rfl
  have hiso : ∀ z : ι₀.fieldRange, ‖σ z‖ = ‖(z : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ := by
    intro z
    obtain ⟨c, rfl⟩ := e₀.surjective z
    rw [hσe, he₀, hE.norm, ← coe_nnnorm, hP₀, hv]
  have hL : Algebra.trdeg kk ι₀.fieldRange < Cardinal.aleph0 := by
    have := trdeg_le_of_surjective e₀.toAlgHom e₀.surjective
    refine this.trans_lt ?_
    rw [trdeg_carrier_eq_one kk g]; exact Cardinal.one_lt_aleph0
  obtain ⟨j, hj1, hj2⟩ := (largeAndComplete kk κ p hinf).1.ext ι₀.fieldRange hL σ hiso
  refine ⟨{ ((j : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[kk] Desingularization.AbsorbingWords.RealHahnSeries κ).comp P₀).toRingHom with
    commutes' := fun c => ?_ }, fun f => ?_⟩
  · show j (P₀ (algebraMap g.Eb K c)) = algebraMap g.Eb (Desingularization.AbsorbingWords.RealHahnSeries κ) c
    rw [← hσe c, ← hj2 (e₀ c), he₀]
  · show ‖j (P₀ f)‖₊ = v f
    rw [← hP₀ f]
    exact NNReal.eq (hj1 _)

theorem exists_valuation_embedding_of_isHahnEmbedding [IsAlgClosed κ] (p : ℕ) [Fact p.Prime] [CharP kk p]
    (hinf : ¬ (AlgebraicIndependent.matroid kk κ).IsRkFinite Set.univ)
    [inst : Algebra g.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)] (hH : IsHahnEmbedding g κ)
    (K : Type u) [Field K] [Algebra g.Eb K] (htr : Algebra.trdeg g.Eb K < Cardinal.aleph0)
    (v : Valuation K ℝ≥0) (hv : ∀ c : g.Eb, v (algebraMap g.Eb K c) = g.vE c) :
    ∃ P : K →ₐ[g.Eb] Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ, ∀ f, ‖P f‖₊ = v f := by
  have : IsAlgClosed kk := isAlgClosed_of_valuedGround g
  letI inst' : Algebra g.Eb (Desingularization.AbsorbingWords.RealHahnSeries κ) := inst
  have hE : @IsCompatibleHahnEmbedding kk _ g κ _ _ inst' :=
    ⟨fun c => (hH.const c).trans (Desingularization.AbsorbingWords.RealHahnSeries.algebraMap_eq_C (k := kk) c).symm,
      fun c => hH.compat c⟩
  exact @exists_valuation_embedding_of_isCompatibleHahnEmbedding kk _ g κ _ _ _ _ p _ _ hinf inst' hE K _ _ htr v hv

end Desingularization.SemistableReduction.LevelSubrings.HahnEmbedding

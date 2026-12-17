import Desingularization.LogResolution.ContractionFlows.UniversalPolydisc
import Desingularization.LogResolution.ContractionFlows.FinitePBasisDimension
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.FiberSystem

variable {k : Type u} [Field k] {p : ℕ}

lemma map_adjoin_eq_baseSubfield {K : Type u} [Field K] [Algebra k K] {n j : ℕ} (t : Fin n → K)
    (M : IntermediateField k K) (hb : ∀ m : Desingularization.NonarchimedeanAnalysis.FinBelow n j, t m.1 ∈ M) :
    (IntermediateField.adjoin k (Set.range fun m : Desingularization.NonarchimedeanAnalysis.FinBelow n j => (⟨t m.1, hb m⟩ : M))).map M.val =
      DeckTransformations.baseSubfield k t j := by
  rw [IntermediateField.adjoin_map]
  unfold DeckTransformations.baseSubfield
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
    exact ⟨m.1, m.2, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, ⟨⟨i, hi⟩, rfl⟩, rfl⟩

theorem exists_isFiberSystem_of_tangentModelData (hSep : IntermediateFieldHasRelativePBasis k p) (hVC : VirtualCoordinatesIsFiberSystem k p) (hFiberSysExtInsep : RadicialExtensionFibration k p) {K P : Type u} [Field K]
    [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P] (η : K →ₐ[k] P)
    (hfin : Desingularization.LogResolution.AlgClosedValuedFields.HasFinitePBasis K) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hSm : DeckTransformations.CardLtResidueField (Set.range η)) {n : ℕ} (t : Fin n → K)
    (ht : IsSeparatingBasis k t)
    {j : ℕ} (S : TangentModelData p η t j) :
    ∃ (B : IntermediateField k S.M) (yM : Fin (n - j) → S.M) (Ψ₀ : S.M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P)
      (Ψ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P) (c : Fin (n - j) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P),
      (∀ h I, coeff I (Ψ₀ h) = coeff (Finsupp.mapDomain (verticalIndexEquiv n j) I) (restrictToFiber (j := j) (S.Φ h))) ∧
      B.map S.M.val = DeckTransformations.baseSubfield k t j ∧ IsRelativePBasis B yM ∧ IsFiberSystem B yM (η.comp S.M.val) Ψ₀ ∧
      IsFiberSystem (DeckTransformations.baseSubfield k t j) (fun l => t (verticalIndexEquiv n j l).1) η Ψ ∧ IsRadicialSubst p c ∧
      ∀ h, Ψ (S.M.val h) = subst c (Ψ₀ h) := by
  obtain ⟨-, yV, hrel0, hrel⟩ := hSep K n j S.a t S.M S.base_mem ht S.pow_mem
  obtain ⟨Ψv, hΨv, hfibv⟩ := (hVC S.M P n (η.comp S.M.val) S.Φ S.vc (FinitePBasisDimension.cardLtResidueField_range_comp η S.M.val hSm)).2 j _ yV
    hrel0
    (fun m => S.base m)
  set B := IntermediateField.adjoin k (Set.range fun m : Desingularization.NonarchimedeanAnalysis.FinBelow n j => (⟨t m.1, S.base_mem m⟩ : S.M))
  have hmap : B.map S.M.val = DeckTransformations.baseSubfield k t j := map_adjoin_eq_baseSubfield t S.M S.base_mem
  set e := verticalIndexEquiv n j
  have hfib₀ : IsFiberSystem B (yV ∘ e) (η.comp S.M.val) (renameVars e Ψv) := isFiberSystem_renameVars e hfibv
  have hrel₀ : IsRelativePBasis B (yV ∘ e) := by
    obtain ⟨l, tb, hBt, hpb⟩ := hrel
    refine ⟨l, tb, hBt, ?_⟩
    have h := PBasisRingExpChar.isPBasis_ringExpChar_comp_equiv (Equiv.sumCongr (Equiv.refl (Fin l)) e) hpb
    have h2 : (fun i => Sum.elim tb yV (Equiv.sumCongr (Equiv.refl (Fin l)) e i)) = Sum.elim tb (yV ∘ e) := by
      funext i; cases i <;> rfl
    rw [h2] at h
    exact h
  have hy' : IsRelativePBasis (B.map S.M.val) (fun l => t (e l).1) := by
    rw [hmap]; exact isRelativePBasis_baseSubfield_of_isSeparatingBasis t ht j
  obtain ⟨Ψ, c, hΨ, hc, hΨc, -⟩ := hFiberSysExtInsep S.M K P S.M.val (n - j) S.a B (yV ∘ e)
    (fun l => t (e l).1) η (renameVars e Ψv) hP hfin
    (by rw [IntermediateField.fieldRange_val]; exact S.pow_mem) hrel₀ hy' hfib₀ hSm
  refine ⟨B, yV ∘ e, renameVars e Ψv, Ψ, c, fun h I => ?_, hmap, hrel₀, hfib₀, hmap ▸ hΨ, hc, hΨc⟩
  rw [coeff_renameVars, hΨv]

end Desingularization.LogResolution.ArtinSchreierFlows.FiberSystem

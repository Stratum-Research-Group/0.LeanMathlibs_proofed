import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.OrthonormalFrames.AmbientCoordinates
import Desingularization.LogResolution.OrthonormalFrames.TaylorMapsCompatibility
import Desingularization.LogResolution.OrthonormalFrames.BlockNormEqFlagHullNorm
import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorPointsDetermined
import Desingularization.LogResolution.IsometricExtensions.UniqueTaylorMap
import Desingularization.LogResolution.IsometricExtensions.ArtinSchreierTowerStructure
import Desingularization.LogResolution.OrthonormalFrames.BallResidue
open scoped NNReal
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.DeckTransformations.ValuedFrameSeparatingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis
open Desingularization.LogResolution.DeckTransformations.BallResidues in
theorem cardLtResidueField_image_isometry {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]
    (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) {S : Set P} (hS : Desingularization.LogResolution.DeckTransformations.CardLtResidueField S) : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (i '' S) := by
  have hR : Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) ≤ Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) := by
    let out := Function.surjInv (IsLocalRing.residue_surjective (R := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))
    let f : Desingularization.NonarchimedeanAnalysis.NormResidueField P → Desingularization.NonarchimedeanAnalysis.NormResidueField Q := fun r => IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q)
      ⟨i (out r), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (by rw [hi]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 (out r).2)⟩
    refine Cardinal.mk_le_of_injective (f := f) fun r r' hrr => ?_
    have h1 := (ballResidue_eq_iff _ _).1 hrr
    have h1' : ‖((out r : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P) - out r'‖ < 1 := by
      have e : i ((out r : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P) - i (out r' : P) = i ((out r : P) - out r') :=
        (map_sub _ _ _).symm
      rw [← hi, ← e]
      exact h1
    have h2 := (ballResidue_eq_iff (out r) (out r')).2 h1'
    simp only [ballResidue, out, Function.surjInv_eq] at h2
    exact h2
  exact ⟨(Cardinal.mk_image_le).trans_lt (hS.1.trans_le hR), hS.2.trans_le hR⟩

theorem isSeparatingBasis_of_valuedPBasisFrame {k K : Type u} [Field k] [Field K] [Algebra k K] {p : ℕ} [Fact p.Prime] [CharP k p]
    {v : Valuation K ℝ≥0} {G : GroundField p K v} {n : ℕ} {t : Fin n → K} {s e' : ℕ}
    (hF : ValuedPBasisFrame k p v G t s e') : IsSeparatingBasis k t := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have hKp : ringExpChar K = p := ringExpChar.eq K p
  show IsPBasis t
  unfold IsPBasis
  rw [hKp]
  exact hF.sep

end Desingularization.LogResolution.DeckTransformations.ValuedFrameSeparatingBasis

namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

theorem existsTaylorPointOfIsometry_of_perfectBaseField {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (κ : QuotientKind) : ExistsTaylorPointOfIsometry k p κ := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hv hF hsj Y hsF heF hkap E σ hσ
  have hLevelTaylorMap := taylorMapsCompatible_of_perfectBaseField (k := k) (p := p) κ K P v G η n t s e' j hj hv hF hsj Y hsF heF hkap
  exact BasisSpanApproximation.exists_evalTsum_trivialOnGraded_eq_on_coeffField FiberSystems.towerProperties FiberSystems.ringHomUniqueAndDisplaced (taylorPointsDetermined_of_ringHomUniqueAndDisplaced FiberSystems.ringHomUniqueAndDisplaced)
    (fun h => (hLevelTaylorMap.2.1 h).1) E σ hσ

theorem blockNormInvariantOfIsometry_of_translationInvariant {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hBC : BlockNormTranslationInvariant k p) : BlockNormInvariantOfIsometry k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hv hF hsj Y hsF heF hkap E S' hBCs σ hσ r c h'
  have := BasisSpanApproximation.completeSpace_of_sphericallyComplete E.big.sph
  have hLevelTaylorMap := taylorMapsCompatible_of_perfectBaseField (k := k) (p := p) .inv K P v G η n t s e' j hj hv hF hsj Y hsF heF hkap
  obtain ⟨a, g, ha, hgG, hw, htay, hKj⟩ := existsTaylorPointOfIsometry_of_perfectBaseField (k := k) (p := p) .inv K P v G η n t s e' j hj hv
    hF hsj Y hsF heF hkap E σ hσ
  have hgiso : ∀ x, ‖g x‖ = ‖x‖ := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · exact BasisSpanApproximation.norm_eq_of_norm_sub_lt (by rw [norm_sub_rev]; exact hgG x hx)
  have hΦ : ∀ h : S'.M, g ((E.i.comp η) h) = Desingularization.NonarchimedeanAnalysis.evalTsum (extendByZero n a) (S'.Φ h) := by
    intro h
    have hm : (h : K) ∈ Y.S.M := hBCs.1 ▸ h.2
    obtain ⟨hx, htj⟩ := hLevelTaylorMap.2.1 ⟨h, hm⟩
    rw [hBCs.2 ⟨h, hm⟩ h rfl, ← htj]
    exact htay ⟨_, hx⟩
  have hext : (fun m => extendByZero n a (Fin.castLE hj m)) = a := funext (BasisSpanApproximation.extendByZero_castLE E a)
  have hsame : SameBlock S' hj a 0 := by
    have h0 : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (0 : Fin j → E.Q) := fun m => by simp
    refine (Y.st.sepE E S' hBCs a 0 ha h0).1 fun m => ?_
    rw [hw m, BasisSpanApproximation.evalTsum_zero_eq_constantCoeff, constantCoeff_map, (Y.st.quot.1 m).2, map_zero]
  have hsubK : Set.range η ⊆ (Y.T.KK : Set P) := by
    rintro _ ⟨h, rfl⟩
    exact Y.T.L_le h
  have hsmall : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η) :=
    ⟨(Cardinal.mk_le_mk_of_subset hsubK).trans_lt Y.T.small.1, Y.T.small.2⟩
  have hsmallE : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range (E.i.comp η)) := by
    rw [AlgHom.coe_comp, Set.range_comp]
    exact ValuedFrameSeparatingBasis.cardLtResidueField_image_isometry (E.i : P →+* E.Q) E.iso hsmall
  have hsepB : IsSeparatingBasis k t := ValuedFrameSeparatingBasis.isSeparatingBasis_of_valuedPBasisFrame hF
  have hgN : ∀ c' : Fin r → E.Q, blockNorm S' hj 0 (fun s => g (c' s)) h' = blockNorm S' hj 0 c' h' := by
    intro c'
    have h1 := hBC K E.Q v G (E.i.comp η) hF.vff hF.thick
      (fun x => by rw [AlgHom.comp_apply, E.iso]; exact hv x) hsmallE n t j hj S' E.big hsepB (extendByZero n a) g
      (BasisSpanApproximation.norm_extendByZero_lt_one E ha) hgiso hΦ r c' h'
    rw [hext] at h1
    rw [← h1, hsame.2]
  let γ : E.Q ≃ₐ[k] E.Q := σ.trans g.symm
  have hγ : IsIsometryFixing (E.i '' Y.Kj) γ := by
    refine ⟨fun x => ?_, ?_⟩
    · show ‖g.symm (σ x)‖ = ‖x‖
      rw [← hgiso (g.symm (σ x)), AlgEquiv.apply_symm_apply, hσ.1]
    · rintro _ ⟨y, hy, rfl⟩
      show g.symm (σ (E.i y)) = E.i y
      rw [← hKj y hy, AlgEquiv.symm_apply_apply]
  have hK := (blockNormEqFlagHullNorm_of_taylorMapsCompatible (k := k) (p := p) .inv (taylorMapsCompatible_of_perfectBaseField .inv) K P v G η n t s e' j hj hv hF hsj Y
    hsF heF hkap E S' hBCs).2.2 γ hγ r c h'
  have e : (fun s => σ (c s)) = fun s => g (γ (c s)) := by
    funext s
    show σ (c s) = g (g.symm (σ (c s)))
    rw [AlgEquiv.apply_symm_apply]
  rw [e, hgN, hK]

end Desingularization.LogResolution.DeckTransformations

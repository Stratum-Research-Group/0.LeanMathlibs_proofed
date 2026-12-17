import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.IsometricExtensions.ConjugateTaylorPair
import Desingularization.LogResolution.IsometricExtensions.PolydiscSeriesTranslation
import Desingularization.LogResolution.IsometricExtensions.ResidueFieldCardinalityBound
import Desingularization.LogResolution.IsometricExtensions.PBasisOfSubfield
open MvPowerSeries
universe u

namespace Desingularization.LogResolution.FiberSystems.GenericTaylorMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

lemma hasBoundedCoeffs_jacobian {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hF : ∀ x, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F x)) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian F) := by
  let M : Matrix (Fin j) (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) :=
    Matrix.of fun x b => ⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (F x), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hF x) b⟩
  have h1 : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian F = (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).val M.det := by
    rw [AlgHom.map_det]; rfl
  rw [h1]
  exact M.det.2

end Desingularization.LogResolution.FiberSystems.GenericTaylorMap

namespace Desingularization.LogResolution.FiberSystems
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.FiberSystems.GenericTaylorMap

theorem tangentIsHomogeneousPolydisc_of_thickOfPowMem {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hVC : VirtualCoordinatesIsFiberSystem k p) (hV : FiberSystemBaseChangeAndVolume k p) (hH : FiberSystemHomogeneous k) (hU : IsometryExtends.{u}) (hBE : ExistsBigIsometricExtension k)
    (hTS : ThickOfPowMem k p) : TangentIsHomogeneousPolydisc k p := by
  intro K P _ _ _ _ _ v Gd η hv hth hη hSmK n t j hj S G hP ht
  classical
  set L := S.M
  set ηM : L →ₐ[k] P := η.comp S.M.val with hηM
  set Φ := S.Φ with hΦ
  have hKp : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨t0, ht0⟩ := Desingularization.LogResolution.FiberSystems.PBasisOfSubfield.subfield_exists_isPBasis_of_pow_mem p K t ht S.M.toSubfield S.a S.pow_mem
  let t' : Fin n → L := fun i => ⟨(t0 i : K), (t0 i).2⟩
  have ht' : IsSeparatingBasis k t' := ht0
  have hSm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range ηM) :=
    Desingularization.LogResolution.FiberSystems.ResidueFieldCardAlgEquiv.cardLtResidueField_mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩) hSmK
  have hfib : IsFiberSystem ⊥ t' ηM Φ := (hVC L P n ηM Φ S.vc hSm).1 t' ht'
  have hsep := isRelativePBasis_bot_of_isSeparatingBasis t' ht'
  set b : Fin j → L := fun m => ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ with hbdef
  have hβ : ∀ m, Φ (b m) = rename (baseEmbedding hj) (DeckTransformations.baseMap S hj m) := by
    intro m
    rw [DeckTransformations.baseMap, fiberCoeff_zero_eq_killCompl]
    exact eq_rename_killCompl_of_varsSubset hj (S.base ⟨Fin.castLE hj m, m.2⟩)
  have hbdd : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (DeckTransformations.baseMap S hj m) := by
    intro m
    rw [DeckTransformations.baseMap]
    exact hasBoundedCoeffs_fiberCoeff hj (S.vc.contr _) 0
  have hoff : ∀ (m : Fin j) (c : Fin n), j ≤ (c : ℕ) →
      coeff (Finsupp.single c 1) (Φ ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩) = 0 := by
    intro m c hc
    have := hβ m
    change coeff _ (Φ (b m)) = 0
    rw [this, coeff_single_rename_baseEmbedding, dif_neg (by omega)]
  have hdet := det_linear_base_block_ne_zero (Desingularization.LogResolution.AlgClosedValuedFields.AlgClosedValuedFields.taylorMapBound p) hj t ht S.M
    (fun m => S.base_mem ⟨Fin.castLE hj m, m.2⟩) η Φ (fun h => S.vc.const h) t' ht' hfib.et hoff
  have hlin : (Matrix.of fun m l : Fin j => coeff (Finsupp.single l 1) (DeckTransformations.baseMap S hj m)).det ≠ 0 := by
    have heq : (Matrix.of fun m l : Fin j => coeff (Finsupp.single l 1) (DeckTransformations.baseMap S hj m)) =
        Matrix.of fun m c : Fin j => coeff (Finsupp.single (Fin.castLE hj c) 1)
          (Φ ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩) := by
      ext m l
      rw [Matrix.of_apply, Matrix.of_apply, DeckTransformations.baseMap, fiberCoeff_zero_eq_killCompl, coeff_single_killCompl_baseEmbedding]
      rfl
    rw [heq]; exact hdet
  set βO : Fin j → G.O := fun m => ⟨DeckTransformations.baseMap S hj m, (G.O_eq _).2 (hbdd m)⟩ with hβO
  refine ⟨βO, fun m => rfl, ⟨hP, ?_, ?_, ?_⟩⟩
  · have hc : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => (βO m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ≠ 0 := by
      rw [constantCoeff_jacobian]; exact hlin
    refine ⟨hc, fun I => ?_⟩
    refine GenericTaylorFiberSystem.norm_coeff_le_of_norm_evalTsum_le hP (hasBoundedCoeffs_jacobian hbdd) (fun a ha => ?_) I
    obtain ⟨-, -, -, -, -, -, hnorm⟩ := exists_polydiscAutomorphism_comp_eq_map_of_isFiberSystem hV hH hP hj t' hsep ηM Φ hfib hSm b (fun m => DeckTransformations.baseMap S hj m)
      hβ hbdd hlin P hP.ac hP.sph hP.onto (RingHom.id P) (fun x => rfl) a ha
    have hid : (fun m => map (RingHom.id P) (DeckTransformations.baseMap S hj m)) = fun m => (βO m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
      funext m; rw [MvPowerSeries.map_id]; rfl
    rw [hid] at hnorm
    rw [hnorm, constantCoeff_jacobian]
  · intro Q _ _ _ i hQ hi a ha
    obtain ⟨g, τ, hg, hτ, hτc, hcmp, -⟩ := exists_polydiscAutomorphism_comp_eq_map_of_isFiberSystem hV hH hP hj t' hsep ηM Φ hfib hSm b
      (fun m => DeckTransformations.baseMap S hj m) hβ hbdd hlin Q hQ.ac hQ.sph hQ.onto i hi a ha
    refine ⟨g, τ, hτc, hg, hτ, fun m => hcmp m, ?_, ?_⟩
    · rintro δ ⟨δ0, hδ0, -⟩; exact absurd hδ0 (Set.notMem_empty _)
    · rintro δ ⟨δ0, hδ0, -⟩; exact absurd hδ0 (Set.notMem_empty _)
  · exact exists_isConjugatePair_taylor_of_isFiberSystem hV hU hBE hP hj t' hsep ηM Φ hfib hSm b G βO hβ hlin

end Desingularization.LogResolution.FiberSystems

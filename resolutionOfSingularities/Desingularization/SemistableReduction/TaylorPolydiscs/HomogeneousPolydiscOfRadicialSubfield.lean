import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.TaylorPolydiscs.TaylorConjugationExtension
import Desingularization.SemistableReduction.TaylorPolydiscs.FiberHomogeneityTranslation
open MvPowerSeries
universe u

namespace Desingularization.SemistableReduction.UniversalPolydiscs.GenericTaylorSystem
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

lemma isBdd_jac {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hF : ∀ x, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F x)) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian F) := by
  let M : Matrix (Fin j) (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) :=
    Matrix.of fun x b => ⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (F x), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hF x) b⟩
  have h1 : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian F = (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).val M.det := by
    rw [AlgHom.map_det]; rfl
  rw [h1]
  exact M.det.2

end Desingularization.SemistableReduction.UniversalPolydiscs.GenericTaylorSystem

namespace Desingularization.SemistableReduction.UniversalPolydiscs
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.UniversalPolydiscs.GenericTaylorSystem

theorem existsHomogeneousPolydisc_of_thickOfRadicialSubfield {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hVC : VirtualCoordinatesAreUniversalPolydiscFibers k p) (hV : UniversalPolydiscFiberBaseChangeAndVolume k p) (hH : UniversalPolydiscFiberIsHomogeneous k) (hU : IsometryExtends.{u}) (hBE : ExistsBigExtension k)
    (hTS : ThickOfRadicialSubfield k p) : ExistsHomogeneousPolydisc k p := by
  intro K P _ _ _ _ _ v η hv hth hη n t j hj S G hP ht
  classical
  set L := S.M
  set ηM : L →ₐ[k] P := η.comp S.M.val with hηM
  set Φ := S.Φ with hΦ
  obtain ⟨t', ht'⟩ := exists_isSeparatingTranscendenceBasis_of_pow_mem p hTS v hv hth t ht S.M S.a S.pow_mem
  have hfib : IsUniversalPolydiscFiber ⊥ t' ηM Φ := (hVC L P n ηM Φ S.vc).1 t' ht'
  have hsep := isSeparatingTranscendenceBasisOver_bot t' ht'
  set b : Fin j → L := fun m => ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ with hbdef
  have hβ : ∀ m, Φ (b m) = rename (baseEmbedding hj) (AffinoidFrames.baseMap S hj m) := by
    intro m
    rw [AffinoidFrames.baseMap, fiberCoeff_zero_eq_killCompl_baseEmbedding]
    exact eq_rename_killCompl_of_onlyIn hj (S.base ⟨Fin.castLE hj m, m.2⟩)
  have hbdd : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (AffinoidFrames.baseMap S hj m) := by
    intro m
    rw [AffinoidFrames.baseMap]
    exact hasBoundedCoeffs_fiberCoeff hj (S.vc.contr _) 0
  have hoff : ∀ (m : Fin j) (c : Fin n), j ≤ (c : ℕ) →
      coeff (Finsupp.single c 1) (Φ ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩) = 0 := by
    intro m c hc
    have := hβ m
    change coeff _ (Φ (b m)) = 0
    rw [this, coeff_single_one_rename, dif_neg (by omega)]
  have hdet := det_coeff_base_ne_zero (Desingularization.SemistableReduction.AlgClosedValuedFields.AlgClosedValuedFields.existsTaylorMapWithHasseBound p) hj t ht S.M
    (fun m => S.base_mem ⟨Fin.castLE hj m, m.2⟩) η Φ (fun h => S.vc.const h) t' ht' hfib.et hoff
  have hlin : (Matrix.of fun m l : Fin j => coeff (Finsupp.single l 1) (AffinoidFrames.baseMap S hj m)).det ≠ 0 := by
    have heq : (Matrix.of fun m l : Fin j => coeff (Finsupp.single l 1) (AffinoidFrames.baseMap S hj m)) =
        Matrix.of fun m c : Fin j => coeff (Finsupp.single (Fin.castLE hj c) 1)
          (Φ ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩) := by
      ext m l
      rw [Matrix.of_apply, Matrix.of_apply, AffinoidFrames.baseMap, fiberCoeff_zero_eq_killCompl_baseEmbedding, coeff_single_one_killCompl]
      rfl
    rw [heq]; exact hdet
  set βO : Fin j → G.O := fun m => ⟨AffinoidFrames.baseMap S hj m, (G.O_eq _).2 (hbdd m)⟩ with hβO
  refine ⟨βO, fun m => rfl, ⟨hP, ?_, ?_, ?_⟩⟩
  · have hc : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => (βO m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ≠ 0 := by
      rw [constantCoeff_jac]; exact hlin
    refine ⟨hc, fun I => ?_⟩
    refine FiberHomogeneity.norm_coeff_le_of_norm_evalAt_le hP (isBdd_jac hbdd) (fun a ha => ?_) I
    obtain ⟨-, -, -, -, -, -, hnorm⟩ := exists_isometry_conj_at_of_det_ne_zero hV hH hP hj t' hsep ηM Φ hfib b (fun m => AffinoidFrames.baseMap S hj m)
      hβ hbdd hlin P hP.ac hP.sph hP.onto (RingHom.id P) (fun x => rfl) a ha
    have hid : (fun m => map (RingHom.id P) (AffinoidFrames.baseMap S hj m)) = fun m => (βO m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
      funext m; rw [MvPowerSeries.map_id]; rfl
    rw [hid] at hnorm
    rw [hnorm, constantCoeff_jac]
  · intro Q _ _ _ i hQ hi a ha
    obtain ⟨g, τ, hg, hτ, hτc, hcmp, -⟩ := exists_isometry_conj_at_of_det_ne_zero hV hH hP hj t' hsep ηM Φ hfib b
      (fun m => AffinoidFrames.baseMap S hj m) hβ hbdd hlin Q hQ.ac hQ.sph hQ.onto i hi a ha
    refine ⟨g, τ, hτc, hg, hτ, fun m => hcmp m, ?_, ?_⟩
    · rintro δ ⟨δ0, hδ0, -⟩; exact absurd hδ0 (Set.notMem_empty _)
    · rintro δ ⟨δ0, hδ0, -⟩; exact absurd hδ0 (Set.notMem_empty _)
  · exact exists_extension_conj_taylor_of_det_ne_zero hV hU hBE hP hj t' hsep ηM Φ hfib b G βO hβ hlin

end Desingularization.SemistableReduction.UniversalPolydiscs

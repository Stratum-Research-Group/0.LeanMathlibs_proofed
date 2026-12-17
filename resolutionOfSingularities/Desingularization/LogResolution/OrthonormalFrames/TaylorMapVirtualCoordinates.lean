import Desingularization.LogResolution.OrthonormalFrames.IsometricPointEmbedding
import Desingularization.LogResolution.OrthonormalFrames.RenameSumEmptyEquiv
import Desingularization.LogResolution.IsometricExtensions.SeparatingBasisOfPowMem
import Desingularization.LogResolution.OrthonormalFrames.CardLtResidueField
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.TaylorCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n}
  {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {E : BigIsometricExtension k P}

lemma charP_subfield [CharP k p] (F : Subfield E.Q) : CharP F p :=
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  RingHom.charP F.subtype F.subtype_injective p

lemma norm_isometric_comp_embedding (g : E.Q ≃ₐ[k] E.Q) (hg : FiberSystems.IsIsometric g) (x : P) : ‖(g.toAlgHom.comp E.i) x‖ = ‖x‖ := by
  show ‖g (E.i x)‖ = ‖x‖
  rw [hg, E.iso]

lemma pointEmbedding_mem_completeField (L : FieldTower S₀ hj w₀ E) (h : K) : L.η h ∈ L.KK := by
  rw [L.KK_eq]; exact (le_sup_right : L.η.fieldRange.toSubfield ≤ _) ⟨h, rfl⟩

theorem exists_taylorMap_and_virtualCoordinates [Fact p.Prime] [CharP k p] (hExistsUniqueTaylorMap : FiberSystems.ExistsUniqueTaylorMap.{u} p) (hFG : FiberSystems.GenericTaylorFiberSystem.{u} k p)
    (hVol : FiberSystems.FiberSystemBaseChangeAndVolume.{u} k p) (hVCF : FiberSystems.VirtualCoordinatesIsFiberSystem.{u} k p) (hU : FiberSystems.IsometryExtends.{u})
    (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hsm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range ι)) (ht : IsSeparatingBasis k t) (L : FieldTower S₀ hj w₀ E) (Y : TaylorCenterData L) :
    ∃ (ε : Fin n ⊕ Fin 0 → L.KK) (tay : L.KK →+* MvPowerSeries (Fin n ⊕ Fin 0) E.Q)
      (Φ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E.Q), Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p ε ∧ (∀ x, constantCoeff (tay x) = x) ∧
      (∀ m, tay (ε m) = C (ε m : E.Q) + X m) ∧ (∀ x I, ‖coeff I (tay x)‖ ≤ ‖x‖) ∧
      Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p L.η Φ ∧
      (∀ h (hh : L.η h ∈ L.KK), tay ⟨L.η h, hh⟩ =
        subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) E.Q)) (Φ h)) ∧
      FiberSystems.IsFiberSystem (⊥ : IntermediateField k K) t L.η Φ ∧
      (∀ m, (ε (Sum.inl m) : E.Q) = Y.ε m) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : CharP L.KK p := charP_subfield L.KK
  obtain ⟨g, hgi, hg⟩ := exists_isIsometric_algEquiv_pointEmbedding hU hp0 L
  have hR : FiberSystems.IsRelativePBasis (⊥ : IntermediateField k K) t := Desingularization.LogResolution.FiberSystems.GenericTaylorMap.isRelativePBasis_bot_of_isSeparatingBasis t ht
  have hF0 : FiberSystems.IsFiberSystem (⊥ : IntermediateField k K) t ι Y.ΦL := (hVCF K P n ι Y.ΦL Y.vc hsm).1 t ht
  have hΨ : ∀ h, Y.ΦL h ∈ L.O := fun h => (L.O_eq _).2 ⟨_, Y.vc.contr h⟩
  have hX : ∀ l, (X l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ∈ L.O := fun l => (L.O_eq _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l)
  let ψ : L.O →+* L.KK := Y.ξL.codRestrict L.KK Y.ξL_mem
  have hψ : ∀ f, (ψ f : E.Q) = Y.ξL f := fun f => rfl
  let ε : Fin n ⊕ Fin 0 → L.KK := Sum.elim (fun l => ψ ⟨X l, hX l⟩) Fin.elim0
  have hεY : ∀ m, (ε (Sum.inl m) : E.Q) = Y.ε m := fun m => by
    show Y.ξL _ = _
    exact (Y.ε_eq m _ rfl).symm
  have hopb : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p ε := by
    have h1 := isOrthonormalPBasis_comp_equiv (sumEmptyEquiv n) Y.opb
    have h2 : Y.ε ∘ sumEmptyEquiv n = ε := by
      funext m
      rcases m with m | m
      · exact Subtype.ext (hεY m).symm
      · exact m.elim0
    rwa [h2] at h1
  obtain ⟨T0, hT0, -⟩ := hExistsUniqueTaylorMap L.KK (Fin n ⊕ Fin 0) ε hopb
  have hψiso : ∀ f : L.O, ‖ψ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) := fun f => Y.ξL_iso f
  have hξC : ∀ c, (L.KK.subtype) (ψ (algebraMap P L.O c)) = E.i c := by
    intro c
    rw [Subfield.subtype_apply, hψ, Y.ξL_c (algebraMap P L.O c) (algebraMap P L.O c)]
    · exact L.ξ_C c
    · show (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) c) = subst Y.c₀ (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) c)
      rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        subst_C]
  have hgξ : ∀ h, g (E.i (ι h)) = (L.KK.subtype) (ψ ⟨Y.ΦL h, hΨ h⟩) := by
    intro h
    rw [hg h, Subfield.subtype_apply, hψ, Y.ξL_L h _ rfl]
  have hsub : FiberSystems.IsIsometric (L.KK.subtype) := fun x => rfl
  obtain ⟨-, -, hQ⟩ := hFG K P n ⊥ t ι Y.ΦL hP hR hF0 hsm L.O L.O_eq hΨ hX L.KK ψ 0 Fin.elim0 T0 hψiso
    hopb hT0
  obtain ⟨η₁, Φ, hη₁, hcoef, hfib⟩ := hQ E.Q L.KK.subtype E.i g E.big hsub hgi hξC hgξ
  have hη : η₁ = L.η := by
    ext h
    rw [hη₁ h, Subfield.subtype_apply, hψ, Y.ξL_L h _ rfl]
  subst hη
  let tay : L.KK →+* MvPowerSeries (Fin n ⊕ Fin 0) E.Q := (MvPowerSeries.map L.KK.subtype).comp T0
  have hmem : ∀ h, L.η h ∈ L.KK := pointEmbedding_mem_completeField L
  have hψη : ∀ h, ψ ⟨Y.ΦL h, hΨ h⟩ = ⟨L.η h, hmem h⟩ := fun h =>
    Subtype.ext (by rw [hψ, Y.ξL_L h _ rfl])
  have hΦ : ∀ h, Φ h = renameSumEmptyEquiv E.Q n (tay ⟨L.η h, hmem h⟩) := by
    intro h
    ext I
    rw [hcoef h I, coeff_renameSumEmptyEquiv, ← hψη h]
    rfl
  let φ : P →ₐ[k] E.Q := g.toAlgHom.comp E.i
  have hφη : φ.comp ι = L.η := by
    ext h
    show g (E.i (ι h)) = _
    rw [hgξ h, hψη h]
    rfl
  have hvc' : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p (φ.comp ι) ((seriesMapAlgHom φ).comp Y.ΦL) := isVirtualCoordinates_comp_of_norm_eq Y.vc φ (norm_isometric_comp_embedding g hgi)
  rw [hφη] at hvc'
  have hvc : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p L.η Φ := (hVol K E.Q n ⊥ t L.η Φ E.big hR hfib (Desingularization.LogResolution.FrameConstructions.ResidueFieldCardComp.cardLtResidueField_range_pointEmbedding L)).2.2.2 rfl _ hvc'
  refine ⟨ε, tay, Φ, hopb, fun x => ?_, fun m => ?_, fun x I => ?_, hvc, fun h hh => ?_, hfib, hεY⟩
  · show constantCoeff (MvPowerSeries.map L.KK.subtype (T0 x)) = x
    rw [constantCoeff_map, hT0.const]
    rfl
  · show MvPowerSeries.map L.KK.subtype (T0 (ε m)) = _
    rw [hT0.gen, map_add, map_C, map_X]
    rfl
  · show ‖coeff I (MvPowerSeries.map L.KK.subtype (T0 x))‖ ≤ ‖x‖
    rw [coeff_map]
    exact hT0.le x I
  · rw [hΦ h, ← renameSumEmptyEquiv_symm_apply]
    exact ((renameSumEmptyEquiv E.Q n).symm_apply_apply _).symm
end

end Desingularization.LogResolution.DeckTransformations.TaylorCoordinates

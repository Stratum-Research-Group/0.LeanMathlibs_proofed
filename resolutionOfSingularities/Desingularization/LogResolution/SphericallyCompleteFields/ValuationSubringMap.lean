import Desingularization.LogResolution.OrthonormalPBasis.FrameReductionDegreeBound
import Desingularization.LogResolution.SphericallyCompleteFields.FrameDistance
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AdditivePolynomials.PivotBasis MvPolynomial

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.WoundFrameReduction

section
variable {m : ℕ}

lemma spanMap_eq_span_image_map_span {κ R : Type u} [Field κ] [CommRing R] (ψ : κ →+* R)
    (J : Set (MvPolynomial (Fin m) κ)) :
    spanMap ψ J = Submodule.span R (map ψ '' (Submodule.span κ J : Set (MvPolynomial (Fin m) κ))) := by
  show Submodule.span R (map ψ '' J) = _
  apply le_antisymm
  · exact Submodule.span_mono (Set.image_mono Submodule.subset_span)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨P, hP, rfl⟩
    induction hP using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]; exact Submodule.smul_mem _ _ hx

lemma isWound_congr_of_span_eq {κ : Type u} [Field κ] {J₁ J₂ : Set (MvPolynomial (Fin m) κ)}
    (h : Submodule.span κ J₁ = Submodule.span κ J₂) : IsWound J₁ ↔ IsWound J₂ := by
  have he : ∀ (R : Type u) [CommRing R] (ψ : κ →+* R), spanMap ψ J₁ = spanMap ψ J₂ := fun R _ ψ => by
    rw [spanMap_eq_span_image_map_span, spanMap_eq_span_image_map_span, h]
  unfold IsWound MemUnitriangularStabilizer
  simp only [he]

lemma spanMap_id {κ : Type u} [Field κ] (J : Set (MvPolynomial (Fin m) κ)) :
    spanMap (RingHom.id κ) J = Submodule.span κ J := by
  show Submodule.span κ (map (RingHom.id κ) '' J) = _
  simp [MvPolynomial.map_id]

end

section
variable {E S : Type u} [NormedField E] [IsUltrametricDist E] [NormedField S] [IsUltrametricDist S]
  (T : E →+* S) (hT : ∀ x, ‖T x‖ = ‖x‖)

noncomputable def valuationSubringMap : normValuationSubring E →+* normValuationSubring S :=
  (T.comp (normValuationSubring E).subtype).codRestrict (normValuationSubring S) (fun a => mem_normValuationSubring_iff.2 (by
    show ‖T (a : E)‖ ≤ 1
    rw [hT]; exact mem_normValuationSubring_iff.1 a.2))

lemma coe_valuationSubringMap (a : normValuationSubring E) : ((valuationSubringMap T hT a : normValuationSubring S) : S) = T a := rfl

lemma isLocalHom_residue_comp_valuationSubringMap : IsLocalHom ((IsLocalRing.residue (normValuationSubring S)).comp (valuationSubringMap T hT)) := by
  refine ⟨fun a ha => (isUnit_normValuationSubring_iff a).2 ?_⟩
  have h1 : IsLocalRing.residue (normValuationSubring S) (valuationSubringMap T hT a) ≠ 0 := ha.ne_zero
  have := (residue_ne_zero_iff_norm_eq_one _).1 h1
  rwa [coe_valuationSubringMap, hT] at this

noncomputable def residueFieldMap : Desingularization.NonarchimedeanAnalysis.NormResidueField E →+* Desingularization.NonarchimedeanAnalysis.NormResidueField S :=
  @IsLocalRing.ResidueField.lift _ _ _ _ _ ((IsLocalRing.residue (normValuationSubring S)).comp (valuationSubringMap T hT))
    (isLocalHom_residue_comp_valuationSubringMap T hT)

lemma residueFieldMap_residue (a : normValuationSubring E) :
    residueFieldMap T hT (IsLocalRing.residue (normValuationSubring E) a) = IsLocalRing.residue (normValuationSubring S) (valuationSubringMap T hT a) := rfl

end

section
variable {p : ℕ} [hp : Fact p.Prime]

theorem isOrthonormalPBasis_sumElim_empty {S : Type u} [NormedField S] {n : ℕ} (w : Fin n → S) (hw : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p w) :
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim w (Fin.elim0 : Fin 0 → S)) := by
  have := ShrinkingRadius.isOrthonormalPBasis_comp_equiv (Equiv.sumEmpty (Fin n) (Fin 0)) w hw
  convert this using 1
  funext i; rcases i with i | i
  · rfl
  · exact i.elim0

end
end Desingularization.LogResolution.AdditivePolynomials.WoundFrameReduction

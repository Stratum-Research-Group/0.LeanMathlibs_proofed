import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.UltrametricReductionBound
import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.OrthonormalBasisMap
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.ReducedBasisExtension MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.WoundTorus

section
variable {m : ℕ}

lemma extension_span {κ R : Type u} [Field κ] [CommRing R] (ψ : κ →+* R)
    (J : Set (MvPolynomial (Fin m) κ)) :
    extension ψ J = Submodule.span R (map ψ '' (Submodule.span κ J : Set (MvPolynomial (Fin m) κ))) := by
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

lemma isWound_congr {κ : Type u} [Field κ] {J₁ J₂ : Set (MvPolynomial (Fin m) κ)}
    (h : Submodule.span κ J₁ = Submodule.span κ J₂) : IsWound J₁ ↔ IsWound J₂ := by
  have he : ∀ (R : Type u) [CommRing R] (ψ : κ →+* R), extension ψ J₁ = extension ψ J₂ := fun R _ ψ => by
    rw [extension_span, extension_span, h]
  unfold IsWound Stabilizer
  simp only [he]

lemma extension_id_eq {κ : Type u} [Field κ] (J : Set (MvPolynomial (Fin m) κ)) :
    extension (RingHom.id κ) J = Submodule.span κ J := by
  show Submodule.span κ (map (RingHom.id κ) '' J) = _
  simp [MvPolynomial.map_id]

end

section
variable {E S : Type u} [NormedField E] [IsUltrametricDist E] [NormedField S] [IsUltrametricDist S]
  (T : E →+* S) (hT : ∀ x, ‖T x‖ = ‖x‖)

noncomputable def torusIntegralModel : extensionIntegers E →+* extensionIntegers S :=
  (T.comp (extensionIntegers E).subtype).codRestrict (extensionIntegers S) (fun a => mem_integers.2 (by
    show ‖T (a : E)‖ ≤ 1
    rw [hT]; exact mem_integers.1 a.2))

lemma coe_apply (a : extensionIntegers E) : ((torusIntegralModel T hT a : extensionIntegers S) : S) = T a := rfl

lemma isLocalRing_base : IsLocalHom ((IsLocalRing.residue (extensionIntegers S)).comp (torusIntegralModel T hT)) := by
  refine ⟨fun a ha => (isUnit_integers_iff a).2 ?_⟩
  have h1 : IsLocalRing.residue (extensionIntegers S) (torusIntegralModel T hT a) ≠ 0 := ha.ne_zero
  have := (residue_ne_zero_iff_norm_eq_one _).1 h1
  rwa [coe_apply, hT] at this

noncomputable def torusMap : residue E →+* residue S :=
  @IsLocalRing.ResidueField.lift _ _ _ _ _ ((IsLocalRing.residue (extensionIntegers S)).comp (torusIntegralModel T hT))
    (isLocalRing_base T hT)

lemma residue_comparisonMap (a : extensionIntegers E) :
    torusMap T hT (IsLocalRing.residue (extensionIntegers E) a) = IsLocalRing.residue (extensionIntegers S) (torusIntegralModel T hT a) := rfl

end

section
variable {p : ℕ} [hp : Fact p.Prime]

theorem orthogonalPowerBasis_coeff_zero {S : Type u} [NormedField S] {n : ℕ} (w : Fin n → S) (hw : IsOrthogonalBasis p w) :
    IsOrthogonalBasis p (Sum.elim w (Fin.elim0 : Fin 0 → S)) := by
  have := OrthonormalBasisLattice.isOrthonormalBasis_reindex (Equiv.sumEmpty (Fin n) (Fin 0)) w hw
  convert this using 1
  funext i; rcases i with i | i
  · rfl
  · exact i.elim0

end
end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.WoundTorus

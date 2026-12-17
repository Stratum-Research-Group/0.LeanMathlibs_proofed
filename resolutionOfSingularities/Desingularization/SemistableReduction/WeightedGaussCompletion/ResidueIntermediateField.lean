import Desingularization.SemistableReduction.WeightedGaussCompletion.OrthogonalFrame
import Desingularization.SemistableReduction.WeightedGaussCompletion.AlgebraicityUnderMaps
import Desingularization.SemistableReduction.WeightedGaussCompletion.LowerSpanApproximation
import Desingularization.SemistableReduction.WeightedGaussCompletion.ResidueAlgebraicIndependence
open Polynomial Filter Topology
open Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

namespace SimpleRootSetup
variable (S : SimpleRootSetup K)

noncomputable abbrev perfectResidueField : Subfield (Desingularization.NonarchimedeanAnalysis.NormResidueField K) := residueSubfield S.P

theorem perfectSubfield_le_compositumClosureAdjoinRoot : S.P ≤ S.compositumClosureAdjoinRoot := fun _ hx => S.compositum_le_compositumClosureAdjoinRoot (S.perfectSubfield_le_compositum hx)

noncomputable def residueIntermediateField : IntermediateField S.perfectResidueField (Desingularization.NonarchimedeanAnalysis.NormResidueField K) :=
  Subfield.toIntermediateField (residueSubfield S.compositumClosureAdjoinRoot) fun x => residueSubfield_mono S.perfectSubfield_le_compositumClosureAdjoinRoot x.2

noncomputable def intermediateResidueFieldAmbient (hPK1 : S.P ≤ S.baseClosureAdjoinRoot) : IntermediateField S.perfectResidueField (Desingularization.NonarchimedeanAnalysis.NormResidueField K) :=
  Subfield.toIntermediateField (residueSubfield S.baseClosureAdjoinRoot) fun x => residueSubfield_mono hPK1 x.2

theorem intermediateResidueFieldAmbient_le (hPK1 : S.P ≤ S.baseClosureAdjoinRoot) : S.intermediateResidueFieldAmbient hPK1 ≤ S.residueIntermediateField := fun x hx => residueSubfield_mono S.baseClosureAdjoinRoot_le_compositumClosureAdjoinRoot hx

noncomputable def intermediateResidueField (hPK1 : S.P ≤ S.baseClosureAdjoinRoot) : IntermediateField S.perfectResidueField S.residueIntermediateField := IntermediateField.restrict (S.intermediateResidueFieldAmbient_le hPK1)

theorem mem_intermediateResidueField (hPK1 : S.P ≤ S.baseClosureAdjoinRoot) (y : S.residueIntermediateField) : y ∈ S.intermediateResidueField hPK1 ↔ (y : Desingularization.NonarchimedeanAnalysis.NormResidueField K) ∈ residueSubfield S.baseClosureAdjoinRoot :=
  IntermediateField.mem_restrict _ y

end SimpleRootSetup

namespace SimpleRootSetup
variable (S : SimpleRootSetup K)

theorem mem_residueIntermediateField {x : Desingularization.NonarchimedeanAnalysis.NormResidueField K} : x ∈ S.residueIntermediateField ↔ x ∈ residueSubfield S.compositumClosureAdjoinRoot := Iff.rfl

noncomputable def residueAlgEquiv (σ : S.compositumClosureAdjoinRoot ≃+* S.compositumClosureAdjoinRoot) (hσ : IsImageFixingIsometry S σ) : S.residueIntermediateField ≃ₐ[S.perfectResidueField] S.residueIntermediateField where
  toFun u := ⟨(residueEquiv σ hσ.iso ⟨u.1, u.2⟩ : Desingularization.NonarchimedeanAnalysis.NormResidueField K), (residueEquiv σ hσ.iso ⟨u.1, u.2⟩).2⟩
  invFun u := ⟨((residueEquiv σ hσ.iso).symm ⟨u.1, u.2⟩ : Desingularization.NonarchimedeanAnalysis.NormResidueField K), ((residueEquiv σ hσ.iso).symm ⟨u.1, u.2⟩).2⟩
  left_inv u := by
    apply Subtype.ext
    show ((residueEquiv σ hσ.iso).symm (residueEquiv σ hσ.iso ⟨u.1, u.2⟩) : Desingularization.NonarchimedeanAnalysis.NormResidueField K) = u.1
    rw [RingEquiv.symm_apply_apply]
  right_inv u := by
    apply Subtype.ext
    show ((residueEquiv σ hσ.iso) ((residueEquiv σ hσ.iso).symm ⟨u.1, u.2⟩) : Desingularization.NonarchimedeanAnalysis.NormResidueField K) = u.1
    rw [RingEquiv.apply_symm_apply]
  map_mul' u v := by
    apply Subtype.ext
    change ((residueEquiv σ hσ.iso (⟨u.1, u.2⟩ * ⟨v.1, v.2⟩)) : Desingularization.NonarchimedeanAnalysis.NormResidueField K) = _
    rw [map_mul]; rfl
  map_add' u v := by
    apply Subtype.ext
    change ((residueEquiv σ hσ.iso (⟨u.1, u.2⟩ + ⟨v.1, v.2⟩)) : Desingularization.NonarchimedeanAnalysis.NormResidueField K) = _
    rw [map_add]; rfl
  commutes' r := by
    apply Subtype.ext
    obtain ⟨c, hc, hc1, hcr⟩ := r.2
    change (residueEquiv σ hσ.iso ⟨(r : Desingularization.NonarchimedeanAnalysis.NormResidueField K), _⟩ : Desingularization.NonarchimedeanAnalysis.NormResidueField K) = (r : Desingularization.NonarchimedeanAnalysis.NormResidueField K)
    have hcH : c ∈ S.compositumClosureAdjoinRoot := S.perfectSubfield_le_compositumClosureAdjoinRoot hc
    rw [residueEquiv_residue σ hσ.iso _ ⟨c, hcH⟩ hc1 hcr, ← hcr]
    by_cases h0 : c = 0
    · have : (⟨c, hcH⟩ : S.compositumClosureAdjoinRoot) = 0 := Subtype.ext (by show c = ((0 : S.compositumClosureAdjoinRoot) : K); rw [h0]; simp)
      rw [this, map_zero]; simp [h0]
    · have hne : (⟨c, hcH⟩ : S.compositumClosureAdjoinRoot) ≠ 0 := fun h => h0 (by have := congrArg Subtype.val h; simpa using this)
      have hp := hσ.pfix ⟨c, hcH⟩ hc hne
      exact (residue_eq_residue_iff (by rw [hσ.iso]; exact hc1) hc1).2 (lt_of_lt_of_le hp hc1)

theorem residueAlgEquiv_apply_residue (σ : S.compositumClosureAdjoinRoot ≃+* S.compositumClosureAdjoinRoot) (hσ : IsImageFixingIsometry S σ) (z : S.compositumClosureAdjoinRoot) (hz : ‖(z : K)‖ ≤ 1) :
    (S.residueAlgEquiv σ hσ ⟨residue (z : K), residue_mem_residueSubfield z.2 hz⟩ : Desingularization.NonarchimedeanAnalysis.NormResidueField K) = residue (σ z : K) :=
  residueEquiv_residue σ hσ.iso _ z hz rfl

theorem isImageFixingIsometry_coe (σ : imageFixingIsometrySubgroup S) : IsImageFixingIsometry S σ.1 := σ.2

noncomputable def residueAlgEquivHom : imageFixingIsometrySubgroup S →* (S.residueIntermediateField ≃ₐ[S.perfectResidueField] S.residueIntermediateField) where
  toFun σ := S.residueAlgEquiv σ.1 (S.isImageFixingIsometry_coe σ)
  map_one' := by
    ext u
    obtain ⟨z, hz1, hzu⟩ := exists_norm_le_one_residue_eq (⟨u.1, u.2⟩ : residueSubfield S.compositumClosureAdjoinRoot)
    have hu : u = ⟨residue (z : K), residue_mem_residueSubfield z.2 hz1⟩ := Subtype.ext hzu.symm
    show (S.residueAlgEquiv (1 : imageFixingIsometrySubgroup S).1 (S.isImageFixingIsometry_coe 1) u : Desingularization.NonarchimedeanAnalysis.NormResidueField K) = u
    rw [hu, S.residueAlgEquiv_apply_residue _ _ z hz1]; rfl
  map_mul' a b := by
    ext u
    obtain ⟨z, hz1, hzu⟩ := exists_norm_le_one_residue_eq (⟨u.1, u.2⟩ : residueSubfield S.compositumClosureAdjoinRoot)
    have hu : u = ⟨residue (z : K), residue_mem_residueSubfield z.2 hz1⟩ := Subtype.ext hzu.symm
    show (S.residueAlgEquiv (a * b).1 (S.isImageFixingIsometry_coe (a * b)) u : Desingularization.NonarchimedeanAnalysis.NormResidueField K) =
      (S.residueAlgEquiv a.1 (S.isImageFixingIsometry_coe a) (S.residueAlgEquiv b.1 (S.isImageFixingIsometry_coe b) u) : Desingularization.NonarchimedeanAnalysis.NormResidueField K)
    rw [hu, S.residueAlgEquiv_apply_residue _ _ z hz1]
    have e : S.residueAlgEquiv b.1 (S.isImageFixingIsometry_coe b) ⟨residue (z : K), residue_mem_residueSubfield z.2 hz1⟩ =
        ⟨residue (b.1 z : K), residue_mem_residueSubfield (b.1 z).2 (by rw [(S.isImageFixingIsometry_coe b).iso]; exact hz1)⟩ :=
      Subtype.ext (S.residueAlgEquiv_apply_residue b.1 (S.isImageFixingIsometry_coe b) z hz1)
    rw [e, S.residueAlgEquiv_apply_residue _ _ (b.1 z) (by rw [(S.isImageFixingIsometry_coe b).iso]; exact hz1)]; rfl

end SimpleRootSetup

end Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

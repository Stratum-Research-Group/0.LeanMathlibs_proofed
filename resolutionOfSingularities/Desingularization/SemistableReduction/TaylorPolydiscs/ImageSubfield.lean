import Desingularization.SemistableReduction.TaylorPolydiscs.MaximalValuedFieldApproximation
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.RestrictedExpansion

variable {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {m : ℕ}

section
variable (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P)

lemma mul_mem_tensorSpan {x y : MvPowerSeries (Fin m) P} (hx : x ∈ tensorSpan Ψ) (hy : y ∈ tensorSpan Ψ) : x * y ∈ tensorSpan Ψ := by
  have := Submodule.mul_mem_mul hx hy
  rw [tensorSpan, Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
  exact ⟨a * b, map_mul Ψ a b⟩

lemma one_mem_tensorSpan : (1 : MvPowerSeries (Fin m) P) ∈ tensorSpan Ψ := Submodule.subset_span ⟨1, map_one Ψ⟩

lemma apply_mem_tensorSpan (h : L) : Ψ h ∈ tensorSpan Ψ := Submodule.subset_span ⟨h, rfl⟩

noncomputable def tensorSpectrumSubalgebra : Subalgebra P (MvPowerSeries (Fin m) P) :=
  (tensorSpan Ψ).toSubalgebra (one_mem_tensorSpan Ψ) fun _ _ => mul_mem_tensorSpan Ψ

lemma isBdd_of_mem_tensorSpan {η : L →ₐ[k] P} (hc : ∀ h I, ‖coeff I (Ψ h)‖ ≤ ‖η h‖) {x : MvPowerSeries (Fin m) P}
    (hx : x ∈ tensorSpan Ψ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs x := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨h, rfl⟩ := hx; exact ⟨_, hc h⟩
  | zero => exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero
  | add x y _ _ hx hy => exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add hx hy
  | smul a x _ hx => exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul a hx

end

section
variable {p : ℕ} (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p m P) (hle : tensorSpectrumSubalgebra Ψ ≤ G.O)

noncomputable def spanToGaussField : tensorSpectrumSubalgebra Ψ →+* G.E := G.ψ.comp (Subalgebra.inclusion hle).toRingHom

lemma norm_spanToGaussField (t : tensorSpectrumSubalgebra Ψ) : ‖spanToGaussField Ψ G hle t‖ = Desingularization.NonarchimedeanAnalysis.supNorm (t : MvPowerSeries (Fin m) P) := G.iso _

noncomputable def imageSubfield : Subfield G.E := Subfield.closure ((spanToGaussField Ψ G hle).range : Set G.E)

noncomputable def spanToGeneratedSubfield : tensorSpectrumSubalgebra Ψ →+* imageSubfield Ψ G hle :=
  (spanToGaussField Ψ G hle).codRestrict (imageSubfield Ψ G hle) fun t => Subfield.subset_closure ⟨t, rfl⟩

lemma coe_spanToGeneratedSubfield (t : tensorSpectrumSubalgebra Ψ) : (spanToGeneratedSubfield Ψ G hle t : G.E) = spanToGaussField Ψ G hle t := rfl

lemma norm_spanToGeneratedSubfield (t : tensorSpectrumSubalgebra Ψ) : ‖spanToGeneratedSubfield Ψ G hle t‖ = Desingularization.NonarchimedeanAnalysis.supNorm (t : MvPowerSeries (Fin m) P) := norm_spanToGaussField Ψ G hle t

noncomputable instance instAlgebraImageSubfield : Algebra P (imageSubfield Ψ G hle) :=
  ((spanToGeneratedSubfield Ψ G hle).comp (algebraMap P (tensorSpectrumSubalgebra Ψ))).toAlgebra

lemma algebraMap_imageSubfield (c : P) : algebraMap P (imageSubfield Ψ G hle) c = spanToGeneratedSubfield Ψ G hle (algebraMap P (tensorSpectrumSubalgebra Ψ) c) := rfl

lemma norm_algebraMap_imageSubfield (c : P) : ‖algebraMap P (imageSubfield Ψ G hle) c‖ = ‖c‖ := by
  rw [algebraMap_imageSubfield, norm_spanToGeneratedSubfield]
  show Desingularization.NonarchimedeanAnalysis.supNorm (algebraMap P (MvPowerSeries (Fin m) P) c) = ‖c‖
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]

noncomputable instance instNormedAlgebraImageSubfield : NormedAlgebra P (imageSubfield Ψ G hle) :=
  { instAlgebraImageSubfield Ψ G hle with
    norm_smul_le := fun c x => by
      rw [Algebra.smul_def, norm_mul, norm_algebraMap_imageSubfield] }

noncomputable def toImageSubfieldAlgHom : tensorSpectrumSubalgebra Ψ →ₐ[P] imageSubfield Ψ G hle :=
  { spanToGeneratedSubfield Ψ G hle with commutes' := fun c => rfl }

lemma toImageSubfieldAlgHom_apply (t : tensorSpectrumSubalgebra Ψ) : toImageSubfieldAlgHom Ψ G hle t = spanToGeneratedSubfield Ψ G hle t := rfl

lemma exists_mem_range_eq_div (x : imageSubfield Ψ G hle) : ∃ a ∈ (toImageSubfieldAlgHom Ψ G hle).range, ∃ b ∈ (toImageSubfieldAlgHom Ψ G hle).range, x = a / b := by
  obtain ⟨y, hy, w, hw, e⟩ := Subfield.mem_closure_iff.1 x.2
  rw [Subring.closure_eq] at hy hw
  obtain ⟨t1, rfl⟩ := hy
  obtain ⟨t2, rfl⟩ := hw
  refine ⟨_, ⟨t1, rfl⟩, _, ⟨t2, rfl⟩, Subtype.ext ?_⟩
  rw [Subfield.coe_div]; exact e.symm

end

end Desingularization.SemistableReduction.UniversalPolydiscs.RestrictedExpansion

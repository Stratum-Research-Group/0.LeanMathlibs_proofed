import Desingularization.LogResolution.IsometricExtensions.AlgebraicAdjoinApproximation
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.ImageSubfieldExpansion

variable {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {m : ℕ}

section
variable (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P)

lemma mul_mem_spanRange {x y : MvPowerSeries (Fin m) P} (hx : x ∈ spanRange Ψ) (hy : y ∈ spanRange Ψ) : x * y ∈ spanRange Ψ := by
  have := Submodule.mul_mem_mul hx hy
  rw [spanRange, Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
  exact ⟨a * b, map_mul Ψ a b⟩

lemma one_mem_spanRange : (1 : MvPowerSeries (Fin m) P) ∈ spanRange Ψ := Submodule.subset_span ⟨1, map_one Ψ⟩

lemma mem_spanRange (h : L) : Ψ h ∈ spanRange Ψ := Submodule.subset_span ⟨h, rfl⟩

noncomputable def tensorSubalgebra : Subalgebra P (MvPowerSeries (Fin m) P) :=
  (spanRange Ψ).toSubalgebra (one_mem_spanRange Ψ) fun _ _ => mul_mem_spanRange Ψ

lemma hasBoundedCoeffs_of_mem_spanRange {η : L →ₐ[k] P} (hc : ∀ h I, ‖coeff I (Ψ h)‖ ≤ ‖η h‖) {x : MvPowerSeries (Fin m) P}
    (hx : x ∈ spanRange Ψ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs x := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨h, rfl⟩ := hx; exact ⟨_, hc h⟩
  | zero => exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero
  | add x y _ _ hx hy => exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add hx hy
  | smul a x _ hx => exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul a hx

end

section
variable {p : ℕ} (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p m P) (hle : tensorSubalgebra Ψ ≤ G.O)

noncomputable def gaussRingHom : tensorSubalgebra Ψ →+* G.E := G.ψ.comp (Subalgebra.inclusion hle).toRingHom

lemma norm_gaussRingHom (t : tensorSubalgebra Ψ) : ‖gaussRingHom Ψ G hle t‖ = Desingularization.NonarchimedeanAnalysis.supNorm (t : MvPowerSeries (Fin m) P) := G.iso _

noncomputable def imageSubfield : Subfield G.E := Subfield.closure ((gaussRingHom Ψ G hle).range : Set G.E)

noncomputable def gaussRingHomToImage : tensorSubalgebra Ψ →+* imageSubfield Ψ G hle :=
  (gaussRingHom Ψ G hle).codRestrict (imageSubfield Ψ G hle) fun t => Subfield.subset_closure ⟨t, rfl⟩

lemma coe_gaussRingHomToImage (t : tensorSubalgebra Ψ) : (gaussRingHomToImage Ψ G hle t : G.E) = gaussRingHom Ψ G hle t := rfl

lemma norm_gaussRingHomToImage (t : tensorSubalgebra Ψ) : ‖gaussRingHomToImage Ψ G hle t‖ = Desingularization.NonarchimedeanAnalysis.supNorm (t : MvPowerSeries (Fin m) P) := norm_gaussRingHom Ψ G hle t

noncomputable instance instAlgebraImageSubfield : Algebra P (imageSubfield Ψ G hle) :=
  ((gaussRingHomToImage Ψ G hle).comp (algebraMap P (tensorSubalgebra Ψ))).toAlgebra

lemma algebraMap_imageSubfield (c : P) : algebraMap P (imageSubfield Ψ G hle) c = gaussRingHomToImage Ψ G hle (algebraMap P (tensorSubalgebra Ψ) c) := rfl

lemma norm_algebraMap_imageSubfield (c : P) : ‖algebraMap P (imageSubfield Ψ G hle) c‖ = ‖c‖ := by
  rw [algebraMap_imageSubfield, norm_gaussRingHomToImage]
  show Desingularization.NonarchimedeanAnalysis.supNorm (algebraMap P (MvPowerSeries (Fin m) P) c) = ‖c‖
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]

noncomputable instance instNormedAlgebraImageSubfield : NormedAlgebra P (imageSubfield Ψ G hle) :=
  { instAlgebraImageSubfield Ψ G hle with
    norm_smul_le := fun c x => by
      rw [Algebra.smul_def, norm_mul, norm_algebraMap_imageSubfield] }

noncomputable def gaussAlgHom : tensorSubalgebra Ψ →ₐ[P] imageSubfield Ψ G hle :=
  { gaussRingHomToImage Ψ G hle with commutes' := fun c => rfl }

lemma gaussAlgHom_apply (t : tensorSubalgebra Ψ) : gaussAlgHom Ψ G hle t = gaussRingHomToImage Ψ G hle t := rfl

lemma exists_eq_div_of_mem_range_gaussAlgHom (x : imageSubfield Ψ G hle) : ∃ a ∈ (gaussAlgHom Ψ G hle).range, ∃ b ∈ (gaussAlgHom Ψ G hle).range, x = a / b := by
  obtain ⟨y, hy, w, hw, e⟩ := Subfield.mem_closure_iff.1 x.2
  rw [Subring.closure_eq] at hy hw
  obtain ⟨t1, rfl⟩ := hy
  obtain ⟨t2, rfl⟩ := hw
  refine ⟨_, ⟨t1, rfl⟩, _, ⟨t2, rfl⟩, Subtype.ext ?_⟩
  rw [Subfield.coe_div]; exact e.symm

end

end Desingularization.LogResolution.FiberSystems.ImageSubfieldExpansion

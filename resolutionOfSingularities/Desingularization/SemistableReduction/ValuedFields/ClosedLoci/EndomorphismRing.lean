import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.ImmediateExtension
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.HullEndomorphisms

variable {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {m : ℕ}

section
variable (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P)

lemma specialization_mul {x y : MvPowerSeries (Fin m) P} (hx : x ∈ specialization Ψ) (hy : y ∈ specialization Ψ) : x * y ∈ specialization Ψ := by
  have := Submodule.mul_mem_mul hx hy
  rw [specialization, Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
  exact ⟨a * b, map_mul Ψ a b⟩

lemma specialization_one : (1 : MvPowerSeries (Fin m) P) ∈ specialization Ψ := Submodule.subset_span ⟨1, map_one Ψ⟩

lemma specialization_mem (h : L) : Ψ h ∈ specialization Ψ := Submodule.subset_span ⟨h, rfl⟩

noncomputable def SpecAlgebra : Subalgebra P (MvPowerSeries (Fin m) P) :=
  (specialization Ψ).toSubalgebra (specialization_one Ψ) fun _ _ => specialization_mul Ψ

lemma specialization_isBounded {η : L →ₐ[k] P} (hc : ∀ h I, ‖coeff I (Ψ h)‖ ≤ ‖η h‖) {x : MvPowerSeries (Fin m) P}
    (hx : x ∈ specialization Ψ) : IsBounded x := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨h, rfl⟩ := hx; exact ⟨_, hc h⟩
  | zero => exact hasBoundedCoeffs_zero
  | add x y _ _ hx hy => exact hasBoundedCoeffs_add hx hy
  | smul a x _ hx => exact hasBoundedCoeffs_smul a hx

end

section
variable {p : ℕ} (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) (G : GlobalFrames.GlobalFrame p m P) (hle : SpecAlgebra Ψ ≤ G.O)

noncomputable def chartMapSpec : SpecAlgebra Ψ →+* G.E := G.ψ.comp (Subalgebra.inclusion hle).toRingHom

lemma norm_psiSeries (t : SpecAlgebra Ψ) : ‖chartMapSpec Ψ G hle t‖ = supNorm (t : MvPowerSeries (Fin m) P) := G.iso _

noncomputable def EndomorphismRing : Subfield G.E := Subfield.closure ((chartMapSpec Ψ G hle).range : Set G.E)

noncomputable def chartMapEndomorphism : SpecAlgebra Ψ →+* EndomorphismRing Ψ G hle :=
  (chartMapSpec Ψ G hle).codRestrict (EndomorphismRing Ψ G hle) fun t => Subfield.subset_closure ⟨t, rfl⟩

lemma coe_psiExtension (t : SpecAlgebra Ψ) : (chartMapEndomorphism Ψ G hle t : G.E) = chartMapSpec Ψ G hle t := rfl

lemma norm_psiExtension (t : SpecAlgebra Ψ) : ‖chartMapEndomorphism Ψ G hle t‖ = supNorm (t : MvPowerSeries (Fin m) P) :=
  norm_psiSeries Ψ G hle t

noncomputable instance instAlgebraEndomorphismRing : Algebra P (EndomorphismRing Ψ G hle) :=
  ((chartMapEndomorphism Ψ G hle).comp (algebraMap P (SpecAlgebra Ψ))).toAlgebra

lemma algebraMap_extension (c : P) :
    algebraMap P (EndomorphismRing Ψ G hle) c = chartMapEndomorphism Ψ G hle (algebraMap P (SpecAlgebra Ψ) c) := rfl

lemma norm_algebraMap_extension (c : P) : ‖algebraMap P (EndomorphismRing Ψ G hle) c‖ = ‖c‖ := by
  rw [algebraMap_extension, norm_psiExtension]
  show supNorm (algebraMap P (MvPowerSeries (Fin m) P) c) = ‖c‖
  rw [algebraMap_powerSeries, supNorm_C]

noncomputable instance instNormedAlgebraEndomorphismRing : NormedAlgebra P (EndomorphismRing Ψ G hle) :=
  { instAlgebraEndomorphismRing Ψ G hle with
    norm_smul_le := fun c x => by
      rw [Algebra.smul_def, norm_mul, norm_algebraMap_extension] }

noncomputable def chartMapAlgebra : SpecAlgebra Ψ →ₐ[P] EndomorphismRing Ψ G hle :=
  { chartMapEndomorphism Ψ G hle with commutes' := fun c => rfl }

lemma psiAlgebra_apply (t : SpecAlgebra Ψ) : chartMapAlgebra Ψ G hle t = chartMapEndomorphism Ψ G hle t := rfl

lemma quotient_extension (x : EndomorphismRing Ψ G hle) :
    ∃ a ∈ (chartMapAlgebra Ψ G hle).range, ∃ b ∈ (chartMapAlgebra Ψ G hle).range, x = a / b := by
  obtain ⟨y, hy, w, hw, e⟩ := Subfield.mem_closure_iff.1 x.2
  rw [Subring.closure_eq] at hy hw
  obtain ⟨t1, rfl⟩ := hy
  obtain ⟨t2, rfl⟩ := hw
  refine ⟨_, ⟨t1, rfl⟩, _, ⟨t2, rfl⟩, Subtype.ext ?_⟩
  rw [Subfield.coe_div]; exact e.symm

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.HullEndomorphisms

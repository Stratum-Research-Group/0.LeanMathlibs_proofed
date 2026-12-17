import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.EndomorphismRing
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.HullEndomorphisms

variable {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {m : ℕ}

theorem exists_approximation {p : ℕ} [CharP k p] (hS : stabilizer.{u} p) (hP3 : cubicPolynomial.{u})
    (B : IntermediateField k L) (y : Fin m → L) (η : L →ₐ[k] P)
    (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) (hbig : LargeAction k P) (hsep : IsRelativelySeparating B y) (hctr : IsContraction B η Ψ)
    (G : GlobalFrames.GlobalFrame p m P) (hv : Fin m → MvPowerSeries (Fin m) P) (hgen : GeneratesAlgebra Ψ hv)
    (x : MvPowerSeries (Fin m) P) (hx : x ∈ specialization Ψ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Gp : MvPolynomial (Fin m) P, supNorm (x - MvPolynomial.aeval hv Gp) < ε := by
  classical
  have hle : SpecAlgebra Ψ ≤ G.O := fun x hx => (G.O_eq x).2 (specialization_isBounded Ψ hctr.contr hx)
  have _ : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have hM : IsMaximallyComplete P := ⟨hbig.ac, hbig.sph, hbig.onto⟩
  set F := EndomorphismRing Ψ G hle
  set φA := chartMapAlgebra Ψ G hle
  let hvS : Fin m → SpecAlgebra Ψ := fun a => ⟨hv a, (hgen.1 a).1⟩
  let z : Fin m → F := fun a => φA (hvS a)
  have haev : ∀ Gp : MvPolynomial (Fin m) P,
      MvPolynomial.aeval z Gp = φA (MvPolynomial.aeval hvS Gp) := fun Gp => by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have hcoe : ∀ Gp : MvPolynomial (Fin m) P,
      ((MvPolynomial.aeval hvS Gp : SpecAlgebra Ψ) : MvPowerSeries (Fin m) P) = MvPolynomial.aeval hv Gp :=
    fun Gp => by
      have := DFunLike.congr_fun (MvPolynomial.comp_aeval hvS (SpecAlgebra Ψ).val) Gp
      exact this
  have hnorm : ∀ t : SpecAlgebra Ψ, ‖φA t‖ = supNorm (t : MvPowerSeries (Fin m) P) := fun t => norm_psiExtension Ψ G hle t
  have hbS : ∀ t : SpecAlgebra Ψ, IsBounded (t : MvPowerSeries (Fin m) P) := fun t => specialization_isBounded Ψ hctr.contr t.2
  have hg : ∀ (Gp : MvPolynomial (Fin m) P) I, ‖Gp.coeff I‖ ≤ ‖MvPolynomial.aeval z Gp‖ := by
    intro Gp I
    obtain ⟨J, hJ⟩ := hgen.2.1.2 Gp I
    rw [haev, hnorm, hcoe]
    exact hJ.trans (norm_coeff_le_supNorm (by rw [← hcoe]; exact hbS _) J)
  have hz1 : ∀ a, ‖z a‖ ≤ 1 := fun a => by
    show ‖φA (hvS a)‖ ≤ 1
    rw [hnorm]; exact supNorm_le zero_le_one (hgen.2.1.1 a)
  have hR : ∀ x ∈ φA.range, x ≠ 0 →
      ∃ Gp : MvPolynomial (Fin m) P, ‖x - MvPolynomial.aeval z Gp‖ < ‖x‖ := by
    rintro _ ⟨t, rfl⟩ ht
    have ht0 : (t : MvPowerSeries (Fin m) P) ≠ 0 := fun h =>
      ht (by rw [show t = 0 from Subtype.ext h, map_zero])
    obtain ⟨Gp, hGp⟩ := hgen.2.2 t t.2 ht0
    refine ⟨Gp, ?_⟩
    rw [haev]
    show ‖φA t - φA (MvPolynomial.aeval hvS Gp)‖ < ‖φA t‖
    rw [← map_sub, hnorm, hnorm]
    show supNorm ((t : MvPowerSeries (Fin m) P) - ((MvPolynomial.aeval hvS Gp : SpecAlgebra Ψ) :
      MvPowerSeries (Fin m) P)) < supNorm (t : MvPowerSeries (Fin m) P)
    rw [hcoe]; exact hGp
  let ΨS : L →+* SpecAlgebra Ψ := (Ψ : L →+* MvPowerSeries (Fin m) P).codRestrict (SpecAlgebra Ψ) fun h => specialization_mem Ψ h
  let φ : L →+* F := (φA : SpecAlgebra Ψ →+* F).comp ΨS
  let w : Fin m → F := fun a => φ (y a)
  set F1 := IntermediateField.adjoin P (Set.range w)
  have hB : ∀ b : B, φ (b : L) = algebraMap P F (η b) := fun b => by
    show φA (ΨS b) = φA (algebraMap P (SpecAlgebra Ψ) (η b))
    congr 1
    apply Subtype.ext
    show Ψ b = algebraMap P (MvPowerSeries (Fin m) P) (η b)
    rw [hctr.cst b b.2, algebraMap_powerSeries]
  have hK1 : ∀ g ∈ IntermediateField.adjoin B (Set.range y), φ g ∈ F1 := by
    intro g hg
    induction hg using IntermediateField.adjoin_induction with
    | mem x hx => obtain ⟨a, rfl⟩ := hx; exact IntermediateField.subset_adjoin P _ ⟨a, rfl⟩
    | algebraMap x =>
      rw [show algebraMap B L x = (x : L) from rfl, hB]; exact IntermediateField.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  have hgenalg : ∀ h : L, IsAlgebraic F1 (φ h) := by
    intro h
    obtain ⟨f, hf0, hfh⟩ := ((hsep.2 h).isIntegral).isAlgebraic
    let φ1 : IntermediateField.adjoin B (Set.range y) →+* F1 :=
      (φ.comp (algebraMap (IntermediateField.adjoin B (Set.range y)) L)).codRestrict F1
        fun g => hK1 g g.2
    refine ⟨f.map φ1, (Polynomial.map_ne_zero_iff φ1.injective).2 hf0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have e : (algebraMap F1 F).comp φ1 =
        φ.comp (algebraMap (IntermediateField.adjoin B (Set.range y)) L) := rfl
    rw [e, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hfh, map_zero]
  have hmem : ∀ t : SpecAlgebra Ψ, φA t ∈ algebraicClosure F1 F := by
    suffices ∀ x (hx : x ∈ specialization Ψ), φA ⟨x, hx⟩ ∈ algebraicClosure F1 F from fun t => this t.1 t.2
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h, rfl⟩ := hx
      exact mem_algebraicClosure_iff.2 (hgenalg h)
    | zero => show φA 0 ∈ _; rw [map_zero]; exact zero_mem _
    | add x y hx hy ihx ihy =>
      show φA (⟨x, hx⟩ + ⟨y, hy⟩) ∈ _; rw [map_add]; exact add_mem ihx ihy
    | smul a x hx ih =>
      show φA (a • ⟨x, hx⟩) ∈ _
      rw [map_smul, Algebra.smul_def]
      refine mul_mem ?_ ih
      rw [IsScalarTower.algebraMap_apply P F1 F]
      exact IntermediateField.algebraMap_mem _ _
  have hw : ∀ x : F, IsAlgebraic F1 x := by
    intro x
    obtain ⟨a, ⟨t1, rfl⟩, b, ⟨t2, rfl⟩, rfl⟩ := quotient_extension Ψ G hle x
    exact mem_algebraicClosure_iff.1 (div_mem (hmem t1) (hmem t2))
  have hz : AlgebraicIndependent P z := by
    rw [AlgebraicIndependent, injective_iff_map_eq_zero]
    intro Gp h0
    ext I
    have := hg Gp I
    rw [h0, norm_zero] at this
    simpa using norm_le_zero_iff.1 this
  have halg := isAlgebraic_of_independent hw hz
  obtain ⟨Gp, hGp⟩ := approximation_of_stable hS hP3 hM φA.range z (fun a => ⟨hvS a, rfl⟩) hz1 hg hR
    (quotient_extension Ψ G hle) halg (φA ⟨x, hx⟩) ⟨⟨x, hx⟩, rfl⟩ ε hε
  refine ⟨Gp, ?_⟩
  rw [haev, ← map_sub, hnorm] at hGp
  rw [← hcoe]; exact hGp

end Desingularization.SemistableReduction.RegularModels.HullDynamics.HullEndomorphisms

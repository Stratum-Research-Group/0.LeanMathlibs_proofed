import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.NodeChartCover.NodeChartCovers
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntLocalizationAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.ModelRings
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section
section

variable (p : ℕ) [Fact p.Prime] (R : ℕ)

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.ModelRing : Type u :=
  MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ⧸
    Ideal.span {MvPolynomial.X (Sum.inr 0) * MvPolynomial.X (Sum.inr 1) - MvPolynomial.C ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)}

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation : MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) :=
  MvPolynomial.X (Sum.inr 0) * MvPolynomial.X (Sum.inr 1) - MvPolynomial.C ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelStructure : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.ModelRing.{u} p R)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation_dvd_of_dvd_C_mul {ϖ : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p} (hϖ : Irreducible ϖ) (f : MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation p R ∣ MvPolynomial.C ϖ * f) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation p R ∣ f := by
  obtain ⟨h, hh⟩ := h
  set k := IsLocalRing.ResidueField (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
  let φ := MvPolynomial.map (σ := Fin R ⊕ Fin 2) (IsLocalRing.residue (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))
  have hϖ0 : IsLocalRing.residue (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ϖ = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).2 hϖ.not_isUnit
  have hg : φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation p R) ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.eval (Sum.elim (fun _ => (0 : k))
      (fun i => if i = 0 then (1 : k) else 1 + ((p : ℕ) : k)))) h0
    simp [φ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation] at this
  have h1 := congrArg φ hh
  rw [map_mul, map_mul] at h1
  have hC : φ (MvPolynomial.C ϖ) = 0 := by simp [φ, hϖ0]
  rw [hC, zero_mul] at h1
  have hh0 : φ h = 0 := ((mul_eq_zero.1 h1.symm).resolve_left hg)
  have hdvd : MvPolynomial.C ϖ ∣ h := by
    rw [MvPolynomial.C_dvd_iff_dvd_coeff]
    intro m
    have hm : IsLocalRing.residue (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (h.coeff m) = 0 := by
      have := congrArg (MvPolynomial.coeff m) hh0
      simpa [φ, MvPolynomial.coeff_map] using this
    rw [IsLocalRing.residue_eq_zero_iff, (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ] at hm
    exact Ideal.mem_span_singleton.1 hm
  obtain ⟨h', rfl⟩ := hdvd
  refine ⟨h', ?_⟩
  have hC0 : (MvPolynomial.C ϖ : MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) ≠ 0 := by
    rw [Ne, MvPolynomial.C_eq_zero]; exact hϖ.ne_zero
  apply mul_left_cancel₀ hC0
  rw [hh]; ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.torsion_modelRing_eq_bot : Submodule.torsion (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.ModelRing.{u} p R) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨⟨a, ha⟩, hax⟩ := (Submodule.mem_torsion_iff x).1 hx
  have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
  obtain ⟨n, v, hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hϖ
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  have key : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation p R ∣ MvPolynomial.C a * f := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_mul]
    have hax' : a • (Ideal.Quotient.mk _ f : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.ModelRing.{u} p R) = 0 := hax
    rw [Algebra.smul_def] at hax'
    exact hax'
  rw [hv] at key
  suffices hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation p R ∣ f from Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 hf)
  have hu : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation p R ∣ MvPolynomial.C (ϖ ^ n) * f := by
    obtain ⟨w, hw⟩ := key
    refine ⟨MvPolynomial.C (↑v⁻¹ : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) * w, ?_⟩
    calc MvPolynomial.C (ϖ ^ n) * f
        = MvPolynomial.C (↑v⁻¹ : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) * (MvPolynomial.C ((v : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) * ϖ ^ n) * f) := by
          rw [← mul_assoc, ← map_mul, ← mul_assoc, Units.inv_mul, one_mul]
      _ = _ := by rw [hw]; ring
  clear key hv hax hx
  induction n generalizing f with
  | zero => simpa using hu
  | succ n ih =>
    apply ih
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation_dvd_of_dvd_C_mul p R hϖ
    rw [pow_succ, map_mul] at hu
    convert hu using 1; ring

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.flat_modelRing : Module.Flat (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.ModelRing.{u} p R) :=
  (Module.Flat.flat_iff_torsion_eq_bot_of_isBezout).mpr (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.torsion_modelRing_eq_bot p R)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelStructure_flat : Flat (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelStructure.{u} p R) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelStructure, HasRingHomProperty.Spec_iff (P := @Flat)]
  exact (RingHom.flat_algebraMap_iff).mpr inferInstance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelStructure_locallyOfFiniteType : LocallyOfFiniteType (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelStructure.{u} p R) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelStructure, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelStructure_isSeparated : IsSeparated (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelStructure.{u} p R) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelStructure]; infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelStructure_quasiCompact : QuasiCompact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelStructure.{u} p R) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelStructure]; infer_instance

end
end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.ModelRings

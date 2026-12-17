import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.RegularStalksAndZeroLoci
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.LocalizedNodeRings
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.ModelRings
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.NodeSchemeStalks
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

section
section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.not_mem_maximalIdeal_sq_of_ringEquiv {S T : Type*} [CommRing S] [CommRing T] [IsLocalRing S] [IsLocalRing T] (φ : S ≃+* T)
    {a : S} (ha : a ∉ maximalIdeal S ^ 2) : φ a ∉ maximalIdeal T ^ 2 := by
  intro h
  apply ha
  have hle : (maximalIdeal T).map φ.symm.toRingHom ≤ maximalIdeal S := by
    rw [Ideal.map_le_iff_le_comap]
    intro y hy hu
    apply hy
    have hu' := hu.map φ.toRingHom
    simpa using hu'
  have h2 := Ideal.mem_map_of_mem φ.symm.toRingHom h
  rw [Ideal.map_pow] at h2
  have h3 := Ideal.pow_right_mono hle 2 h2
  simpa using h3

variable (p : ℕ) [Fact p.Prime] (R : ℕ)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.nodeRingEquivGlobalSections : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.ModelRing.{u} p R ≃+* Γ(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.ModelRing.{u} p R))).symm.commRingCatIsoToRingEquiv

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.nodeRingEquivGlobalSections_apply (b : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.ModelRing.{u} p R) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.nodeRingEquivGlobalSections p R b = (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.ModelRing.{u} p R))).inv b := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.exists_localization_equiv_stalk_nodeScheme (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R) : ∃ (P : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.ModelRing.{u} p R)) (_ : P.IsPrime)
    (φ : Localization.AtPrime P ≃+* (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R).presheaf.stalk x),
    ∀ b, φ (algebraMap _ _ b) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R).presheaf.germ ⊤ x trivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.nodeRingEquivGlobalSections p R b) := by
  have hV : IsAffineOpen (⊤ : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R).Opens) := isAffineOpen_top _
  let _ := TopCat.Presheaf.algebra_section_stalk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R).presheaf
    (⟨x, trivial⟩ : (⊤ : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R).Opens))
  have := hV.isLocalization_stalk ⟨x, trivial⟩
  set q := (hV.primeIdealOf ⟨x, trivial⟩).asIdeal
  refine ⟨q.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.nodeRingEquivGlobalSections p R), Ideal.comap_isPrime _ _,
    (IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime (q.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.nodeRingEquivGlobalSections p R)))
      (Localization.AtPrime q) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.nodeRingEquivGlobalSections p R) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.nodeRingEquivGlobalSections p R).map_primeCompl_comap_eq q)).trans
      (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q)
        ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R).presheaf.stalk x)).toRingEquiv, ?_⟩
  intro b
  have h1 := IsLocalization.ringEquivOfRingEquiv_eq (S := Localization.AtPrime (q.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.nodeRingEquivGlobalSections p R)))
    (Q := Localization.AtPrime q) (M := (q.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.nodeRingEquivGlobalSections p R)).primeCompl) (T := q.primeCompl)
    (j := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.nodeRingEquivGlobalSections p R) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.nodeRingEquivGlobalSections p R).map_primeCompl_comap_eq q) b
  rw [RingEquiv.trans_apply]
  erw [h1]
  exact (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q)
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R).presheaf.stalk x)).commutes _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.isRegularLocalRing_stalk_nodeScheme (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R) : IsRegularLocalRing ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R).presheaf.stalk x) := by
  obtain ⟨P, _, φ, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.exists_localization_equiv_stalk_nodeScheme p R x
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.isRegularLocalRing_localization_nodeRing p R P
  exact IsRegularLocalRing.of_ringEquiv (R := Localization.AtPrime P) φ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.coord_zero_eq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0 =
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.nodeRingEquivGlobalSections p R (Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation.{u} p R}) (MvPolynomial.X (Sum.inr 0))) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.coord_zero_not_mem_maximalIdeal_sq (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R) (hx : x ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R).zeroLocus (U := ⊤) {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0}) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R).presheaf.germ ⊤ x trivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0) ∉
      maximalIdeal ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R).presheaf.stalk x) ^ 2 := by
  obtain ⟨P, _, φ, hφ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.exists_localization_equiv_stalk_nodeScheme p R x
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.mem_zeroLocus_global_section_iff, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.coord_zero_eq, ← hφ] at hx
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.coord_zero_eq, ← hφ]
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.not_mem_maximalIdeal_sq_of_ringEquiv (S := Localization.AtPrime P) φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.uniformizer_not_mem_maximalIdeal_sq_nodeRing p R P ?_)
  by_contra hT
  apply hx
  apply IsUnit.map φ
  exact (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime P) P _).2 hT

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.coord_zero_mul_coord_one : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0 * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 1 = ((p : ℕ) : Γ(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R, ⊤)) := by
  change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.nodeRingEquivGlobalSections p R _ * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.nodeRingEquivGlobalSections p R _ = _
  rw [← map_mul, ← map_natCast (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.nodeRingEquivGlobalSections p R), ← map_mul, ← map_natCast (Ideal.Quotient.mk _)]
  congr 1
  rw [Ideal.Quotient.eq]
  have hrel : (MvPolynomial.X (Sum.inr 0) * MvPolynomial.X (Sum.inr 1) -
      ((p : ℕ) : MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation.{u} p R := by
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation]
  rw [hrel]
  exact Ideal.mem_span_singleton_self _

section

variable {EE : Scheme.{u}} (e : EE ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R) [IsOpenImmersion e]
include e

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.isRegularLocalRing_stalk_of_openImmersion (x : EE) : IsRegularLocalRing (EE.presheaf.stalk x) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.isRegularLocalRing_stalk_nodeScheme p R (e x)
  have : IsIso (e.stalkMap x) := (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 x
  exact IsRegularLocalRing.of_ringEquiv (asIso (e.stalkMap x)).commRingCatIsoToRingEquiv

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.coord_zero_not_mem_maximalIdeal_sq_of_openImmersion (x : EE) (hx : x ∈ EE.zeroLocus (U := ⊤) {e.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0)}) :
    EE.presheaf.germ ⊤ x trivial (e.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0)) ∉ maximalIdeal (EE.presheaf.stalk x) ^ 2 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.mem_zeroLocus_pullback_section_iff] at hx
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.germ_pullback_global_section]
  have : IsIso (e.stalkMap x) := (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 x
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.not_mem_maximalIdeal_sq_of_ringEquiv (asIso (e.stalkMap x)).commRingCatIsoToRingEquiv (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.coord_zero_not_mem_maximalIdeal_sq p R (e x) hx)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.prime_mem_span_coord_zero : ((p : ℕ) : Γ(EE, ⊤)) ∈ Ideal.span {e.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0)} := by
  have h : ((p : ℕ) : Γ(EE, ⊤)) = e.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0) * e.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 1) := by
    rw [← map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.coord_zero_mul_coord_one, map_natCast]
  rw [h]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.flat_comp_structureMorphism : Flat (e ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelStructure p R) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelStructure_flat p R
  infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.locallyOfFiniteType_comp_structureMorphism : LocallyOfFiniteType (e ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelStructure p R) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelStructure_locallyOfFiniteType p R
  infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.isSeparated_comp_structureMorphism : IsSeparated (e ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelStructure p R) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelStructure_isSeparated p R
  infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.quasiCompact_comp_structureMorphism : QuasiCompact (e ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelStructure p R) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelStructure_quasiCompact p R
  infer_instance

end

end
end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.NodeSchemeStalks

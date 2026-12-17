import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.BaseRingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.DimAddPDegreeOfFiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.BlowupFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.SncPrincipalRegularMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TrivialGrading
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocallyGeneratedIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.DepthDimension
universe u

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem dimAddPDegreeEq_of_isChartPoint (hB : FrobeniusLiftBase Λ p κ red s t φ) (K : Type u) [Field K] [Algebra κ K] :
    ∀ R : Subalgebra κ K, IsChartPoint R → DimAddPDegreeEq p R ((Algebra.trdeg κ K).toNat + e) := by
  have hb := FrobeniusLiftBase.BlowupFoundations.chartAxioms κ
  rintro R ⟨A, hA, hRA⟩
  obtain ⟨hl, hAR, hloc⟩ := hb.spec_iff.1 hRA
  have : IsLocalRing R := hb.loc_iff.1 hl
  have : IsLocalHom (algebraMap κ R) :=
    ⟨fun c hc => Ne.isUnit (by rintro rfl; rw [map_zero] at hc; exact not_isUnit_zero hc)⟩
  obtain ⟨σ, hσ⟩ := hA.1
  let g : Fin σ.card → R :=
    fun i => ⟨σ.equivFin.symm i, hAR (hσ ▸ Algebra.subset_adjoin (σ.equivFin.symm i).2)⟩
  let ψ : MvPolynomial (Fin σ.card) κ →ₐ[κ] R := MvPolynomial.aeval g
  have hψA : ∀ a ∈ A, ∃ q, (ψ q : K) = a := fun a ha => by
    have : A ≤ (R.val.comp ψ).range := by
      rw [← hσ]
      exact Algebra.adjoin_le fun x hx => ⟨MvPolynomial.X (σ.equivFin ⟨x, hx⟩), by simp [ψ, g]⟩
    exact this ha
  have hψ : ∀ r : R, ∃ a b, IsUnit (ψ b) ∧ r * ψ b = ψ a := fun r => by
    obtain ⟨a, ha, b, hb', hu, er⟩ := hloc r r.2
    obtain ⟨qa, rfl⟩ := hψA a ha
    obtain ⟨qb, rfl⟩ := hψA b hb'
    exact ⟨qa, qb, (hb.isU_iff _).1 hu, Subtype.ext (by push_cast; rw [er, div_mul_cancel₀ _ hu.2.1])⟩
  obtain ⟨d, gg, hd, hg, hdim⟩ := ringKrullDim_add_trdeg_residueField_eq (L := κ) R.val.toRingHom Subtype.val_injective (fun c => rfl)
    (fun x => by
      obtain ⟨a, ha, b, hb', h0, rfl⟩ := hA.2.1 x
      exact ⟨⟨a, hAR ha⟩, ⟨b, hAR hb'⟩, h0, div_mul_cancel₀ _ h0⟩) ψ hψ
  let E : κ ≃+* ResidueField κ :=
    RingEquiv.ofBijective (residue κ) ⟨(residue κ).injective, residue_surjective⟩
  have : CharP (ResidueField κ) p := charP_of_injective_ringHom (f := E.toRingHom) E.injective p
  have : CharP (ResidueField R) p :=
    charP_of_injective_algebraMap (algebraMap (ResidueField κ) _).injective p
  have : Algebra.EssFiniteType κ R := (hb.pt ⟨A, hA, hRA⟩).2.2.2.2.2.2
  have : Algebra.EssFiniteType κ (ResidueField R) :=
    .of_surjective (IsScalarTower.toAlgHom κ R (ResidueField R)) residue_surjective
  have : Algebra.EssFiniteType (ResidueField κ) (ResidueField R) := .of_comp κ _ _
  have h0 : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree p κ e := ⟨_, (Desingularization.LogResolution.PBasisDegree.PDegree.isPBasis_iff p _).2
    ⟨(Desingularization.LogResolution.PBasisDegree.PDegree.top_le_span_pMonomial_iff p _).1 hB.pbasis.2.ge,
      (Desingularization.LogResolution.PBasisDegree.PDegree.linearIndependent_pMonomial_iff p _).1 hB.pbasis.1⟩⟩
  obtain ⟨b, hbb⟩ := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.pDegreeAddTrdeg p _ (ResidueField R) e d (hasPDegree_of_ringEquiv E h0) hd
  refine ⟨inferInstance, inferInstance, e + d, b, DefiningEquationQuotient.isPBasis_field_of_base_isPBasis hbb, ?_⟩
  rw [hg, Cardinal.toNat_natCast, Nat.cast_add, add_comm (e : WithBot ℕ∞), ← add_assoc, hdim,
    ringKrullDim_eq_zero_of_field, zero_add]
  push_cast; rfl

theorem baseRingProperties_of_finiteNormalization (hB : FrobeniusLiftBase Λ p κ red s t φ) (hFN : FiniteNormalization Λ) : BaseRingProperties Λ :=
  ⟨hB.noeth, FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB, FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB, FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB, FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.integralClosureProperties Λ hB, FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hB hFN,
    FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hB, FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN, FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.krullDomainProperty Λ hB, FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizationFinite Λ hB hFN, FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.isRegularLocalRingOfSnc Λ hB,
    FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.monomialIdealIntersectColonPrime Λ hB, TiltCorrespondence.sncPrincipalIffRegularMonomial_of_frobeniusLiftBase Λ hB⟩

theorem baseRingProperties_residueField (hB : FrobeniusLiftBase Λ p κ red s t φ) : BaseRingProperties κ :=
  have hF := FrobeniusLiftBase.BlowupFoundations.isFrobeniusFinite_of_frobeniusLiftBase hB
  ⟨inferInstance, FrobeniusLiftBase.BlowupFoundations.chartAxioms κ, FrobeniusLiftBase.BlowupFoundations.varietyProperties κ, FrobeniusLiftBase.BlowupFoundations.idealSheafProperties κ, FrobeniusLiftBase.BlowupFoundations.integralClosureProperties κ, FrobeniusLiftBase.BlowupFoundations.normalizedBlowupProperties κ hF, FrobeniusLiftBase.BlowupFoundations.valuativePointProperties κ,
    FrobeniusLiftBase.BlowupFoundations.modelProperties κ hF, FrobeniusLiftBase.BlowupFoundations.krullDomainProperty κ, FrobeniusLiftBase.BlowupFoundations.normalizationFinite_of_isFrobeniusFinite κ hF, FrobeniusLiftBase.BlowupFoundations.isRegularLocalRingOfSnc κ, FrobeniusLiftBase.BlowupFoundations.monomialIdealIntersectColonPrime κ,
    Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.sncPrincipalIffRegularMonomial_of_isRegularLocalRingOfSnc κ (FrobeniusLiftBase.BlowupFoundations.isRegularLocalRingOfSnc κ)⟩

theorem finiteType_algebraMap_comp_of_finiteType (hB : FrobeniusLiftBase Λ p κ red s t φ) (B : Type u) [CommRing B] [Algebra κ B] [Algebra.FiniteType κ B] :
    ((algebraMap κ B).comp red).FiniteType :=
  (RingHom.finiteType_algebraMap.2 inferInstance).comp (RingHom.FiniteType.of_surjective _ hB.red_surj)

theorem normalCompletion_residueField (hB : FrobeniusLiftBase Λ p κ red s t φ) (h : NormalCompletion Λ) : NormalCompletion κ :=
  fun B _ _ _ P _ => @h B _ ((algebraMap κ B).comp red).toAlgebra (finiteType_algebraMap_comp_of_finiteType hB B) P _

theorem reducedCompletion_residueField (hB : FrobeniusLiftBase Λ p κ red s t φ) (h : ReducedCompletion Λ) : ReducedCompletion κ :=
  fun B _ _ _ P _ => @h B _ ((algebraMap κ B).comp red).toAlgebra (finiteType_algebraMap_comp_of_finiteType hB B) P _

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isCoherentIdeal_spanIn (h : BaseRingProperties k) {R : Subalgebra k K} (hR : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart R) {S : Set K} (hS : S ⊆ R)
    (h0 : ∃ f ∈ S, f ≠ 0) :
    IsCoherentIdeal (spec R) fun R' => spanIn R' S :=
  h.idls.loc fun _ hR' => ⟨R, S, hR, hR', ⟨hS, fun _ _ => rfl⟩, h0⟩

theorem isHomogeneousIdeal_trivialGrading_spanIn (h : BaseRingProperties k) {R : Subalgebra k K} (hR : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart R) {S : Set K} (hS : S ⊆ R) :
    (OpenFrame.trivialGrading k K).IsHomogeneousIdeal (spec R) fun R' => spanIn R' S :=
  h.idls.inv_loc fun _ hR' =>
    ⟨R, S, hR, OpenFrame.trivialGrading_isHomogeneous R, hR', ⟨hS, fun _ _ => rfl⟩, fun _ _ => ⟨0, Submodule.mem_top⟩⟩

theorem pullback_eq_spanIn_of_dominates (h : BaseRingProperties k) {X : PointSpace k K} (hX : IsNormalVariety X) {J : IdealSheaf k K} {R₀ R' : Subalgebra k K}
    (hR₀ : R₀ ∈ X) (hl : IsLocalSubalgebra R') (hd : Dominates R' R₀) {g : K} (hg : J R₀ = spanIn R₀ {g}) :
    pullback X J R' = spanIn R' {g} := by
  rw [h.idls.pull_at hX hR₀ hl hd, hg]
  unfold spanIn
  exact congrArg (fun N : Submodule R' K => (N : Set K)) (le_antisymm
    (Submodule.span_le.2 fun x hx => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      exact Submodule.mem_span_singleton.2 ⟨⟨c, hd.1 c.2⟩, rfl⟩)
    (Submodule.span_mono (Set.singleton_subset_iff.2 (Submodule.subset_span rfl))))

theorem isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup (h : BaseRingProperties k) {X : PointSpace k K} {J : IdealSheaf k K} {R' : Subalgebra k K} (hR' : R' ∈ normalizedBlowup X J) :
    IsLocalSubalgebra R' ∧ ∃ R₀ ∈ X, Dominates R' R₀ := by
  obtain ⟨R₀, hR₀, -, -, -, A, -, hA, hd⟩ := hR'
  exact ⟨(h.base.spec_iff.1 hA).1, R₀, hR₀, hd⟩

theorem isSncAt_congr {π π' : IdealSheaf k K} {R : Subalgebra k K} (e : π R = π' R) : IsSncAt π R ↔ IsSncAt π' R := by
  unfold IsSncAt; rw [e]

noncomputable def trivialFrameOfPrincipal (h : BaseRingProperties k) (R : Subalgebra k K) (hR : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart R) (g : R) (hg : (g : K) ≠ 0)
    (hgood : ∀ R' ∈ spec R, IsSncAt (fun R' => spanIn R' {(g : K)}) R') (p : ℕ) (hp : p.Prime) (hpu : ¬ IsUnit (p : k))
    (hpg : ∃ z : R, (p : K) = g * z) : EquivariantBoundaryVariety k K 0 where
  X := spec R
  G := OpenFrame.trivialGrading k K
  π := fun R' => spanIn R' {(g : K)}
  var := h.var.spec_var hR
  inv := fun _ hR' => ⟨R, hR, OpenFrame.trivialGrading_isHomogeneous R, hR', subset_rfl⟩
  idl := isCoherentIdeal_spanIn h hR (Set.singleton_subset_iff.2 g.2) ⟨g, rfl, hg⟩
  πinv := isHomogeneousIdeal_trivialGrading_spanIn h hR (Set.singleton_subset_iff.2 g.2)
  reg := fun R' hR' _ => (hgood R' hR').elim fun C _ => ⟨C⟩
  p := p
  p_prime := hp
  p_nonunit := hpu
  pπ := fun R' hR' => by
    obtain ⟨z, hz⟩ := hpg
    exact Submodule.mem_span_singleton.2 ⟨⟨z, (h.base.spec_iff.1 hR').2.1 z.2⟩, by rw [hz, mul_comm]; rfl⟩
  πdeg0 := fun _ hR' => ⟨R, hR, OpenFrame.trivialGrading_isHomogeneous R, hR', subset_rfl, {(g : K)}, Set.singleton_subset_iff.2 g.2,
    fun _ _ => Submodule.mem_top, fun _ _ => rfl⟩

theorem trivialFrameOfPrincipal_isBlowupModel (h : BaseRingProperties k) (R : Subalgebra k K) (hR : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart R) (g : R) (hg hgood p hp hpu hpg)
    (T : Finset K) (hT : ∀ f ∈ T, f ∈ R) (hT0 : ∃ f ∈ T, f ≠ 0)
    (hc : ∃ (m : ℕ) (c : T → K), (g : K) ^ m = ∑ f : T, c f * f ∧ ∀ f, c f ∈ R) :
    (trivialFrameOfPrincipal h R hR g hg hgood p hp hpu hpg).IsBlowupModel (normalizedBlowup (spec R) fun R' => spanIn R' (T : Set K)) := by
  refine ⟨_, ⟨isCoherentIdeal_spanIn h hR hT hT0, isHomogeneousIdeal_trivialGrading_spanIn h hR hT, fun R' hR' x hx => ?_⟩, rfl⟩
  rw [h.idls.pull_self (trivialFrameOfPrincipal h R hR g hg hgood p hp hpu hpg).var
    (trivialFrameOfPrincipal h R hR g hg hgood p hp hpu hpg).idl hR'] at hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  obtain ⟨m, d, hm, hd⟩ := hc
  have hle : R ≤ R' := (h.base.spec_iff.1 hR').2.1
  refine ⟨R'.mul_mem c.2 (hle g.2), m, Submodule.subset_span ?_⟩
  show ((c : K) * g) ^ m ∈ Submodule.span R' (T : Set K)
  rw [mul_pow, hm]
  exact Submodule.smul_mem _ (c ^ m) (Submodule.sum_mem _ fun f _ =>
    Submodule.smul_mem _ (⟨d f, hle (hd f)⟩ : R') (Submodule.subset_span f.2))

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence

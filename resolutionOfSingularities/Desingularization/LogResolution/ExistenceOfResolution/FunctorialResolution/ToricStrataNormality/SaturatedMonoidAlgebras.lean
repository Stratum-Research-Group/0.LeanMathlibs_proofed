import Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.QuotientByFaceFreeness.SaturatedMonoidAlgebra.SaturatedMonoidAlgebra
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalityUnderSmoothMaps.LocalizationsOfSmoothAlgebras
import Desingularization.LogResolution.ExistenceOfResolution.IntLocalizationAtPrime.BlowupHypotheses.BlowupHypotheses
import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.AlgebraicClosure
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IntegralElementsInLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogSettingStrata
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RegularityOfSncCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ExposedFaces
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LocalizationQuotientLift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricFaceIdealPrime
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricPolynomialRingNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.RegularFlatClosedFiber
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.RegularOfSmoothOverField
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntLocalizationAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.ToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.SaturatedMonoidAlgebras
open AddMonoidAlgebra

universe u

section

section
variable {r : ℕ} (F : AddSubmonoid (Fin r → ℤ))

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.latticeSpan : Submodule ℤ (Fin r → ℤ) := Submodule.span ℤ (F : Set (Fin r → ℤ))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monoidInLattice : AddSubmonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.latticeSpan F) := F.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.latticeSpan F).subtype.toAddMonoidHom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.mem_monoidInLattice {x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.latticeSpan F} : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monoidInLattice F ↔ (x : Fin r → ℤ) ∈ F := Iff.rfl

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monoidInLatticeEquiv : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monoidInLattice F ≃+ F where
  toFun m := ⟨m.1.1, m.2⟩
  invFun f := ⟨⟨f.1, Submodule.subset_span f.2⟩, f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.exists_add_mem_of_mem_latticeSpan : ∀ g ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.latticeSpan F, ∃ c ∈ F, c + g ∈ F := by
  intro g hg
  induction hg using Submodule.span_induction with
  | mem x hx => exact ⟨0, F.zero_mem, by simpa using hx⟩
  | zero => exact ⟨0, F.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, hcx⟩ := hx
    obtain ⟨d, hd, hdy⟩ := hy
    refine ⟨c + d, F.add_mem hc hd, ?_⟩
    have : c + d + (x + y) = (c + x) + (d + y) := by abel
    rw [this]; exact F.add_mem hcx hdy
  | smul a x _ hx =>
    obtain ⟨c, hc, hcx⟩ := hx
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a
    · refine ⟨n • c, F.nsmul_mem hc n, ?_⟩
      have : n • c + (n : ℤ) • x = n • (c + x) := by rw [smul_add, natCast_zsmul]
      rw [this]; exact F.nsmul_mem hcx n
    · refine ⟨n • (c + x), F.nsmul_mem hcx n, ?_⟩
      have : n • (c + x) + (-(n : ℤ)) • x = n • c := by
        rw [neg_smul, natCast_zsmul, smul_add]; abel
      rw [this]; exact F.nsmul_mem hc n

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.exists_add_mem_monoidInLattice : ∀ g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.latticeSpan F, ∃ c ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monoidInLattice F, c + g ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monoidInLattice F := by
  rintro ⟨g, hg⟩
  obtain ⟨c, hc, hcg⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.exists_add_mem_of_mem_latticeSpan F g hg
  exact ⟨⟨c, Submodule.subset_span hc⟩, hc, hcg⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monoidInLattice_saturated (hsat : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ F → a ∈ F) :
    ∀ a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.latticeSpan F, ∀ n : ℕ, 0 < n → n • a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monoidInLattice F → a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monoidInLattice F := by
  intro a n hn h
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.mem_monoidInLattice] at h ⊢
  exact hsat _ n hn (by simpa using h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monoidInLattice_fg (hfg : F.FG) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monoidInLattice F).FG := by
  rw [← AddMonoid.fg_iff_addSubmonoid_fg] at hfg ⊢
  exact AddMonoid.fg_of_surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monoidInLatticeEquiv F).symm.toAddMonoidHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monoidInLatticeEquiv F).symm.surjective

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.exists_latticeSpan_equiv_pi : ∃ n : ℕ, Nonempty (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.latticeSpan F ≃+ (Fin n → ℤ)) :=
  ⟨_, ⟨(Module.finBasis ℤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.latticeSpan F)).equivFun.toAddEquiv⟩⟩

end

end

section

section
variable (k : Type u) [CommRing k] [IsDomain k] [IsIntegrallyClosed k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monoidAlgebra_normal_of_saturated {r : ℕ} (F : AddSubmonoid (Fin r → ℤ)) (hfg : F.FG)
    (hsat : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ F → a ∈ F) :
    IsDomain (AddMonoidAlgebra k F) ∧ IsIntegrallyClosed (AddMonoidAlgebra k F) := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.exists_latticeSpan_equiv_pi F
  have : IsDomain (AddMonoidAlgebra k (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.latticeSpan F)) := (domCongr k k e).toMulEquiv.isDomain
  have hIC : IsIntegrallyClosed (_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.QuotientByFaceFreeness.SaturatedMonoidAlgebra.monoidSubalgebra (k := k) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monoidInLattice F)) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.QuotientByFaceFreeness.SaturatedMonoidAlgebra.isIntegrallyClosed_monoidSubalgebra_of_saturated n e (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monoidInLattice F) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monoidInLattice_fg F hfg)
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monoidInLattice_saturated F hsat) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.exists_add_mem_monoidInLattice F)
  have hrange : (mapDomainAlgHom k k (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monoidInLattice F).subtype).range =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.QuotientByFaceFreeness.SaturatedMonoidAlgebra.monoidSubalgebra (k := k) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monoidInLattice F) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      intro a ha
      change a ∈ (mapDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monoidInLattice F).subtype x).coeff.support at ha
      rw [coeff_mapDomain] at ha
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ha)
      exact q.2
    · intro x hx
      rw [← sum_coeff_single x]
      refine Subalgebra.sum_mem _ fun a ha => ?_
      exact ⟨single ⟨a, hx a ha⟩ (x.coeff a), by simp [mapDomain_single]⟩
  have e1 : AddMonoidAlgebra k (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monoidInLattice F) ≃ₐ[k]
      _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.QuotientByFaceFreeness.SaturatedMonoidAlgebra.monoidSubalgebra (k := k) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monoidInLattice F) :=
    (AlgEquiv.ofInjective (mapDomainAlgHom k k (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monoidInLattice F).subtype)
      (fun a b h => mapDomain_injective Subtype.val_injective h)).trans
        (Subalgebra.equivOfEq _ _ hrange)
  have e2 : AddMonoidAlgebra k (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monoidInLattice F) ≃ₐ[k] AddMonoidAlgebra k F :=
    domCongr k k (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monoidInLatticeEquiv F)
  have : IsDomain (AddMonoidAlgebra k (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monoidInLattice F)) := e1.toMulEquiv.isDomain
  have : IsIntegrallyClosed (AddMonoidAlgebra k (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monoidInLattice F)) :=
    IsIntegrallyClosed.of_equiv e1.toRingEquiv.symm
  exact ⟨e2.symm.toMulEquiv.isDomain, IsIntegrallyClosed.of_equiv e2.toRingEquiv⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.mvPolynomial_monoidAlgebra_normal {r : ℕ} (F : AddSubmonoid (Fin r → ℤ)) (hfg : F.FG)
    (hsat : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ F → a ∈ F) (c : ℕ) :
    IsDomain (MvPolynomial (Fin c) (AddMonoidAlgebra k F)) ∧
      IsIntegrallyClosed (MvPolynomial (Fin c) (AddMonoidAlgebra k F)) := by
  obtain ⟨h1, h2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monoidAlgebra_normal_of_saturated k F hfg hsat
  exact ⟨inferInstance, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalityUnderSmoothMaps.isIntegrallyClosed_mvPolynomial_fin (AddMonoidAlgebra k F) c⟩

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.SaturatedMonoidAlgebras

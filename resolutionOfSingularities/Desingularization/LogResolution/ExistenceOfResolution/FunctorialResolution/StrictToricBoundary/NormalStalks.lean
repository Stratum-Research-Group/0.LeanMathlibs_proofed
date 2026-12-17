import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToroidalPairs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BaseModel
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.PrincipalSubmodules
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictToricBoundary.NormalStalks
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictToricBoundary.ne_zero_of_radical_eq_unit_radical {k K : Type u} [CommRing k] [Field K] [Algebra k K] (R : Subalgebra k K) (f' : K) (E : Kˣ)
    (hE : (E : K) ∈ R) (hrad : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {f'}) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R {(E : K)}) : f' ≠ 0 := by
  rintro rfl
  have hmem : (E : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R {(E : K)} := ⟨hE, 1, by
    rw [pow_one]; exact Submodule.subset_span rfl⟩
  rw [← hrad] at hmem
  obtain ⟨-, n, hn⟩ := hmem
  have h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R ({0} : Set K) = ({0} : Set K) := by
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn]
  rw [h0, h0] at hn
  exact pow_ne_zero n E.ne_zero hn

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictToricBoundary.stalk_normal_and_boundary_normal (p : ℕ) [Fact p.Prime] (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.AffineStalkModel.{u}) (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToricStrataNormal.{u} p) {V : Scheme.{u}}
    (f : Γ(V, ⊤)) (x : V) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.IsToroidalNear p V f x) :
    IsDomain (V.presheaf.stalk x) ∧ IsIntegrallyClosed (V.presheaf.stalk x) ∧
      V.presheaf.germ ⊤ x trivial f ≠ 0 ∧
      ∀ P : Ideal (V.presheaf.stalk x), P.IsPrime → P.height = 1 → V.presheaf.germ ⊤ x trivial f ∈ P →
        IsIntegrallyClosed (V.presheaf.stalk x ⧸ P) := by
  obtain ⟨K, _, _, _, A, r, Q, e, α, hTC, f', hC, hrad, U, hxU, ε, hεf⟩ := h
  obtain ⟨P0, hP0, es, hes⟩ := hA (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K V U A ε x hxU
  have hgerm : ((es (V.presheaf.germ ⊤ x trivial f) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0) : K) = f' := by
    rw [← hεf, ← hes]
    congr 2
    exact (TopCat.Presheaf.germ_res_apply V.presheaf (homOfLE le_top) x hxU f).symm
  have hRspec : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A := ⟨P0, hP0, rfl⟩
  have hfA : f' ∈ A := hεf ▸ (ε _).2
  have hfrac : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsFractionField (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0) := fun z => by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hC.2.1 z
    exact ⟨a, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A P0 ha, b, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A P0 hb, hb0, rfl⟩
  have hICR : IsIntegrallyClosed (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isIntegrallyClosed_of_isNormal (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isFractionRing_of_isFractionField hfrac) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.mem_localizationAt_of_isIntegral hP0 hC.2.2)
  have hEA : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α ∈ A := by
    rw [← SetLike.mem_coe, ← hTC.range, ← hTC.σmono ⟨α, hTC.αint.1⟩]
    exact Set.mem_range_self _
  have hf0 : f' ≠ 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictToricBoundary.ne_zero_of_radical_eq_unit_radical (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0) f' (∏ i, e i ^ α i) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A P0 hEA)
    (hrad _ hRspec)
  refine ⟨es.toMulEquiv.isDomain, IsIntegrallyClosed.of_equiv es.symm, ?_, ?_⟩
  · intro h0
    rw [h0, map_zero] at hgerm
    exact hf0 hgerm.symm
  · intro P hP hP1 hfP
    have hfR : f' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0 := hgerm ▸ (es (V.presheaf.germ ⊤ x trivial f)).2
    have hPr : (P.map (es : V.presheaf.stalk x →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0)).IsPrime := Ideal.map_isPrime_of_equiv es
    have hh : (P.map (es : V.presheaf.stalk x →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0)).height = 1 := by
      exact (RingEquiv.height_map es P).trans hP1
    have hmem : (⟨f', hfR⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0) ∈ P.map (es : V.presheaf.stalk x →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0) := by
      have : (⟨f', hfR⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0) = es (V.presheaf.germ ⊤ x trivial f) := Subtype.ext hgerm.symm
      rw [this]; exact Ideal.mem_map_of_mem _ hfP
    have := hT K A Q e α f' hTC hfA hrad (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0) hRspec _ hPr hh ⟨hfR, hmem⟩
    exact IsIntegrallyClosed.of_equiv (Ideal.quotientEquiv P _ es rfl).symm

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictToricBoundary.NormalStalks

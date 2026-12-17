import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ChartSeminormTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ChartSeminormTransferSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.GlobalIdeals
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalSectionsToRing (R : Type u) [CommRing R] :
    Γ(Spec (CommRingCat.of R), (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen R).1) →+* R :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalSectionsToRing_inv (R : Type u) [CommRing R] (r : R) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalSectionsToRing R ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r) = r := by
  show (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r) = r
  rw [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal {R : Type u} [CommRing R] (I : (Spec (CommRingCat.of R)).IdealSheafData) : Ideal R :=
  (I.ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen R)).map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalSectionsToRing R)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.mem_globalIdealOfSpec_iff {R : Type u} [CommRing R] (I : (Spec (CommRingCat.of R)).IdealSheafData) (r : R) :
    r ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec I ↔ r ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal I := by
  have hs : Function.Surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalSectionsToRing R) := fun r => ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalSectionsToRing_inv R r⟩
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal
  rw [Ideal.mem_map_iff_of_surjective _ hs]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdealOfSpec_eq {R : Type u} [CommRing R] (I : (Spec (CommRingCat.of R)).IdealSheafData) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec I = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal I : Set R) := Set.ext fun r => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.mem_globalIdealOfSpec_iff I r

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.mem_support_iff_globalIdeal_le {R : Type u} [CommRing R] (I : (Spec (CommRingCat.of R)).IdealSheafData)
    (x : Spec (CommRingCat.of R)) : x ∈ I.support ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal I ≤ x.asIdeal := by
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen R) (by trivial),
    Scheme.mem_zeroLocus_iff]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal
  rw [Ideal.map_le_iff_le_comap]
  have key : ∀ r : R, (x ∉ PrimeSpectrum.basicOpen r) ↔ r ∈ x.asIdeal := fun r => not_not
  constructor
  · intro h f hf
    have h1 := h f hf
    have h2 := basicOpen_eq_of_affine' (R := CommRingCat.of R) f
    have h3 : x ∉ PrimeSpectrum.basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalSectionsToRing R f) := (SetLike.ext_iff.mp h2 x).not.mp h1
    exact (key _).1 h3
  · intro h f hf
    have h2 := basicOpen_eq_of_affine' (R := CommRingCat.of R) f
    have h3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalSectionsToRing R f ∈ x.asIdeal := h hf
    have h4 : x ∉ PrimeSpectrum.basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalSectionsToRing R f) := (key _).2 h3
    exact (SetLike.ext_iff.mp h2 x).not.mpr h4

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.exists_pow_mem_globalIdeal {R : Type u} [CommRing R] (I π : (Spec (CommRingCat.of R)).IdealSheafData) (a : R)
    (hsupp : (I.support : Set (Spec (CommRingCat.of R))) ⊆ π.support) (hπ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal π = Ideal.span {a}) :
    ∃ M : ℕ, a ^ M ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal I := by
  have : a ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal I).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro J ⟨hIJ, hJ⟩
    let x : Spec (CommRingCat.of R) := ⟨J, hJ⟩
    have hx : x ∈ I.support := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.mem_support_iff_globalIdeal_le I x).2 hIJ
    have hx' := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.mem_support_iff_globalIdeal_le π x).1 (hsupp hx)
    rw [hπ] at hx'
    exact hx' (Ideal.mem_span_singleton_self a)
  exact this

end

section

open AlgebraicGeometry CategoryTheory NNReal

variable {p : ℕ} [hp : Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.exists_finset_span_eq (S : Type u) [CommRing S] (hft : ∃ f : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* S, f.FiniteType) (K : Ideal S) :
    ∃ H : Finset S, Ideal.span (H : Set S) = K := by
  obtain ⟨f, hf⟩ := hft
  letI := f.toAlgebra
  haveI : Algebra.FiniteType (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) S := hf
  haveI : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) :=
    IsLocalization.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
      (isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm)
  haveI : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) S
  exact IsNoetherian.noetherian K

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.chartIdealUntiltNorm_eq_sup {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (χ.C.equation p))) (J : V.IdealSheafData) (H : Finset χ.S)
    (hH : Ideal.span (H : Set χ.S) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal (J.comap χ.c)).comap (Ideal.Quotient.mk _)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j J = ((H.sup fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j h) : ℝ≥0) : ℝ) := by
  classical
  have hN := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) _ hD
  have hmul := hN.2.1
  have hadd := hN.2.2.1
  have hle1 := hN.2.2.2.2.2.1
  set ξ := j (χ.C.equation p) with hξ
  have hmem : ∀ s : χ.S, (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) s ∈
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (J.comap χ.c)) ↔ s ∈ Ideal.span (H : Set χ.S) := by
    intro s
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.mem_globalIdealOfSpec_iff, hH, Ideal.mem_comap]
  have hbound : ∀ s ∈ Ideal.span (H : Set χ.S), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (j s) ≤ H.sup fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (j h) := by
    intro s hs
    induction hs using Submodule.span_induction with
    | mem x hx => exact Finset.le_sup (f := fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (j h)) hx
    | zero => rw [map_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.untiltNorm_zero]; exact zero_le
    | add x y _ _ hx hy => rw [map_add]; exact (hadd _ _).trans (max_le hx hy)
    | smul a x _ hx =>
      rw [smul_eq_mul, map_mul, hmul]
      exact (mul_le_of_le_one_left zero_le (hle1 _)).trans hx
  have hG : IsGreatest {r : ℝ | ∃ s : χ.S, Ideal.Quotient.mk _ s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (J.comap χ.c) ∧
      r = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (j s) : ℝ)} ((H.sup fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (j h) : ℝ≥0) : ℝ) := by
    constructor
    · by_cases hne : H.Nonempty
      · obtain ⟨h, hh, he⟩ := Finset.exists_mem_eq_sup H hne (fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (j h))
        exact ⟨h, (hmem h).2 (Ideal.subset_span hh), by rw [he]⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne
        refine ⟨0, (hmem 0).2 (zero_mem _), ?_⟩
        rw [map_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.untiltNorm_zero, Finset.sup_empty]
        rfl
    · rintro r ⟨s, hs, rfl⟩
      exact_mod_cast hbound s ((hmem s).1 hs)
  exact hG.csSup_eq

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.GlobalIdeals

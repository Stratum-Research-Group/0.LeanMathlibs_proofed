import Mathlib
import Desingularization.FunctorialResolution.AffineCharts.IntegralClosureAndConductor
import Desingularization.FunctorialResolution.IntegralClosurePowers.ChartFractions
import Desingularization.FunctorialResolution.TowerAppend.DenseExtensionality
import Desingularization.FunctorialResolution.Composition.EffectiveCartierUnderComposition
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Desingularization.Blowup

noncomputable section

universe u

namespace Desingularization.FunctorialResolution.AffineCharts

variable {A : Type u} [CommRing A]

abbrev specFractionRing (A : Type u) [CommRing A] : Scheme.{u} := Spec (CommRingCat.of (FractionRing A))

abbrev specFractionRingMap (A : Type u) [CommRing A] : specFractionRing A ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A)))

theorem specSectionHom_specFractionRingMap (V : (specFractionRing A).Opens) (r : A) :
    Desingularization.Blowup.sectionsRingHom (specFractionRingMap A) V r = ((specFractionRing A).presheaf.map (homOfLE le_top).op).hom
      ((Scheme.ΓSpecIso (CommRingCat.of (FractionRing A))).inv.hom (algebraMap A (FractionRing A) r)) := by
  unfold sectionsRingHom
  rw [Scheme.Hom.appLE]
  simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  congr 1
  exact congr($(Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap A (FractionRing A)))).hom r).symm

theorem specSectionHom_specFractionRingMap_isUnit {s : A} (hs : s ∈ nonZeroDivisors A) (V : (specFractionRing A).Opens) :
    IsUnit (Desingularization.Blowup.sectionsRingHom (specFractionRingMap A) V s) := by
  rw [specSectionHom_specFractionRingMap]
  exact ((IsLocalization.map_units (FractionRing A) ⟨s, hs⟩).map _).map _

private theorem coe_support_specIdealSheaf_eq_zeroLocus (I : Ideal A) :
    ((Desingularization.Blowup.specIdealSheaf I).support : Set (Spec (CommRingCat.of A))) =
      PrimeSpectrum.zeroLocus (I : Set A) := by
  unfold specIdealSheaf
  rw [Scheme.IdealSheafData.coe_support_ofIdealTop, Spec_zeroLocus, ← Ideal.coe_comap,
    Ideal.comap_map_of_bijective _ (ConcreteCategory.bijective_of_isIso (C := CommRingCat) _)]

theorem isEffectiveCartier_comap_specFractionRingMap {I : Ideal A} (hs : ∃ s ∈ I, s ∈ nonZeroDivisors A) :
    Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((Desingularization.Blowup.specIdealSheaf I).comap (specFractionRingMap A)) := by
  obtain ⟨s, hsI, hs⟩ := hs
  have htop : (Desingularization.Blowup.specIdealSheaf I).comap (specFractionRingMap A) = ⊤ := by
    rw [← Scheme.IdealSheafData.support_eq_bot_iff]
    refine TopologicalSpace.Closeds.ext (Set.eq_empty_of_forall_notMem fun y hy => ?_)
    rw [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage, Set.mem_preimage,
      coe_support_specIdealSheaf_eq_zeroLocus] at hy
    have hmem : algebraMap A (FractionRing A) s ∈ y.asIdeal := hy hsI
    exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem (IsLocalization.map_units (FractionRing A) ⟨s, hs⟩))
  rw [htop]
  exact Desingularization.FunctorialResolution.Composition.isEffectiveCartier_top

def fractionRingToBlowup {I : Ideal A} (hs : ∃ s ∈ I, s ∈ nonZeroDivisors A) : specFractionRing A ⟶ Desingularization.Blowup.affineBlowup I :=
  (Desingularization.Blowup.isBlowupAlongIdealSheaf_affineBlowup_toSpec I).lift (specFractionRingMap A) (isEffectiveCartier_comap_specFractionRingMap hs)

theorem fractionRingToBlowup_comp_toSpec {I : Ideal A} (hs : ∃ s ∈ I, s ∈ nonZeroDivisors A) :
    fractionRingToBlowup hs ≫ Desingularization.Blowup.AffineBlowup.toSpec I = specFractionRingMap A := by
  exact IsBlowupAlongIdealSheaf.lift_comp _ _ _

instance quasiCompact_fractionRingToBlowup [IsNoetherianRing A] {I : Ideal A} (hs : ∃ s ∈ I, s ∈ nonZeroDivisors A) :
    QuasiCompact (fractionRingToBlowup hs) := by
  haveI : QuasiCompact (fractionRingToBlowup hs ≫ Desingularization.Blowup.AffineBlowup.toSpec I) := by rw [fractionRingToBlowup_comp_toSpec]; infer_instance
  exact QuasiCompact.of_comp _ (Desingularization.Blowup.AffineBlowup.toSpec I)

instance quasiSeparated_fractionRingToBlowup [IsNoetherianRing A] {I : Ideal A} (hs : ∃ s ∈ I, s ∈ nonZeroDivisors A) :
    QuasiSeparated (fractionRingToBlowup hs) := by
  haveI : QuasiSeparated (fractionRingToBlowup hs ≫ Desingularization.Blowup.AffineBlowup.toSpec I) := by rw [fractionRingToBlowup_comp_toSpec]; infer_instance
  exact QuasiSeparated.of_comp _ (Desingularization.Blowup.AffineBlowup.toSpec I)

abbrev spanChartOpen {m : ℕ} (c : Fin m → A) (i : Fin m) : (Desingularization.Blowup.affineBlowup (spanIdeal c)).Opens :=
  Desingularization.Blowup.affineBlowupChart (spanIdeal c) (spanGen c i) ''ᵁ ⊤

theorem isAffineOpen_spanChartOpen {m : ℕ} (c : Fin m → A) (i : Fin m) : IsAffineOpen (spanChartOpen c i) := by
  exact (isAffineOpen_top _).image_of_isOpenImmersion _

def spanChartSite {m : ℕ} (c : Fin m → A) (i : Fin m) : (Desingularization.Blowup.affineBlowup (spanIdeal c)).AffineZariskiSite := ⟨spanChartOpen c i, isAffineOpen_spanChartOpen c i⟩

private theorem coe_reesGenerator_eq (I : Ideal A) (a : I) :
    ((reesGenerator I a : reesAlgebra I) : Polynomial A) = Polynomial.C (a : A) * Polynomial.X := by
  unfold reesGenerator
  simp [reesDegreeOneMonomial, Polynomial.C_mul_X_eq_monomial]

private theorem reesGenerator_mem_span_spanGen {m : ℕ} (c : Fin m → A) (a : spanIdeal c) :
    reesGenerator (spanIdeal c) a ∈
      Ideal.span (Set.range fun i => reesGenerator (spanIdeal c) (spanGen c i)) := by
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun (R := A) (v := c) (x := (a : A))).mp a.2
  have key : reesGenerator (spanIdeal c) a =
      ∑ i, algebraMap A (reesAlgebra (spanIdeal c)) (r i) * reesGenerator (spanIdeal c) (spanGen c i) := by
    apply Subtype.ext
    simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, Subalgebra.coe_algebraMap,
      coe_reesGenerator_eq, Polynomial.algebraMap_eq]
    rw [← hr]
    simp [spanGen, Finset.sum_mul, mul_assoc]
  rw [key]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

theorem iSup_spanChartOpen {m : ℕ} (c : Fin m → A) : ⨆ i, spanChartOpen c i = ⊤ := by
  have h := Proj.iSup_basicOpen_eq_top (reesGrading (spanIdeal c))
    (fun i => reesGenerator (spanIdeal c) (spanGen c i))
    ((reesGrading_irrelevant_le_span _).trans
      (Ideal.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact reesGenerator_mem_span_spanGen c a)))
  refine (iSup_congr fun i => ?_).trans h
  exact (Scheme.Hom.image_top_eq_opensRange _).trans (opensRange_affineBlowupChart_eq_basicOpen _ _)

abbrev blowupChartOpen (I : Ideal A) (t : A) : (Desingularization.Blowup.affineBlowup I).Opens :=
  Desingularization.Blowup.AffineBlowup.toSpec I ⁻¹ᵁ PrimeSpectrum.basicOpen t

def IsConductorElement (t : A) : Prop :=
  ∀ x ∈ integralClosure A (FractionRing A),
    ∃ a : A, algebraMap A (FractionRing A) a = algebraMap A (FractionRing A) t * x

theorem coe_support_specIdealSheaf (I : Ideal A) :
    ((Desingularization.Blowup.specIdealSheaf I).support : Set (Spec (CommRingCat.of A))) = PrimeSpectrum.zeroLocus (I : Set A) := by
  exact coe_support_specIdealSheaf_eq_zeroLocus I

theorem not_mem_support_of_mem_basicOpen {I : Ideal A} (t : A) (ht : t ∈ I) :
    ∀ x ∈ (PrimeSpectrum.basicOpen t : (Spec (CommRingCat.of A)).Opens), x ∉ (Desingularization.Blowup.specIdealSheaf I).support := by
  intro x hx hxs
  have h : x ∈ ((Desingularization.Blowup.specIdealSheaf I).support : Set (Spec (CommRingCat.of A))) := hxs
  rw [coe_support_specIdealSheaf] at h
  exact hx (h ht)

theorem isAffineOpen_preimage_of_isIso_restrict {X Y : Scheme.{u}} (f : X ⟶ Y) (O : Y.Opens) (hO : IsAffineOpen O)
    [IsIso (f ∣_ O)] : IsAffineOpen (f ⁻¹ᵁ O) := by
  haveI : IsAffine O := hO
  exact IsAffine.of_isIso (f ∣_ O)

theorem isAffineOpen_blowupChartOpen {I : Ideal A} (t : A) (ht : t ∈ I) : IsAffineOpen (blowupChartOpen I t) := by
  have hb : Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong
      (Desingularization.Blowup.AffineBlowup.toSpec I) (Desingularization.Blowup.specIdealSheaf I) :=
    Desingularization.Blowup.isBlowupAlongIdealSheaf_affineBlowup_toSpec I
  haveI := Desingularization.FunctorialResolution.TowerAppend.isIso_restrict_of_disjoint_support hb _
    (not_mem_support_of_mem_basicOpen t ht)
  exact isAffineOpen_preimage_of_isIso_restrict _ _ (IsAffineOpen.Spec_basicOpen (R := CommRingCat.of A) t)

theorem dense_basicOpen_of_mem_nonZeroDivisors [IsReduced A] {t : A} (htn : t ∈ nonZeroDivisors A) :
    Dense (PrimeSpectrum.basicOpen t : Set (PrimeSpectrum A)) := by
  have hv : PrimeSpectrum.vanishingIdeal (PrimeSpectrum.basicOpen t : Set (PrimeSpectrum A)) = ⊥ := by
    refine eq_bot_iff.mpr fun x hx => ?_
    rw [PrimeSpectrum.mem_vanishingIdeal] at hx
    have hxt : x * t ∈ PrimeSpectrum.vanishingIdeal (Set.univ : Set (PrimeSpectrum A)) := by
      rw [PrimeSpectrum.mem_vanishingIdeal]
      intro p _
      by_cases htp : t ∈ p.asIdeal
      · exact p.asIdeal.mul_mem_left x htp
      · exact p.asIdeal.mul_mem_right t (hx p htp)
    rw [PrimeSpectrum.vanishingIdeal_univ, mem_nilradical] at hxt
    exact (Ideal.mem_bot).mpr ((mem_nonZeroDivisors_iff.mp htn).2 x hxt.eq_zero)
  rw [dense_iff_closure_eq, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hv]
  simp

theorem dense_blowupChartOpen [IsReduced A] {I : Ideal A} (t : A) (ht : t ∈ I) (htn : t ∈ nonZeroDivisors A) :
    Dense ((blowupChartOpen I t : (Desingularization.Blowup.affineBlowup I).Opens) : Set (Desingularization.Blowup.affineBlowup I)) := by
  have hb := Desingularization.Blowup.isBlowupAlongIdealSheaf_affineBlowup_toSpec I
  have hd : Dense ((Desingularization.Blowup.AffineBlowup.toSpec I).base ⁻¹'
      ((Desingularization.Blowup.specIdealSheaf I).support : Set (Spec (CommRingCat.of A)))ᶜ) := by
    have := Desingularization.FunctorialResolution.Composition.dense_compl_support_of_isEffectiveCartier
      hb.isLocallyGeneratedByNonZeroDivisor_comap
    rwa [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage] at this
  exact Desingularization.FunctorialResolution.TowerAppend.dense_preimage_of_isBlowup hb hd
    (dense_basicOpen_of_mem_nonZeroDivisors htn)

theorem fractionRingToBlowup_mem_blowupChartOpen {I : Ideal A} (hs : ∃ s ∈ I, s ∈ nonZeroDivisors A) (t : A) (htn : t ∈ nonZeroDivisors A)
    (y : specFractionRing A) : (fractionRingToBlowup hs).base y ∈ blowupChartOpen I t := by
  show (fractionRingToBlowup hs ≫ Desingularization.Blowup.AffineBlowup.toSpec I).base y ∈ PrimeSpectrum.basicOpen t
  rw [fractionRingToBlowup_comp_toSpec]
  intro hy
  exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hy (IsLocalization.map_units (FractionRing A) ⟨t, htn⟩))

theorem exists_mem_nonZeroDivisors_of_isNowhereDense [IsReduced A] [IsNoetherianRing A] (I : Ideal A)
    (h : IsNowhereDense ((Desingularization.FunctorialResolution.Ingredients.specIdealSheafOfIdeal I : (Spec (CommRingCat.of A)).IdealSheafData).support :
      Set (Spec (CommRingCat.of A)))) : ∃ s ∈ I, s ∈ nonZeroDivisors A := by
  have hZ : interior (closure (PrimeSpectrum.zeroLocus (I : Set A))) = ∅ := by
    have h' := h
    rw [show Desingularization.FunctorialResolution.Ingredients.specIdealSheafOfIdeal I =
      Desingularization.Blowup.specIdealSheaf I from rfl, coe_support_specIdealSheaf] at h'
    exact h'
  have hmin : ∀ p ∈ minimalPrimes A, ¬ I ≤ p := by
    intro p hp hIp
    have hprime : p.IsPrime := hp.1.1
    have hcomp : PrimeSpectrum.zeroLocus (p : Set A) ∈ irreducibleComponents (PrimeSpectrum A) := by
      rw [PrimeSpectrum.zeroLocus_ideal_mem_irreducibleComponents, hprime.radical]
      exact hp
    have hfin : (irreducibleComponents (PrimeSpectrum A)).Finite :=
      TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
    set U := (⋃₀ (irreducibleComponents (PrimeSpectrum A) \ {PrimeSpectrum.zeroLocus (p : Set A)}))ᶜ with hU
    have hUopen : IsOpen U := by
      rw [hU, isOpen_compl_iff, Set.sUnion_eq_biUnion]
      exact (hfin.subset Set.sdiff_subset).isClosed_biUnion
        fun W hW => isClosed_of_mem_irreducibleComponents W hW.1
    have hcl := closure_sUnion_irreducibleComponents_sdiff_singleton hfin _ hcomp
    have hUZ : U ⊆ PrimeSpectrum.zeroLocus (p : Set A) := hcl ▸ subset_closure
    have hUI : U ⊆ interior (closure (PrimeSpectrum.zeroLocus (I : Set A))) :=
      interior_maximal (hUZ.trans ((PrimeSpectrum.zeroLocus_anti_mono hIp).trans subset_closure)) hUopen
    rw [hZ, Set.subset_empty_iff] at hUI
    have hpZ : (⟨p, hprime⟩ : PrimeSpectrum A) ∈ PrimeSpectrum.zeroLocus (p : Set A) := fun _ hx => hx
    rw [← hcl, ← hU, hUI, closure_empty] at hpZ
    exact hpZ
  have hfinP := minimalPrimes.finite_of_isNoetherianRing A
  obtain ⟨s, hsI, hsP⟩ : ∃ s ∈ I, ∀ p ∈ minimalPrimes A, s ∉ p := by
    by_contra hne
    push Not at hne
    have hsub : (I : Set A) ⊆ ⋃ p ∈ (hfinP.toFinset : Set (Ideal A)), (p : Set A) := by
      intro x hx
      obtain ⟨p, hp, hxp⟩ := hne x hx
      exact Set.mem_biUnion (by simpa using hp) hxp
    obtain ⟨p, hp, hIp⟩ := (Ideal.subset_union_prime (f := id) ⊥ ⊥
      (fun q hq _ _ => ((hfinP.mem_toFinset).mp hq).1.1)).mp hsub
    exact hmin p ((hfinP.mem_toFinset).mp hp) hIp
  have key : ∀ x : A, x * s = 0 → x = 0 := by
    intro x hx
    have hxr : x ∈ (⊥ : Ideal A).radical := by
      rw [← Ideal.sInf_minimalPrimes]
      refine Ideal.mem_sInf.mpr fun p hp => ?_
      have hpp : p.IsPrime := hp.1.1
      rcases hpp.mem_or_mem (show x * s ∈ p by rw [hx]; exact p.zero_mem) with hxp | hsp
      · exact hxp
      · exact absurd hsp (hsP p hp)
    obtain ⟨n, hn⟩ := hxr
    exact IsNilpotent.eq_zero ⟨n, by simpa using hn⟩
  exact ⟨s, hsI, mem_nonZeroDivisors_iff.mpr ⟨fun x hx => key x (by rw [mul_comm]; exact hx), key⟩⟩

end Desingularization.FunctorialResolution.AffineCharts

import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.StalkMatrices
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.MinorsUnderPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.PullbackStalkIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.StalkIdeals
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

section

variable {X : Scheme.{u}}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.stalkIdeal_le_map_germ (A : X.IdealSheafData) {W0 : X.affineOpens} {x : X} (hx : x ∈ W0.1) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.stalkIdeal A x ≤ (A.ideal W0).map (X.presheaf.germ W0.1 x hx).hom := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨W, hxW, s, hs, rfl⟩
  obtain ⟨W'', hx'', h1, h2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.exists_affineOpen_le_both hxW hx
  have hr := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.map_mem_ideal_of_le A h1 hs
  rw [← A.map_ideal h2] at hr
  have hm := Ideal.mem_map_of_mem (X.presheaf.germ W''.1 x hx'').hom hr
  rw [Ideal.map_map] at hm
  have hc : (X.presheaf.germ W''.1 x hx'').hom.comp (X.presheaf.map (homOfLE h2).op).hom =
      (X.presheaf.germ W0.1 x hx).hom :=
    RingHom.ext (fun t => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.germ_map_homOfLE h2 hx'' t)
  rw [hc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.germ_map_homOfLE] at hm
  exact hm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.stalkIdeal_le_maximalIdeal_of_mem_support (A : X.IdealSheafData) {x : X} (hx : x ∈ (A.support : Set X)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.stalkIdeal A x ≤ maximalIdeal (X.presheaf.stalk x) := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨W, hxW, s, hs, rfl⟩
  have hz := (Scheme.IdealSheafData.mem_support_iff_of_mem hxW).1 hx
  rw [Scheme.mem_zeroLocus_iff] at hz
  have hb := hz s hs
  rw [Scheme.mem_basicOpen X s x hxW] at hb
  exact (mem_maximalIdeal _).2 hb

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.isUnit_germ_iff_not_mem_primeIdealOf {W : X.affineOpens} {x : X} (hx : x ∈ W.1) (a : Γ(X, W.1)) :
    IsUnit (X.presheaf.germ W.1 x hx a) ↔ a ∉ (W.2.primeIdealOf ⟨x, hx⟩).asIdeal := by
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hx⟩ : W.1)
  have hl : IsLocalization.AtPrime (X.presheaf.stalk x) (W.2.primeIdealOf ⟨x, hx⟩).asIdeal :=
    W.2.isLocalization_stalk ⟨x, hx⟩
  exact IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk x) (W.2.primeIdealOf ⟨x, hx⟩).asIdeal a

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.exists_prime_stalkIdeal_le_not_mem (I F : X.IdealSheafData) (T : Γ(X, ⊤))
    (hF : ∀ (W : X.affineOpens) (g : Γ(X, W.1)), g ∈ F.ideal W ↔ ∃ k : ℕ,
      (X.presheaf.map (homOfLE le_top).op T) ^ k * g ∈ I.ideal W)
    {x : X} (hx : x ∈ (F.support : Set X)) :
    ∃ q : Ideal (X.presheaf.stalk x), q.IsPrime ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.stalkIdeal I x ≤ q ∧ X.presheaf.germ ⊤ x trivial T ∉ q := by
  by_contra hne
  push Not at hne
  have hrad : X.presheaf.germ ⊤ x trivial T ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.stalkIdeal I x).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro J ⟨hJ, hJp⟩
    exact hne J hJp hJ
  obtain ⟨k, hk⟩ := hrad
  obtain ⟨V, hV, hxV, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens)
    (show x ∈ (⊤ : X.Opens) from trivial)
  let W0 : X.affineOpens := ⟨V, hV⟩
  have hx0 : x ∈ W0.1 := hxV
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hx0⟩ : W0.1)
  have hl : IsLocalization.AtPrime (X.presheaf.stalk x) (W0.2.primeIdealOf ⟨x, hx0⟩).asIdeal :=
    W0.2.isLocalization_stalk ⟨x, hx0⟩
  set T0 : Γ(X, W0.1) := X.presheaf.map (homOfLE le_top).op T with hT0
  have hgT : X.presheaf.germ ⊤ x trivial T = algebraMap Γ(X, W0.1) (X.presheaf.stalk x) T0 :=
    (TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE le_top) x hx0 T).symm
  have hk' : algebraMap Γ(X, W0.1) (X.presheaf.stalk x) (T0 ^ k) ∈
      (I.ideal W0).map (algebraMap Γ(X, W0.1) (X.presheaf.stalk x)) := by
    rw [map_pow, ← hgT]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.stalkIdeal_le_map_germ I hx0 hk
  obtain ⟨⟨a, m⟩, ham⟩ := (IsLocalization.mem_map_algebraMap_iff
    (W0.2.primeIdealOf ⟨x, hx0⟩).asIdeal.primeCompl (X.presheaf.stalk x)).1 hk'
  rw [← map_mul] at ham
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (W0.2.primeIdealOf ⟨x, hx0⟩).asIdeal.primeCompl
    (X.presheaf.stalk x)).1 ham
  have hgF : (c : Γ(X, W0.1)) * m ∈ F.ideal W0 := by
    rw [hF]
    refine ⟨k, ?_⟩
    have e : T0 ^ k * ((c : Γ(X, W0.1)) * m) = c * (T0 ^ k * m) := by ring
    rw [← hT0, e, hc]
    exact Ideal.mul_mem_left _ _ a.2
  have hz := (Scheme.IdealSheafData.mem_support_iff_of_mem hx0).1 hx
  rw [Scheme.mem_zeroLocus_iff] at hz
  have hb := hz _ hgF
  rw [Scheme.mem_basicOpen X _ x hx0] at hb
  apply hb
  have hmem : (c : Γ(X, W0.1)) * m ∈ (W0.2.primeIdealOf ⟨x, hx0⟩).asIdeal.primeCompl :=
    (W0.2.primeIdealOf ⟨x, hx0⟩).asIdeal.primeCompl.mul_mem c.2 m.2
  exact IsLocalization.map_units (X.presheaf.stalk x) (⟨_, hmem⟩ : (W0.2.primeIdealOf ⟨x, hx0⟩).asIdeal.primeCompl)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.germ_globalSection_mem_stalkIdeal_comap {Y : Scheme.{u}} (f : X ⟶ Y) (t : Γ(Y, ⊤)) (x : X) :
    X.presheaf.germ ⊤ x trivial (f.appTop t) ∈
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.stalkIdeal ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {t})).comap f) x := by
  obtain ⟨E, hE, hxE, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens)
    (show f.base x ∈ (⊤ : Y.Opens) from trivial)
  let E0 : Y.affineOpens := ⟨E, hE⟩
  obtain ⟨V, hV, hxV, hVE⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens)
    (show x ∈ f ⁻¹ᵁ E0.1 from hxE)
  let W' : X.affineOpens := ⟨V, hV⟩
  refine Ideal.subset_span ⟨W', hxV, f.appLE E0.1 W'.1 hVE (Y.presheaf.map (homOfLE le_top).op t), ?_, ?_⟩
  · rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ f E0 W' hVE]
    apply Ideal.mem_map_of_mem
    rw [Scheme.IdealSheafData.ofIdealTop_ideal]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self t)
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.germ_appLE_eq_sectionsToStalk]
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk
    rw [CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply, Scheme.Hom.germ_stalkMap_apply]
    rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.StalkIdeals

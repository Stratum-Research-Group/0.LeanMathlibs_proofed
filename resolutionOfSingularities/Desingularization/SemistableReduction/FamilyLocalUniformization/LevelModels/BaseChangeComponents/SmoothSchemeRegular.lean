import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.StandardSmoothRegular
open AlgebraicGeometry CategoryTheory
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.SmoothRegularity

theorem opens_spec_field_eq_top_of_mem {k : Type u} [Field k] (U : (Spec (CommRingCat.of k)).Opens)
    (y : Spec (CommRingCat.of k)) (hy : y ∈ U) : U = ⊤ := by
  ext z
  have hz : z = y := @Subsingleton.elim (PrimeSpectrum k) _ z y
  simp [hz, hy]

theorem isRegularLocalRing_stalk_of_smooth {k : Type u} [Field k] {G : Scheme.{u}} (s : G ⟶ Spec (CommRingCat.of k)) [Smooth s] (x : G) :
    IsRegularLocalRing (G.presheaf.stalk x) := by
  obtain ⟨U, hU, V, hV, hxV, e, hst⟩ := Smooth.exists_isStandardSmooth s x
  have hT : U = ⊤ := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.SmoothRegularity.opens_spec_field_eq_top_of_mem U _ (e hxV)
  subst hT
  let ε : k ≃+* Γ(Spec (CommRingCat.of k), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv
  have h2 := RingHom.isStandardSmooth_respectsIso.2 _ ε hst
  let _ : Algebra k Γ(G, V) := ((s.appLE ⊤ V e).hom.comp ε.toRingHom).toAlgebra
  have h3 : Algebra.IsStandardSmooth k Γ(G, V) := h2
  let _ : Algebra Γ(G, V) (G.presheaf.stalk ((⟨x, hxV⟩ : V) : G)) :=
    TopCat.Presheaf.algebra_section_stalk G.presheaf (⟨x, hxV⟩ : V)
  have hloc : IsLocalization.AtPrime (G.presheaf.stalk ((⟨x, hxV⟩ : V) : G))
      (hV.primeIdealOf ⟨x, hxV⟩).asIdeal := hV.isLocalization_stalk ⟨x, hxV⟩
  have hreg := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.SmoothRegularity.isRegularLocalRing_localization_of_isStandardSmooth k Γ(G, V) h3 (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
  have key : IsRegularLocalRing (G.presheaf.stalk ((⟨x, hxV⟩ : V) : G)) :=
    IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv (hV.primeIdealOf ⟨x, hxV⟩).asIdeal.primeCompl
      (Localization.AtPrime (hV.primeIdealOf ⟨x, hxV⟩).asIdeal)
      (G.presheaf.stalk ((⟨x, hxV⟩ : V) : G))).toRingEquiv
  exact key

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.SmoothRegularity

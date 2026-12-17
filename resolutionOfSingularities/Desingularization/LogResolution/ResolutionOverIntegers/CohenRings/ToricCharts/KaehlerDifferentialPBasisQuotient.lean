import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.KaehlerDifferentialSpan
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.PBasisFiniteExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.WindowPropositions.PBasisOfUnramified
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace UnramifiedChart
open KaehlerDifferential

universe u

theorem exists_smul_mem_span_kaehlerD_quotient_of_isPBasis (p : ℕ) [Fact p.Prime] {Λ A κ : Type u} [CommRing Λ] [CommRing A] [Algebra Λ A] [Field κ] [CharP κ p]
    (red : Λ →+* κ) (hred : Function.Surjective red) {ee : ℕ} (sb : Fin ee → Λ)
    (hpb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasis p (fun i => red (sb i))) (hft : Algebra.FiniteType Λ A) (g : A)
    (hker : ∀ l, red l = 0 → algebraMap Λ A l ∈ Ideal.span {g}) (𝔪 : Ideal A) [h𝔪 : 𝔪.IsMaximal] (hg : g ∈ 𝔪)
    (GA : Set A) (hGA : Ideal.span GA = 𝔪) :
    ∃ y : Fin ee → A, ∃ r : A, r - 1 ∈ 𝔪 ∧ ∀ ω : Ω[(A ⧸ Ideal.span {g})⁄ℤ],
      Ideal.Quotient.mk (Ideal.span {g}) r • ω ∈ Submodule.span (A ⧸ Ideal.span {g})
        (D ℤ (A ⧸ Ideal.span {g}) '' (Ideal.Quotient.mk (Ideal.span {g}) '' (GA ∪ Set.range y))) := by
  classical
  set I := Ideal.span {g} with hI
  have hI𝔪 : I ≤ 𝔪 := by rw [hI, Ideal.span_le, Set.singleton_subset_iff]; exact hg
  set π := Ideal.Quotient.mk I
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  set 𝔪B := 𝔪.map π with h𝔪B
  have hmem : ∀ x : A, π x ∈ 𝔪B → x ∈ 𝔪 := by
    intro x hx
    obtain ⟨z, hz, hzx⟩ := (Ideal.mem_map_iff_of_surjective π hπ).1 hx
    have hzx' : z - x ∈ I := Ideal.Quotient.eq.1 hzx
    have h2 := 𝔪.sub_mem hz (hI𝔪 hzx')
    rwa [sub_sub_cancel] at h2
  have hmaxB : 𝔪B.IsMaximal := by
    rcases Ideal.map_eq_top_or_isMaximal_of_surjective π hπ h𝔪 with h | h
    · exfalso
      have h1 : π 1 ∈ 𝔪B := by rw [h𝔪B, h]; trivial
      exact h𝔪.ne_top ((Ideal.eq_top_iff_one _).2 (hmem 1 h1))
    · exact h
  have hkerB : ∀ l ∈ RingHom.ker red, (π.comp (algebraMap Λ A)) l = 0 := by
    intro l hl
    show π (algebraMap Λ A l) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hker l hl)
  let ψ : κ →+* A ⧸ I := (Ideal.Quotient.lift (RingHom.ker red) (π.comp (algebraMap Λ A)) hkerB).comp
    (RingHom.quotientKerEquivOfSurjective hred).symm.toRingHom
  have hψ : ∀ l, ψ (red l) = π (algebraMap Λ A l) := by
    intro l
    have hs : (RingHom.quotientKerEquivOfSurjective hred).symm (red l) = Ideal.Quotient.mk _ l := by
      rw [RingEquiv.symm_apply_eq, RingHom.quotientKerEquivOfSurjective_apply_mk]
    simp only [ψ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hs,
      Ideal.Quotient.lift_mk]
  letI : Algebra κ (A ⧸ I) := ψ.toAlgebra
  letI : Algebra Λ κ := red.toAlgebra
  haveI : IsScalarTower Λ κ (A ⧸ I) := IsScalarTower.of_algebraMap_eq fun l => by
    show (algebraMap Λ (A ⧸ I)) l = ψ (red l)
    rw [hψ]; rfl
  haveI : Algebra.FiniteType Λ (A ⧸ I) := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ Λ I)
    (Ideal.Quotient.mkₐ_surjective Λ I)
  have hftB : Algebra.FiniteType κ (A ⧸ I) := Algebra.FiniteType.of_restrictScalars_finiteType Λ κ (A ⧸ I)
  have hpbR := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.isPBasis_iff_isPBasisOfRing (fun i => red (sb i))).1 hpb
  have hκfin : Module.Finite κ Ω[κ⁄ℤ] := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction.finite_kaehlerDifferential_of_isPBasisRing p _ hpbR
  have hBfin : Module.Finite (A ⧸ I) Ω[(A ⧸ I)⁄ℤ] := finite_kaehlerDifferential_of_finiteType hκfin hftB
  have hL : ∃ b' : Fin ee → (A ⧸ I) ⧸ 𝔪B,
      Submodule.span ((A ⧸ I) ⧸ 𝔪B) (Set.range fun i => D ℤ ((A ⧸ I) ⧸ 𝔪B) (b' i)) = ⊤ := by
    letI : Field ((A ⧸ I) ⧸ 𝔪B) := Ideal.Quotient.field 𝔪B
    haveI : Algebra.FiniteType κ ((A ⧸ I) ⧸ 𝔪B) := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ κ 𝔪B)
      (Ideal.Quotient.mkₐ_surjective κ 𝔪B)
    haveI : Module.Finite κ ((A ⧸ I) ⧸ 𝔪B) := finite_of_finite_type_of_isJacobsonRing κ _
    haveI : CharP ((A ⧸ I) ⧸ 𝔪B) p := charP_of_injective_algebraMap (algebraMap κ _).injective p
    obtain ⟨b', hb'⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.existsPBasisOfFiniteExtension p κ ((A ⧸ I) ⧸ 𝔪B) _ hpb
    obtain ⟨bb, hbb⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedTaylorPresentation.PBasisKaehler.exists_basis_kaehlerDifferential_of_isPBasisOfRing p b' ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.isPBasis_iff_isPBasisOfRing b').1 hb')
    refine ⟨b', ?_⟩
    have h1 := bb.span_eq
    rw [show (⇑bb) = fun i => D ℤ ((A ⧸ I) ⧸ 𝔪B) (b' i) from funext hbb] at h1
    exact h1
  obtain ⟨b', hb'span⟩ := hL
  have hsurj : Function.Surjective ((Ideal.Quotient.mk 𝔪B).comp π) :=
    Ideal.Quotient.mk_surjective.comp hπ
  choose y hy using fun i => hsurj (b' i)
  have hG : Ideal.span (π '' GA) = 𝔪B := by rw [← Ideal.map_span, hGA]
  have hY : Submodule.span ((A ⧸ I) ⧸ 𝔪B)
      (Set.range fun z : (π '' Set.range y) => D ℤ ((A ⧸ I) ⧸ 𝔪B) (Ideal.Quotient.mk 𝔪B z.1)) = ⊤ := by
    refine eq_top_iff.2 (le_trans (le_of_eq hb'span.symm) (Submodule.span_le.2 ?_))
    rintro _ ⟨i, rfl⟩
    refine Submodule.subset_span ⟨⟨π (y i), Set.mem_image_of_mem π (Set.mem_range_self i)⟩, ?_⟩
    show D ℤ _ (Ideal.Quotient.mk 𝔪B (π (y i))) = D ℤ _ (b' i)
    rw [← hy i]; rfl
  obtain ⟨rB, hrB, hspan⟩ := exists_sub_one_mem_smul_mem_span_kaehlerD 𝔪B (π '' GA) (π '' Set.range y) hG hY hBfin
  obtain ⟨r, rfl⟩ := hπ rB
  refine ⟨y, r, hmem _ (by rw [map_sub, map_one]; exact hrB), fun ω => ?_⟩
  rw [Set.image_union]
  exact hspan ω

end UnramifiedChart
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts

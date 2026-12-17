import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartCriterionOfPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.KaehlerDifferentialSpan
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.WindowPropositions.PBasisOfUnramified
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace ToricChartCriterion
open KaehlerDifferential

universe u

theorem finite_kaehler_of_finiteType_of_isPBasis (p : ℕ) [Fact p.Prime] {Λ κ B : Type u} [CommRing Λ] [Field κ] [CharP κ p] [CommRing B]
    [Algebra Λ B] (red : Λ →+* κ) (hred : Function.Surjective red) {ee : ℕ} (sb : Fin ee → Λ)
    (hpb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasis p (fun i => red (sb i))) (hft : Algebra.FiniteType Λ B)
    (hker : ∀ l, red l = 0 → algebraMap Λ B l = 0) : Module.Finite B Ω[B⁄ℤ] := by
  have hkerB : ∀ l ∈ RingHom.ker red, (algebraMap Λ B) l = 0 := fun l hl => hker l hl
  let ψ : κ →+* B := (Ideal.Quotient.lift (RingHom.ker red) (algebraMap Λ B) hkerB).comp
    (RingHom.quotientKerEquivOfSurjective hred).symm.toRingHom
  have hψ : ∀ l, ψ (red l) = algebraMap Λ B l := by
    intro l
    have e : (RingHom.quotientKerEquivOfSurjective hred).symm (red l) = Ideal.Quotient.mk _ l := by
      rw [RingEquiv.symm_apply_eq, RingHom.quotientKerEquivOfSurjective_apply_mk]
    simp only [ψ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, e,
      Ideal.Quotient.lift_mk]
  letI : Algebra κ B := ψ.toAlgebra
  letI : Algebra Λ κ := red.toAlgebra
  haveI : IsScalarTower Λ κ B := IsScalarTower.of_algebraMap_eq fun l => by
    show (algebraMap Λ B) l = ψ (red l)
    rw [hψ]
  have hftB : Algebra.FiniteType κ B := Algebra.FiniteType.of_restrictScalars_finiteType Λ κ B
  have hpbR := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.isPBasis_iff_isPBasisOfRing (fun i => red (sb i))).1 hpb
  have hκfin : Module.Finite κ Ω[κ⁄ℤ] := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction.finite_kaehlerDifferential_of_isPBasisRing p _ hpbR
  exact UnramifiedChart.finite_kaehlerDifferential_of_finiteType hκfin hftB

def primeSaturation {A B : Type*} [CommRing A] [CommRing B] (ι : A →+* B) (P : Ideal A) [P.IsPrime]
    (N : Submodule B Ω[B⁄ℤ]) : Submodule B Ω[B⁄ℤ] where
  carrier := {ω | ∃ g : A, g ∉ P ∧ ι g • ω ∈ N}
  zero_mem' := ⟨1, fun h => ‹P.IsPrime›.ne_top ((Ideal.eq_top_iff_one _).2 h), by rw [smul_zero]; exact N.zero_mem⟩
  add_mem' := by
    rintro a b ⟨g1, hg1, h1⟩ ⟨g2, hg2, h2⟩
    refine ⟨g1 * g2, fun h => (‹P.IsPrime›.mem_or_mem h).elim hg1 hg2, ?_⟩
    rw [map_mul, smul_add]
    refine N.add_mem ?_ ?_
    · rw [mul_comm, mul_smul]; exact N.smul_mem _ h1
    · rw [mul_smul]; exact N.smul_mem _ h2
  smul_mem' := by
    rintro c a ⟨g, hg, h⟩
    refine ⟨g, hg, ?_⟩
    rw [smul_comm]; exact N.smul_mem _ h

theorem primeSaturation_eq_top {A B : Type*} [CommRing A] [CommRing B] (ι : A →+* B) (P : Ideal A) [P.IsPrime]
    (N : Submodule B Ω[B⁄ℤ]) (f1 : A) (hf1 : IsUnit (ι f1))
    (hloc : ∀ z : B, ∃ a : A, ∃ n : ℕ, ι f1 ^ n * z = ι a)
    (hA : ∀ a : A, ∃ g : A, g ∉ P ∧ ι g • D ℤ B (ι a) ∈ N) : primeSaturation ι P N = ⊤ := by
  have hDA : ∀ a : A, D ℤ B (ι a) ∈ primeSaturation ι P N := fun a => hA a
  have hD : ∀ z : B, D ℤ B z ∈ primeSaturation ι P N := by
    intro z
    obtain ⟨a, n, hz⟩ := hloc z
    have h1 : D ℤ B (ι f1 ^ n * z) = D ℤ B (ι a) := by rw [hz]
    rw [Derivation.leibniz] at h1
    have h2 : ι f1 ^ n • D ℤ B z = D ℤ B (ι a) - z • D ℤ B (ι f1 ^ n) := by rw [← h1]; abel
    have h3 : ι f1 ^ n • D ℤ B z ∈ primeSaturation ι P N := by
      rw [h2]
      refine (primeSaturation ι P N).sub_mem (hDA a) ((primeSaturation ι P N).smul_mem z ?_)
      rw [Derivation.leibniz_pow]
      exact Submodule.smul_of_tower_mem _ n ((primeSaturation ι P N).smul_mem _ (hDA f1))
    exact UnramifiedChart.mem_of_isUnit_smul (hf1.pow n) h3
  rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨z, rfl⟩
  exact hD z

theorem exists_not_mem_smul_mem_of_primeSaturation_eq_top {A B : Type*} [CommRing A] [CommRing B] (ι : A →+* B) (P : Ideal A) [hP : P.IsPrime]
    (N : Submodule B Ω[B⁄ℤ]) (hfin : Module.Finite B Ω[B⁄ℤ]) (htop : primeSaturation ι P N = ⊤) :
    ∃ g : A, g ∉ P ∧ ∀ ω : Ω[B⁄ℤ], ι g • ω ∈ N := by
  classical
  obtain ⟨s, hs⟩ := hfin.fg_top
  have hg : ∀ ω : Ω[B⁄ℤ], ∃ g : A, g ∉ P ∧ ι g • ω ∈ N := fun ω => htop.ge (Submodule.mem_top (x := ω))
  choose g hgP hgN using hg
  refine ⟨∏ ω ∈ s, g ω, fun h => ?_, fun ω => ?_⟩
  · obtain ⟨ω, -, hω⟩ := Ideal.IsPrime.prod_mem_iff.1 h
    exact hgP ω hω
  · have hω : ω ∈ Submodule.span B (s : Set Ω[B⁄ℤ]) := hs ▸ Submodule.mem_top
    induction hω using Submodule.span_induction with
    | zero => rw [smul_zero]; exact N.zero_mem
    | add a b _ _ ha hb => rw [smul_add]; exact N.add_mem ha hb
    | smul c a _ ha => rw [smul_comm]; exact N.smul_mem _ ha
    | mem a ha =>
      rw [← Finset.mul_prod_erase s g ha, map_mul, mul_comm, mul_smul]
      exact N.smul_mem _ (hgN a)

end ToricChartCriterion
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts

import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UnitsInSubmonoid
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter NNReal
universe u

namespace UntiltPointSubalgebra
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def inclusionRingHom (A₀ R : Subalgebra Λ K) (h : ∀ a ∈ A₀, a ∈ R) : A₀ →+* R where
  toFun a := ⟨a, h a a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def submonoidOfIsUnitIn (A₀ R : Subalgebra Λ K) : Submonoid A₀ where
  carrier := {b | IsUnitIn R (b : K)}
  one_mem' := ⟨one_mem _, one_ne_zero, by simp only [OneMemClass.coe_one, inv_one]; exact one_mem _⟩
  mul_mem' {a b} ha hb := by
    show IsUnitIn R ((a * b : A₀) : K)
    push_cast; exact isUnitIn_mul ha hb

theorem exists_untiltPoint_liesOver {m : ℕ} (t : Fin m → Λ) (V : PerfectCompleteValuation p O) (hC : UntiltFieldIsValued V)
    (ξ : WittVector p O) (hξ : IsDistinguished V ξ) (w : LocalSeminorm Λ K) (A₀ : Subalgebra Λ K) (h1 : ∀ a ∈ A₀, a ∈ w.R)
    (hfr : ∀ x ∈ w.R, ∃ a ∈ A₀, ∃ b ∈ A₀, w.v b ≠ 0 ∧ x = a / b)
    (hadm : ∀ i, w.v (algebraMap Λ K (t i)) < 1)
    (η₀ : A₀ →+* UntiltRing V ξ) (hη : ∀ r : A₀, (untiltRingNorm V ξ (η₀ r) : ℝ) = w.v r) : ∃ P : UntiltPoint V Λ K t, P.LiesOver w := by
  obtain ⟨-, hD, hmul, -, h0, hιn, -⟩ := hC ξ hξ
  have := hD
  letI : Algebra A₀ w.R := (inclusionRingHom A₀ w.R h1).toAlgebra
  have am : ∀ a : A₀, ((algebraMap A₀ w.R a : w.R) : K) = (a : K) := fun _ => rfl
  have hL : IsLocalization (submonoidOfIsUnitIn A₀ w.R) w.R := by
    rw [isLocalization_iff]
    refine ⟨fun ⟨y, hy⟩ => ?_, fun z => ?_, fun {x y} hxy => ⟨1, ?_⟩⟩
    · refine isUnit_iff_exists_inv.2 ⟨⟨(y : K)⁻¹, hy.2.2⟩, Subtype.ext ?_⟩
      show (y : K) * (y : K)⁻¹ = 1
      exact mul_inv_cancel₀ hy.2.1
    · obtain ⟨a, ha, b, hb, hbv, e⟩ := hfr z z.2
      have hbU : IsUnitIn w.R b := isUnitIn_of_toFun_ne_zero (h1 b hb) hbv
      refine ⟨(⟨a, ha⟩, ⟨⟨b, hb⟩, hbU⟩), Subtype.ext ?_⟩
      show (z : K) * b = a
      rw [e]; field_simp [hbU.2.1]
    · have : ((algebraMap A₀ w.R x : w.R) : K) = (algebraMap A₀ w.R y : w.R) := congrArg Subtype.val hxy
      rw [am, am] at this
      simp [Subtype.ext this]
  let g : A₀ →+* UntiltField V ξ := (algebraMap (UntiltRing V ξ) (UntiltField V ξ)).comp η₀
  have nO0 : untiltRingNorm V ξ 0 = 0 := by
    have := hιn 0; rw [map_zero, (h0 0).2 rfl] at this; exact this.symm
  have hgn : ∀ a : A₀, (untiltFieldNorm V ξ (g a) : ℝ) = w.v a := fun a => by
    show (untiltFieldNorm V ξ (algebraMap _ _ (η₀ a)) : ℝ) = _; rw [hιn, hη]
  have hg : ∀ y : submonoidOfIsUnitIn A₀ w.R, IsUnit (g y) := by
    rintro ⟨y, hy⟩
    have hne : η₀ y ≠ 0 := by
      intro e
      have := hη y; rw [e, nO0] at this
      have h' : w.v y = 0 := by rw [← this]; simp
      exact ((w.supp _ hy.1).1 h') hy
    exact IsLocalization.map_units (UntiltField V ξ) (⟨η₀ y, mem_nonZeroDivisors_of_ne_zero hne⟩ : nonZeroDivisors (UntiltRing V ξ))
  let η : w.R →+* UntiltField V ξ := IsLocalization.lift (M := submonoidOfIsUnitIn A₀ w.R) hg
  have hηz : ∀ z : w.R, (untiltFieldNorm V ξ (η z) : ℝ) = w.v z := by
    intro z
    obtain ⟨⟨a, ⟨s, hs⟩⟩, e⟩ := IsLocalization.surj (submonoidOfIsUnitIn A₀ w.R) z
    have e1 : η z * g s = g a := by
      have := congrArg η e
      rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at this; exact this
    have e2 : (untiltFieldNorm V ξ (η z) : ℝ) * w.v s = w.v a := by
      rw [← hgn, ← hgn, ← NNReal.coe_mul, ← hmul, e1]
    have e3 : w.v z * w.v s = w.v a := by
      have := congrArg Subtype.val e
      simp only [MulMemClass.coe_mul, am] at this
      rw [← w.mul _ z.2 _ (h1 s s.2), this]
    have hs0 : w.v s ≠ 0 := fun h => ((w.supp _ hs.1).1 h) hs
    exact mul_right_cancel₀ hs0 (e2.trans e3.symm)
  refine ⟨⟨ξ, hξ, w.R, η, fun x => ?_, fun i => ?_, fun c => ?_⟩, rfl, fun f => ?_⟩
  · rw [← w.supp _ x.2, ← hηz, ← h0 (η x)]
    constructor
    · intro h; rw [h]; simp
    · intro h; exact_mod_cast h
  · have := hηz (algebraMap Λ w.R (t i))
    rw [← NNReal.coe_lt_coe, this]; exact hadm i
  · have := hηz (algebraMap Λ w.R c)
    rw [← NNReal.coe_le_coe, this]; exact w.triv c
  · unfold UntiltPoint.seminorm
    split_ifs with hf
    · exact (hηz ⟨f, hf⟩).symm
    · exact w.junk f hf

end UntiltPointSubalgebra
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

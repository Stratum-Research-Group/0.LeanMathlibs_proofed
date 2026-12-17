import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.IntegerFractions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TrivialPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UnitsInSubmonoid
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UnitsInSubmonoidSupplement
section
open NNReal
universe u
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.inclusionRingHom (A₀ : Subalgebra ℤ K) (R : Subalgebra k K) (h : ∀ a ∈ A₀, a ∈ R) : A₀ →+* R where
  toFun a := ⟨a, h a a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.submonoidOfUnitsIn (A₀ : Subalgebra ℤ K) (R : Subalgebra k K) : Submonoid A₀ where
  carrier := {b | _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (b : K)}
  one_mem' := ⟨one_mem _, one_ne_zero, by simp only [OneMemClass.coe_one, inv_one]; exact one_mem _⟩
  mul_mem' {a b} ha hb := by
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R ((a * b : A₀) : K)
    push_cast; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.isUnitIn_mul ha hb

variable (M : Submonoid ℤ) [IsLocalization M k]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

include M in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.exists_untiltPoint_liesOver (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) [Algebra k (WittVector p O)] (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V)
    (ξ : WittVector p O) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm k K) (A₀ : Subalgebra ℤ K) (h1 : ∀ a ∈ A₀, a ∈ w.R)
    (hfr : ∀ x ∈ w.R, ∃ a ∈ A₀, ∃ b ∈ A₀, w.v b ≠ 0 ∧ x = a / b)
    (η₀ : A₀ →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ) (hη : ∀ r : A₀, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ (η₀ r) : ℝ) = w.v r) : ∃ P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K, P.LiesOver w := by
  obtain ⟨-, hD, hmul, -, h0, hιn, -⟩ := hC ξ hξ
  haveI := hD
  letI : Algebra A₀ w.R := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.inclusionRingHom A₀ w.R h1).toAlgebra
  have am : ∀ a : A₀, ((algebraMap A₀ w.R a : w.R) : K) = (a : K) := fun _ => rfl
  have hL : IsLocalization (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.submonoidOfUnitsIn A₀ w.R) w.R := by
    rw [isLocalization_iff]
    refine ⟨fun ⟨y, hy⟩ => ?_, fun z => ?_, fun {x y} hxy => ⟨1, ?_⟩⟩
    · refine isUnit_iff_exists_inv.2 ⟨⟨(y : K)⁻¹, hy.2.2⟩, Subtype.ext ?_⟩
      show (y : K) * (y : K)⁻¹ = 1
      exact mul_inv_cancel₀ hy.2.1
    · obtain ⟨a, ha, b, hb, hbv, e⟩ := hfr z z.2
      have hbU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn w.R b := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.isUnitIn_of_toFun_ne_zero (h1 b hb) hbv
      refine ⟨(⟨a, ha⟩, ⟨⟨b, hb⟩, hbU⟩), Subtype.ext ?_⟩
      show (z : K) * b = a
      rw [e]; field_simp [hbU.2.1]
    · have : ((algebraMap A₀ w.R x : w.R) : K) = (algebraMap A₀ w.R y : w.R) := congrArg Subtype.val hxy
      rw [am, am] at this
      simp [Subtype.ext this]
  let g : A₀ →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ := (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ)).comp η₀
  have nO0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ 0 = 0 := by
    have := hιn 0; rw [map_zero, (h0 0).2 rfl] at this; exact this.symm
  have hgn : ∀ a : A₀, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (g a) : ℝ) = w.v a := fun a => by
    show (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (algebraMap _ _ (η₀ a)) : ℝ) = _; rw [hιn, hη]
  have hg : ∀ y : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.submonoidOfUnitsIn A₀ w.R, IsUnit (g y) := by
    rintro ⟨y, hy⟩
    have hne : η₀ y ≠ 0 := by
      intro e
      have := hη y; rw [e, nO0] at this
      have h' : w.v y = 0 := by rw [← this]; simp
      exact ((w.supp _ hy.1).1 h') hy
    exact IsLocalization.map_units (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ) (⟨η₀ y, mem_nonZeroDivisors_of_ne_zero hne⟩ : nonZeroDivisors (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ))
  let η : w.R →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ := IsLocalization.lift (M := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.submonoidOfUnitsIn A₀ w.R) hg
  have hηz : ∀ z : w.R, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (η z) : ℝ) = w.v z := by
    intro z
    obtain ⟨⟨a, ⟨s, hs⟩⟩, e⟩ := IsLocalization.surj (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.submonoidOfUnitsIn A₀ w.R) z
    have e1 : η z * g s = g a := by
      have := congrArg η e
      rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at this; exact this
    have e2 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (η z) : ℝ) * w.v s = w.v a := by
      rw [← hgn, ← hgn, ← NNReal.coe_mul, ← hmul, e1]
    have e3 : w.v z * w.v s = w.v a := by
      have := congrArg Subtype.val e
      simp only [MulMemClass.coe_mul, am] at this
      rw [← w.mul _ z.2 _ (h1 s s.2), this]
    have hs0 : w.v s ≠ 0 := fun h => ((w.supp _ hs.1).1 h) hs
    exact mul_right_cancel₀ hs0 (e2.trans e3.symm)
  have hcomm : ∀ c : k, η (algebraMap k w.R c) = algebraMap k (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ) c := by
    intro c
    have : η.comp (algebraMap k w.R) = algebraMap k (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ) :=
      IsLocalization.ringHom_ext M (RingHom.ext_int _ _)
    exact RingHom.congr_fun this c
  let ηa : w.R →ₐ[k] _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ := { η with commutes' := hcomm }
  refine ⟨⟨ξ, hξ, w.R, ηa, fun x => ?_⟩, rfl, fun f => ?_⟩
  · show η x = 0 ↔ ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn w.R (x : K)
    rw [← w.supp _ x.2, ← hηz, ← h0 (η x)]
    constructor
    · intro h; rw [h]; simp
    · intro h; exact_mod_cast h
  · unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm
    split_ifs with hf
    · exact (hηz ⟨f, hf⟩).symm
    · exact w.junk f hf

end

end Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UnitsInSubmonoidSupplement

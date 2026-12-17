import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Mathlib.LinearAlgebra.DFinsupp
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}
variable {j : ℕ} (G : TorusGrading k K j) (P : UntiltPoint Vp k K t)

def homogeneousPiece (l : Fin j → ℤ) : Submodule k K := G.pc l ⊓ Subalgebra.toSubmodule P.R

def gradedSupport : Submodule k K := ⨆ l, homogeneousPiece G P l

theorem homogeneousPiece_iSupIndep : iSupIndep (homogeneousPiece G P) := G.indep.mono fun _ => inf_le_left

def pieceInclusion (l : Fin j → ℤ) : homogeneousPiece G P l →ₗ[k] P.R where
  toFun y := ⟨y, y.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def gradedSum : (Π₀ l, homogeneousPiece G P l) →ₗ[k] K := DFinsupp.lsum ℕ fun l => (homogeneousPiece G P l).subtype

theorem gradedSum_injective : Function.Injective (gradedSum G P) := (homogeneousPiece_iSupIndep G P).dfinsupp_lsum_injective

theorem exists_gradedSum_eq {x : K} (hx : x ∈ gradedSupport G P) : ∃ a, gradedSum G P a = x := by
  rw [gradedSupport, Submodule.iSup_eq_range_dfinsupp_lsum] at hx
  exact LinearMap.mem_range.1 hx

theorem gradedSum_mem_gradedSupport (a : Π₀ l, homogeneousPiece G P l) : gradedSum G P a ∈ gradedSupport G P := by
  rw [gradedSupport, Submodule.iSup_eq_range_dfinsupp_lsum]
  exact LinearMap.mem_range.2 ⟨a, rfl⟩

variable (χ : (Fin j → ℤ) → UntiltField Vp P.ξ)

noncomputable def twistSum : (Π₀ l, homogeneousPiece G P l) →+ UntiltField Vp P.ξ :=
  DFinsupp.sumAddHom fun l => (AddMonoidHom.mulLeft (χ l)).comp
    (P.η.toAddMonoidHom.comp (pieceInclusion G P l).toAddMonoidHom)

theorem twistSum_single (l : Fin j → ℤ) (y : homogeneousPiece G P l) :
    twistSum G P χ (DFinsupp.single l y) = χ l * P.η (pieceInclusion G P l y) := by
  simp [twistSum]

open Classical in
noncomputable def twist (x : K) : UntiltField Vp P.ξ :=
  if h : x ∈ gradedSupport G P then twistSum G P χ (Classical.choose (exists_gradedSum_eq G P h)) else 0

theorem twist_gradedSum (a : Π₀ l, homogeneousPiece G P l) : twist G P χ (gradedSum G P a) = twistSum G P χ a := by
  have h := gradedSum_mem_gradedSupport G P a
  rw [twist, dif_pos h]
  congr 1
  exact gradedSum_injective G P (Classical.choose_spec (exists_gradedSum_eq G P h))

theorem twist_add {x y : K} (hx : x ∈ gradedSupport G P) (hy : y ∈ gradedSupport G P) :
    twist G P χ (x + y) = twist G P χ x + twist G P χ y := by
  obtain ⟨a, rfl⟩ := exists_gradedSum_eq G P hx
  obtain ⟨b, rfl⟩ := exists_gradedSum_eq G P hy
  rw [← map_add, twist_gradedSum, twist_gradedSum, twist_gradedSum, map_add]

theorem twist_zero : twist G P χ 0 = 0 := by
  rw [← map_zero (gradedSum G P), twist_gradedSum, map_zero]

theorem twist_of_mem_homogeneousPiece {l : Fin j → ℤ} {y : K} (hy : y ∈ homogeneousPiece G P l) :
    twist G P χ y = χ l * P.η ⟨y, hy.2⟩ := by
  have e : gradedSum G P (DFinsupp.single l ⟨y, hy⟩) = y := by
    simp [gradedSum]
  rw [show twist G P χ y = twist G P χ (gradedSum G P (DFinsupp.single l ⟨y, hy⟩)) by rw [e], twist_gradedSum, twistSum_single]
  rfl

theorem homogeneousPiece_le_gradedSupport (l : Fin j → ℤ) : homogeneousPiece G P l ≤ gradedSupport G P := le_iSup (homogeneousPiece G P) l

theorem mul_mem_homogeneousPiece_add {l m : Fin j → ℤ} {x y : K} (hx : x ∈ homogeneousPiece G P l) (hy : y ∈ homogeneousPiece G P m) : x * y ∈ homogeneousPiece G P (l + m) :=
  ⟨G.mul l m x y hx.1 hy.1, P.R.mul_mem hx.2 hy.2⟩

theorem mul_mem_gradedSupport {x y : K} (hx : x ∈ gradedSupport G P) (hy : y ∈ gradedSupport G P) : x * y ∈ gradedSupport G P := by
  refine Submodule.iSup_induction (homogeneousPiece G P) (motive := fun x => x * y ∈ gradedSupport G P) hx (fun l x hx => ?_)
    (by rw [zero_mul]; exact zero_mem _) (fun x z hx hz => by rw [add_mul]; exact add_mem hx hz)
  exact Submodule.iSup_induction (homogeneousPiece G P) (motive := fun y => x * y ∈ gradedSupport G P) hy
    (fun m y hy => homogeneousPiece_le_gradedSupport G P _ (mul_mem_homogeneousPiece_add G P hx hy)) (by rw [mul_zero]; exact zero_mem _)
    (fun y z hy hz => by rw [mul_add]; exact add_mem hy hz)

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}
variable {j : ℕ} (G : TorusGrading k K j) (P : UntiltPoint Vp k K t) (χ : (Fin j → ℤ) → UntiltField Vp P.ξ)

theorem twist_mul (hχ : ∀ l m, χ (l + m) = χ l * χ m) {x y : K} (hx : x ∈ gradedSupport G P) (hy : y ∈ gradedSupport G P) :
    twist G P χ (x * y) = twist G P χ x * twist G P χ y := by
  have key := Submodule.iSup_induction (homogeneousPiece G P)
    (motive := fun x => x ∈ gradedSupport G P ∧ twist G P χ (x * y) = twist G P χ x * twist G P χ y) hx
    (fun l x hx => by
      refine ⟨homogeneousPiece_le_gradedSupport G P _ hx, ?_⟩
      have key2 := Submodule.iSup_induction (homogeneousPiece G P)
        (motive := fun y => y ∈ gradedSupport G P ∧ twist G P χ (x * y) = twist G P χ x * twist G P χ y) hy
        (fun m y hy => by
          refine ⟨homogeneousPiece_le_gradedSupport G P _ hy, ?_⟩
          rw [twist_of_mem_homogeneousPiece G P χ (mul_mem_homogeneousPiece_add G P hx hy), twist_of_mem_homogeneousPiece G P χ hx, twist_of_mem_homogeneousPiece G P χ hy, hχ]
          have e : (⟨x * y, (mul_mem_homogeneousPiece_add G P hx hy).2⟩ : P.R) = ⟨x, hx.2⟩ * ⟨y, hy.2⟩ := rfl
          rw [e, map_mul]; ring)
        ⟨zero_mem _, by rw [mul_zero, twist_zero, mul_zero]⟩
        (fun y z hy hz => by
          obtain ⟨hy, ey⟩ := hy
          obtain ⟨hz, ez⟩ := hz
          have hxM := homogeneousPiece_le_gradedSupport G P _ hx
          exact ⟨add_mem hy hz, by rw [mul_add, twist_add G P χ (mul_mem_gradedSupport G P hxM hy) (mul_mem_gradedSupport G P hxM hz),
            twist_add G P χ hy hz, ey, ez, mul_add]⟩)
      exact key2.2)
    ⟨zero_mem _, by rw [zero_mul, twist_zero, zero_mul]⟩
    (fun x z hx hz => by
      obtain ⟨hx, ex⟩ := hx
      obtain ⟨hz, ez⟩ := hz
      exact ⟨add_mem hx hz, by rw [add_mul, twist_add G P χ (mul_mem_gradedSupport G P hx hy) (mul_mem_gradedSupport G P hz hy),
        twist_add G P χ hx hz, ex, ez, add_mul]⟩)
  exact key.2

theorem one_mem_homogeneousPiece_zero : (1 : K) ∈ homogeneousPiece G P 0 := ⟨G.one, P.R.one_mem⟩

theorem twist_one (hχ0 : χ 0 = 1) : twist G P χ 1 = 1 := by
  rw [twist_of_mem_homogeneousPiece G P χ (one_mem_homogeneousPiece_zero G P), hχ0, one_mul]
  exact (congrArg P.η (rfl : (⟨1, (one_mem_homogeneousPiece_zero G P).2⟩ : P.R) = 1)).trans (map_one P.η)

theorem algebraMap_mem_homogeneousPiece_zero (c : k) : algebraMap k K c ∈ homogeneousPiece G P 0 := by
  refine ⟨?_, P.R.algebraMap_mem c⟩
  rw [Algebra.algebraMap_eq_smul_one]
  exact (G.pc 0).smul_mem c G.one

theorem twist_algebraMap (hχ0 : χ 0 = 1) (c : k) : twist G P χ (algebraMap k K c) = P.η (algebraMap k P.R c) := by
  rw [twist_of_mem_homogeneousPiece G P χ (algebraMap_mem_homogeneousPiece_zero G P c), hχ0, one_mul]
  rfl

theorem mem_gradedSupport_of_isHomogeneous {B : Subalgebra k K} (hB : G.IsHomogeneous B) (hBP : B ≤ P.R) {x : K} (hx : x ∈ B) : x ∈ gradedSupport G P := by
  have h1 : x ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule B := hB hx
  have hle : (⨆ l, G.pc l ⊓ Subalgebra.toSubmodule B) ≤ gradedSupport G P :=
    iSup_mono fun l => inf_le_inf_left (G.pc l) (fun y hy => hBP hy)
  exact hle h1

noncomputable def twistRingHom (B : Subalgebra k K) (hB : G.IsHomogeneous B) (hBP : B ≤ P.R) (hχ : ∀ l m, χ (l + m) = χ l * χ m)
    (hχ0 : χ 0 = 1) : B →+* UntiltField Vp P.ξ where
  toFun x := twist G P χ x
  map_one' := twist_one G P χ hχ0
  map_mul' x y := twist_mul G P χ hχ (mem_gradedSupport_of_isHomogeneous G P hB hBP x.2) (mem_gradedSupport_of_isHomogeneous G P hB hBP y.2)
  map_zero' := twist_zero G P χ
  map_add' x y := twist_add G P χ (mem_gradedSupport_of_isHomogeneous G P hB hBP x.2) (mem_gradedSupport_of_isHomogeneous G P hB hBP y.2)

theorem twistRingHom_apply (B : Subalgebra k K) (hB : G.IsHomogeneous B) (hBP : B ≤ P.R) (hχ : ∀ l m, χ (l + m) = χ l * χ m)
    (hχ0 : χ 0 = 1) (x : B) : twistRingHom G P χ B hB hBP hχ hχ0 x = twist G P χ x := rfl

theorem twistRingHom_algebraMap (B : Subalgebra k K) (hB : G.IsHomogeneous B) (hBP : B ≤ P.R) (hχ : ∀ l m, χ (l + m) = χ l * χ m)
    (hχ0 : χ 0 = 1) (c : k) : twistRingHom G P χ B hB hBP hχ hχ0 (algebraMap k B c) = P.η (algebraMap k P.R c) :=
  twist_algebraMap G P χ hχ0 c

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusTwistLocalization

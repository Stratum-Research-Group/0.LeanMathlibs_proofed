import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.NormalizedBlowupResolution.NormalizedBlowupResolutionConditions
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.NormalizedBlowupResolution
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
universe u

namespace GlobalDomination
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isLocalSubalgebra_and_exists_dominates_of_mem_normalizedBlowup (hB : SubalgebraSpecProperties k) {W : BirationalSpace k K} {J : IdealSheaf k K} {R' : Subalgebra k K} (h : R' ∈ normalizedBlowup W J) :
    IsLocalSubalgebra R' ∧ ∃ R ∈ W, Dominates R' R := by
  obtain ⟨R, hR, j, -, -, A, -, hsp, hd⟩ := h
  exact ⟨(hB.spec_iff.mp hsp).1, R, hR, hd⟩

theorem isOpenIn_self (hV : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) : IsOpenIn W W :=
  ⟨subset_rfl, fun _ hR => hV.pt hW hR⟩

theorem le_of_le_of_dominates (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {R R₁ R' : Subalgebra k K}
    (hR : R ∈ W) (hR₁ : R₁ ∈ W) (hl : IsLocalSubalgebra R') (hle : R ≤ R') (hd : Dominates R' R₁) : R ≤ R₁ := by
  obtain ⟨R₃, ⟨hR₃, hd₃⟩, -⟩ := hB.centre hl hle
  obtain ⟨hR₃W, hle₃⟩ := (hV.gen hW hR).mp hR₃
  rw [hV.dom_eq hW hR₁ hR₃W hl hd hd₃]
  exact hle₃

theorem one_mem_of_le_of_one_mem (hI : IdealSheafProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J)
    {R R₁ : Subalgebra k K} (hR : R ∈ W) (hR₁ : R₁ ∈ W) (hle : R ≤ R₁) (h1 : (1 : K) ∈ J R) :
    (1 : K) ∈ J R₁ := by
  rw [hI.gen hW hJ hR hR₁ hle]
  exact Submodule.subset_span h1

theorem one_mem_span_pow_of_one_mem {R : Subalgebra k K} {T : Set K} (h : (1 : K) ∈ T) (d : ℕ) :
    (1 : K) ∈ ((Submodule.span R T ^ d : Submodule R K) : Set K) := by
  have := Submodule.pow_mem_pow (Submodule.span R T) (Submodule.subset_span (R := R) h) d
  simpa using this

theorem one_mem_spanIn_mul_of_one_mem {R : Subalgebra k K} {T T' : Set K} (h : (1 : K) ∈ T) (h' : (1 : K) ∈ T') :
    (1 : K) ∈ spanIn R {f | ∃ a ∈ T, ∃ b ∈ T', f = a * b} :=
  Submodule.subset_span ⟨1, h, 1, h', (one_mul 1).symm⟩

theorem pullback_eq_spanIn_of_dominates (hB : SubalgebraSpecProperties k) (hDU : ModelPointDominatedUnique k) (hPL : ModelPointIsLocal k) {X₀ S' : Scheme.{u}} [IsIntegral X₀]
    [IsIntegral S'] (M₀ : FunctionFieldModel X₀ k K) (J : IdealSheaf k K) (M' : FunctionFieldModel S' k K) {x' : S'} {x0 : X₀}
    (hd0 : Dominates (M'.stalkSubalgebra x') (M₀.stalkSubalgebra x0)) {O : Subalgebra k K} (hO : IsLocalSubalgebra O) (hd : Dominates O (M'.stalkSubalgebra x')) :
    pullback M₀.space J O = spanIn O (pullback M₀.space J (M'.stalkSubalgebra x')) := by
  rw [Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.NormalizedBlowupModels.pullback_eq_spanIn_of_dominates M₀ hDU (hB.self hO) (NormalizedBlowupModels.dominates_trans hd0 hd) J,
    Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.NormalizedBlowupModels.pullback_eq_spanIn_of_dominates M₀ hDU (hPL K S' M' x') hd0 J, NormalizedBlowupModels.spanIn_spanIn_of_le hd.1]

end GlobalDomination

end Desingularization.LogResolution.FFiniteRings.PDegree.NormalizedBlowupResolution

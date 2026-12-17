import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.SpectrumDomination
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open scoped Pointwise
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem pow_subset_of_subset {E : Subalgebra k K} {S : Set K} (h : S ⊆ E) : ∀ n : ℕ, S ^ n ⊆ E
  | 0 => by
    rw [pow_zero]
    intro x hx
    rw [Set.mem_one] at hx
    rw [hx]
    exact one_mem _
  | n + 1 => by
    rw [pow_succ]
    rintro x ⟨a, ha, b, hb, rfl⟩
    exact mul_mem (pow_subset_of_subset h n ha) (h hb)

theorem isOpenIn_spec_of_isAffineChart {E : Subalgebra k K} (hE : GlobalPresentations.IsAffineChart E) : IsOpenIn (spec E) (spec E) :=
  ⟨subset_rfl, fun _ hR => ⟨E, hE, hR, subset_rfl⟩⟩

theorem powIdeal_eq_spanIn_pow {J : IdealSheaf k K} {O : Subalgebra k K} {S : Set K} (h : J O = spanIn O S) (M : ℕ) :
    powIdeal J M O = spanIn O (S ^ M) := by
  show ((Submodule.span O (J O) ^ M : Submodule O K) : Set K) = _
  rw [h]
  show ((Submodule.span O ((Submodule.span O S : Submodule O K) : Set K) ^ M : Submodule O K) : Set K) = _
  rw [Submodule.span_eq, Submodule.span_pow]
  rfl

end

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_finite_homogeneous_isGeneratedOn_pullback (hI : IdealSheafProperties k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {Ξ : IdealSheaf k B.K}
    {G : TorusGrading k B.K 1} (hG : ∀ l, (G.pc l : Set B.K) = {x | HasWeight i μ (l 0) x})
    (hG2 : ∀ L (x : B.K), x ∈ B.F.G.pc L → ∃ e : ℤ, HasWeight i μ e x) (hΞ : B.IsStable Ξ)
    {E : Subalgebra k B.K} (hE : GlobalPresentations.IsAffineChart E) (hEi : G.IsGradedSubalgebra E)
    (hover : ∀ R' ∈ spec E, ∃ Rc ∈ B.space, Dominates R' Rc) :
    ∃ S : Set B.K, S.Finite ∧ IsGeneratedOn E (pullback B.space Ξ) S ∧ (∀ f ∈ S, IsHomogeneous G f) ∧ (∀ f ∈ S, f ≠ 0) ∧ S.Nonempty := by
  have hconv : ∀ L x, x ∈ B.F.G.pc L → ∃ l, x ∈ G.pc l := fun L x hx => by
    obtain ⟨e, he⟩ := hG2 L x hx
    exact ⟨fun _ => e, (mem_component_iff_hasWeight hG).2 he⟩
  have hsp : G.IsCoveredByGradedCharts B.space := fun R hR => by
    obtain ⟨affineChart, h1, h2, h3, h4⟩ := B.F.inv R hR
    exact ⟨affineChart, h1, isGradedSubalgebra_of_isGradedSubalgebra_of_refines hconv h2, h3, h4⟩
  have hsE : G.IsCoveredByGradedCharts (spec E) := fun R hR => ⟨E, hE, hEi, hR, subset_rfl⟩
  have hiX : G.IsHomogeneousIdeal B.space Ξ := by
    apply hI.inv_loc
    intro R hR
    obtain ⟨affineChart, h1, h2, h3, h4⟩ := B.F.inv R hR
    obtain ⟨S, hSA, hSh, hSg⟩ := hΞ.1.2.1 affineChart h1 h2 h4
    refine ⟨affineChart, S, h1, isGradedSubalgebra_of_isGradedSubalgebra_of_refines hconv h2, h3, ⟨hSA, hSg⟩, fun f hf => ?_⟩
    obtain ⟨L, hL⟩ := hSh f hf
    exact ⟨_, (hconv L f hL).choose_spec⟩
  obtain ⟨h1, -, h3⟩ := hI.pull_idl (W := B.space) (W' := spec E) (J := Ξ) B.F.var (isOpenIn_spec_of_isAffineChart hE) hover hΞ.1.1
  exact hI.inv_fin h1 (h3 G hsp hsE hiX) hE hEi subset_rfl

theorem powIdeal_pullback_eq_spanIn_pow_of_isValuationSubalgebra (hB : SubalgebraSpecProperties k) (hI : IdealSheafProperties k) {B : LocalizedFrame k} {Ξ : IdealSheaf k B.K} {E : Subalgebra k B.K}
    (hover : ∀ R' ∈ spec E, ∃ Rc ∈ B.space, Dominates R' Rc) {S : Set B.K} (hS : IsGeneratedOn E (pullback B.space Ξ) S)
    (M : ℕ) {O : Subalgebra k B.K} (hO : IsValuationSubalgebra O) (hEO : E ≤ O) :
    powIdeal (pullback B.space Ξ) M O = spanIn O (S ^ M) := by
  apply powIdeal_eq_spanIn_pow
  have hOl : IsLocalSubalgebra O := (hB.val hO).1
  obtain ⟨R', ⟨hR', hdom⟩, -⟩ := hB.centre hOl hEO
  obtain ⟨Rc, hRc, hdomc⟩ := hover R' hR'
  have hR'l : IsLocalSubalgebra R' := (hB.spec_iff.mp hR').1
  have h1 := hI.pull_at (J := Ξ) B.F.var hRc hOl (dominates_trans hdom hdomc)
  have h2 := hI.pull_at (J := Ξ) B.F.var hRc hR'l hdomc
  rw [h1, ← spanIn_spanIn_of_le (R := R') hdom.1, ← h2, hS.2 R' hR', spanIn_spanIn_of_le hdom.1]

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement

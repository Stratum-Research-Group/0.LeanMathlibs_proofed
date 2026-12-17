import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ZariskiLocallyProductComap
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.Modifications
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealProductsAndPowers
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (IsZariskiLocallyProduct HasGenericFibers HomogeneousClosureOfNormBounds boundaryTube IsSurjectiveOnLocalRings)

universe u

namespace ExistsDescentOfBallConstTiltIdeal

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem dominates_trans {R R₀ R₂ : Subalgebra k K} (h1 : Dominates R R₀) (h2 : Dominates R₀ R₂) : Dominates R R₂ :=
  ⟨h2.1.trans h1.1, fun x hx => h1.2 (h2.2 hx)⟩

theorem isUnitIn_of_dominates {R R₀ : Subalgebra k K} (hd : Dominates R R₀) {x : K} (hx : x ∈ R₀) (hU : IsUnitIn R x) :
    IsUnitIn R₀ x := by
  by_contra h
  exact (hd.2 ⟨hx, h⟩).2 hU

theorem not_isUnitIn_mul {R : Subalgebra k K} {r x : K} (hr : r ∈ R) (hx : x ∈ R) (h : ¬ IsUnitIn R x) : ¬ IsUnitIn R (r * x) := by
  rintro ⟨-, h0, hi⟩
  apply h
  refine ⟨hx, right_ne_zero_of_mul h0, ?_⟩
  have : x⁻¹ = r * (r * x)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (left_ne_zero_of_mul h0), one_mul]
  rw [this]; exact R.mul_mem hr hi

theorem not_isUnitIn_add {R : Subalgebra k K} (hL : IsLocalSubalgebra R) {x y : K} (hx : x ∈ R) (hy : y ∈ R) (hx' : ¬ IsUnitIn R x)
    (hy' : ¬ IsUnitIn R y) : ¬ IsUnitIn R (x + y) := by
  intro hU
  obtain ⟨-, h0, hi⟩ := hU
  set u := x + y with hu
  have hxu : x * u⁻¹ ∈ R := R.mul_mem hx hi
  have hxu' : ¬ IsUnitIn R (x * u⁻¹) := by rw [mul_comm]; exact not_isUnitIn_mul hi hx hx'
  have hyu : 1 - x * u⁻¹ = y * u⁻¹ := by field_simp; rw [hu]; ring
  rcases hL _ hxu with h | h
  · exact hxu' h
  · rw [hyu, mul_comm] at h; exact not_isUnitIn_mul hi hy hy' h

theorem exists_isUnitIn_of_one_mem_spanIn {R : Subalgebra k K} (hL : IsLocalSubalgebra R) {S : Set K} (hS : S ⊆ R) (h1 : (1 : K) ∈ spanIn R S) :
    ∃ s ∈ S, IsUnitIn R s := by
  by_contra hno
  push Not at hno
  have key : ∀ y ∈ Submodule.span R S, y ∈ R ∧ ¬ IsUnitIn R y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact ⟨hS hy, hno y hy⟩
    | zero => exact ⟨R.zero_mem, fun h => h.2.1 rfl⟩
    | add x y _ _ hx hy => exact ⟨R.add_mem hx.1 hy.1, not_isUnitIn_add hL hx.1 hy.1 hx.2 hy.2⟩
    | smul a y _ hy =>
        rw [Subalgebra.smul_def, smul_eq_mul]
        exact ⟨R.mul_mem a.2 hy.1, not_isUnitIn_mul a.2 hy.1 hy.2⟩
  exact (key 1 h1).2 ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem mem_space_of_mem_normalizedBlowup_of_isUnitIn (hB : ChartAxioms k) (hV : VarietyProperties k) {j : ℕ} (F : EquivariantBoundaryVariety k K j) {Jm : IdealSheaf k K} (hJi : IsCoherentIdeal F.X Jm)
    (hJc : IsCosupportedIn F.X Jm (pullback F.X F.π)) {R : Subalgebra k K} (hRW : R ∈ normalizedBlowup F.X Jm) (hL : IsLocalSubalgebra R)
    {R₃ : Subalgebra k K} (hR₃ : R₃ ∈ F.X) {f : K} (hf : f ∈ F.π R₃) (hd3 : Dominates R R₃) (hfU : IsUnitIn R f) :
    R ∈ F.X := by
  obtain ⟨R₁, hR₁, jj, hjJ, hj0, A, hA, hRA, hd1⟩ := hRW
  subst hA
  obtain ⟨O, hO, hdO⟩ := hB.val_ex hL
  have e : R₁ = R₃ := F.var.2 R₁ hR₁ R₃ hR₃ O hO (dominates_trans hdO hd1) (dominates_trans hdO hd3)
  subst e
  have hfR : f ∈ R₁ := apply_subset_of_isCoherentIdeal F.var F.idl hR₁ hf
  have hfU1 : IsUnitIn R₁ f := isUnitIn_of_dominates hd1 hfR hfU
  have h1pull : (1 : K) ∈ pullback F.X F.π R₁ := by
    have hfp : f ∈ pullback F.X F.π R₁ := Submodule.subset_span ⟨R₁, hR₁, ⟨le_rfl, le_rfl⟩, hf⟩
    have : (1 : K) = (⟨f⁻¹, hfU1.2.2⟩ : R₁) • f := by
      rw [Subalgebra.smul_def, smul_eq_mul]; exact (inv_mul_cancel₀ hfU1.2.1).symm
    rw [this]; exact Submodule.smul_mem _ _ hfp
  obtain ⟨-, n, hn⟩ := hJc R₁ hR₁ h1pull
  rw [one_pow] at hn
  have hJsub : Jm R₁ ⊆ R₁ := apply_subset_of_isCoherentIdeal F.var hJi hR₁
  have hjR : jj ∈ R₁ := hJsub hjJ
  have key : ∀ y ∈ Submodule.span R₁ (Jm R₁),
      y / jj ∈ Algebra.adjoin k ((R₁ : Set K) ∪ (fun g => g / jj) '' Jm R₁) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact Algebra.subset_adjoin (Or.inr ⟨y, hy, rfl⟩)
    | zero => rw [zero_div]; exact Subalgebra.zero_mem _
    | add x y _ _ hx hy => rw [add_div]; exact Subalgebra.add_mem _ hx hy
    | smul a y _ hy =>
        rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
        exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl a.2)) hy
  have hinvA := key 1 hn
  rw [one_div] at hinvA
  have hinvR : jj⁻¹ ∈ R := le_of_mem_spec hRA (BlowupBlowupEqBlowupMul.le_normalization _ hinvA)
  have hjU : IsUnitIn R₁ jj := isUnitIn_of_dominates hd1 hjR ⟨hd1.1 hjR, hj0, hinvR⟩
  have hadj : Algebra.adjoin k ((R₁ : Set K) ∪ (fun g => g / jj) '' Jm R₁) ≤ R₁ := by
    apply Algebra.adjoin_le
    rintro x (hx | ⟨g, hg, rfl⟩)
    · exact hx
    · show g / jj ∈ R₁
      rw [div_eq_mul_inv]; exact R₁.mul_mem (hJsub hg) hjU.2.2
  have hN : IsNormal R₁ := NormalizedBlowupCalculus.isNormal_of_mem hB hV F.var hR₁
  have hAR := ToricExtensionTube.normalization_le hB hadj hN
  obtain ⟨q, hq, hRq⟩ := hRA
  have hRR₁ : R ≤ R₁ := by
    intro x hx
    rw [hRq] at hx
    obtain ⟨a, b, hb, rfl⟩ := (NormalizedBlowupLocalization.mem_localizationAt_iff hq).1 hx
    have hbU : IsUnitIn R (b : K) := by rw [hRq]; exact NormalizedBlowupLocalization.isUnitIn_localizationAt hb
    have hbU1 : IsUnitIn R₁ (b : K) := isUnitIn_of_dominates hd1 (hAR b.2) hbU
    rw [div_eq_mul_inv]
    exact R₁.mul_mem (hAR a.2) hbU1.2.2
  rw [le_antisymm hRR₁ hd1.1]
  exact hR₁

end

end ExistsDescentOfBallConstTiltIdeal

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

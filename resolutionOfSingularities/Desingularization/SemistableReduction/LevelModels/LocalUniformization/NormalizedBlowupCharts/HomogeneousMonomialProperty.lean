import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.SpanImageComap
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators

namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PrincipalMonomialIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem span_span {K : Type u} [Field K] [Algebra k K] (R : Subalgebra vk.integer K) (X : Set K) :
    span R (span R X) = span R X := by
  show ((Submodule.span R (span R X) : Submodule R K) : Set K) = _
  rw [submoduleSpan_span_eq_span_of_le le_rfl]; rfl

theorem span_span_of_le {K : Type u} [Field K] [Algebra k K] {O y : Subalgebra vk.integer K} (h : y ≤ O) (X : Set K) :
    Submodule.span O (span y X) = Submodule.span O X := submoduleSpan_span_eq_span_of_le h X
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PrincipalMonomialIdeals

namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CubeSquareResolves
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PrincipalMonomialIdeals
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem homogeneousMonomialProperty_of_cubeConditions (hL : AlgebraicLemmas vk) (hFL : CubeFamilyProperties vk) (hC : LogTaylorCalculus vk) (hMC : MonomialsMapUnderCube vk) (hPC : IsPrincipalAtPullbackCube vk) :
    ExistsMonomialIntegralClosureOfProduct vk := by
  intro A₀ Ac AU B ι υ _ _ ic μ iU u N jc jU Ξ₁ S J n z hcube hsq hΞ hJ hhom hz hzR hprin
  have hx : ∀ a, B.IsStableIdeal (principalIdeal (jc (μ a))) := fun a => ((hFL.cube_properties _ _ _ _ _ _ hsq.BU).2.2.2.2.2.1 a).1
  have hPst : B.IsStableIdeal (principalIdeal (jc ((∏ b, μ b) ^ n))) := by
    have := isStable_principalIdealSheaf_pow hC.see B _ (isStable_principalIdealSheaf_prod hC.see B _ hx Finset.univ) n
    simpa [map_pow, map_prod] using this
  refine ⟨principalIdeal (jc ((∏ b, μ b) ^ n)), hPst, fun y' hy' ⟨R', hR', hd⟩ => pullback_principalIdealSheaf hL B _ hy' hR' hd, ?_⟩
  rintro y' hy' ⟨R'₀, hR'₀, hd₀⟩ hdz
  have hyL : CommutativeAlgebra.IsLocalSubalgebra y' := (hL.base.pt hy').1
  have hmono : ∀ d ∈ S, ∃ m ∈ monomials B.boundaryIdeal y', ∀ O : Subalgebra vk.integer B.K, y' ≤ O →
      Submodule.span O (pullbackIdeal (jc.comp ic) A₀.variety (J d) R'₀) = Submodule.span O {m} := fun d hd =>
    exists_monomial_generator_of_principal hL hC B _ ((hFL.cube_properties _ _ _ _ _ _ hsq.B0).2.2.2.1 _ (hJ d)) hy' hR'₀ hd₀
      (hPC A₀ Ac AU B ι υ ic μ iU u N jc jU hsq (J d) (hJ d) z y' hz hzR hy' ⟨R'₀, hR'₀, hd₀⟩ hdz (hprin d hd))
  choose! m hm hmO using hmono
  have hmu : ∀ b, jc (μ b) ∈ monomials B.boundaryIdeal y' :=
    (hMC AU B jU ι (fun b => jc (μ b)) (fun _ => 1) hsq.BU y' hyL ⟨R'₀, hR'₀, hd₀⟩).1
  refine ⟨⋃ d ∈ S, (fun g => g * ∏ b, jc (μ b) ^ d b) '' {m d}, ?_, ?_⟩
  · intro x hx'
    simp only [Set.mem_iUnion, Set.image_singleton, Set.mem_singleton_iff] at hx'
    obtain ⟨d, hd, rfl⟩ := hx'
    exact mul_prod_pow_mem_monomials _ d hmu Finset.univ _ (hm d hd)
  ext f
  rw [hL.icl.val_dom hyL, hL.icl.val_dom hyL]
  refine forall_congr' fun O => imp_congr_right fun hO => imp_congr_right fun hOy => ?_
  suffices key : Submodule.span O (pullback B.variety (idealMul (pullbackIdeal jc Ac.variety Ξ₁) (principalIdeal (jc ((∏ b, μ b) ^ n)))) y') =
      Submodule.span O (⋃ d ∈ S, (fun g => g * ∏ b, jc (μ b) ^ d b) '' {m d}) by
    simp only [span]; rw [key]
  have hR'X : R'₀ ∈ cubeModelSpace jc Ac.F.X Ac.F.π (fun a => jU (u a)) N := hsq.Bc.X_eq ▸ hR'₀
  obtain ⟨R₀, hR₀, hdR₀, -⟩ := hR'X
  have hR₀X : R₀ ∈ cubeModelSpace ic A₀.F.X A₀.F.π μ (fun _ => 1) := hcube.X_eq ▸ hR₀
  obtain ⟨R₀s, hR₀s, hdR₀s, -⟩ := hR₀X
  have hR'X0 : R'₀ ∈ cubeModelSpace (jc.comp ic) A₀.F.X A₀.F.π (Sum.elim (fun b => jc (μ b)) fun a => jU (u a))
      (Sum.elim (fun _ => 1) N) := hsq.B0.X_eq ▸ hR'₀
  obtain ⟨R₁, hR₁, hdR₁, -⟩ := hR'X0
  have hOR' : Dominates O R'₀ := dominates_trans hOy hd₀
  have hOc : Dominates (O.comap (jc.restrictScalars vk.integer)) R₀ := dominates_comap_of_dominates_map jc (dominates_trans hOR' hdR₀)
  have hOcc : Dominates ((O.comap (jc.restrictScalars vk.integer)).comap (ic.restrictScalars vk.integer)) R₀s := dominates_comap_of_dominates_map ic (dominates_trans hOc hdR₀s)
  have hOval : IsValuationSubalgebra (O.comap (jc.restrictScalars vk.integer)) := isValuationRing_comap jc hO
  have e₁ : R₁ = R₀s := A₀.F.var.2 R₁ hR₁ R₀s hR₀s (O.comap ((jc.comp ic).restrictScalars vk.integer)) (isValuationRing_comap _ hO)
    (dominates_comap_of_dominates_map _ (dominates_trans hOR' hdR₁)) (by rw [← comap_comap]; exact hOcc)
  have hL1 : Submodule.span O (pullback B.variety (idealMul (pullbackIdeal jc Ac.variety Ξ₁) (principalIdeal (jc ((∏ b, μ b) ^ n)))) y') =
      Submodule.span O (jc '' Ξ₁ R₀) * Submodule.span O {jc ((∏ b, μ b) ^ n)} := by
    show Submodule.span O (span y' _) = _
    rw [span_span_of_le hOy.1, setOf_dominates_eq_apply B.F.var _ hR'₀ hO hOy hd₀]
    show Submodule.span O (span R'₀ _) = _
    rw [submoduleSpan_span_eq_span_of_le hOR'.1, span_setOfMul_eq_mul]
    congr 1
    · show Submodule.span O (span R'₀ _) = _
      rw [submoduleSpan_span_eq_span_of_le hOR'.1, setOf_dominates_map_eq_image Ac.F.var jc Ξ₁ hR₀ hO hOR' hdR₀]
    · show Submodule.span O (span R'₀ _) = _
      rw [submoduleSpan_span_eq_span_of_le hOR'.1]
  have hH : Submodule.span O (jc '' monomialIdealSum A₀ Ac ic μ S J R₀) =
      Submodule.span O (jc '' idealMul Ξ₁ (principalIdeal ((∏ b, μ b) ^ n)) R₀) :=
    span_image_eq_of_span_comap_eq jc O (span_eq_of_integralClosure_eq hL (span_span _ _) (span_span _ _) (hhom R₀ hR₀) hOval hOc.1)
  have hM : Submodule.span O (jc '' idealMul Ξ₁ (principalIdeal ((∏ b, μ b) ^ n)) R₀) =
      Submodule.span O (jc '' Ξ₁ R₀) * Submodule.span O {jc ((∏ b, μ b) ^ n)} := by
    show Submodule.span O (jc '' span R₀ _) = _
    rw [span_image_span_of_le_comap jc O hOc.1, image_setOfMul_eq_setOfMul_image, span_setOfMul_eq_mul]
    congr 1
    show Submodule.span O (jc '' span R₀ _) = _
    rw [span_image_span_of_le_comap jc O hOc.1, Set.image_singleton]
  have hHom : Submodule.span O (jc '' monomialIdealSum A₀ Ac ic μ S J R₀) =
      ⨆ d ∈ S, Submodule.span O {m d} * Submodule.span O {∏ b, jc (μ b) ^ d b} := by
    show Submodule.span O (jc '' span R₀ _) = _
    rw [span_image_span_of_le_comap jc O hOc.1, Set.image_iUnion₂, Submodule.span_iUnion₂]
    refine iSup_congr fun d => iSup_congr fun hd => ?_
    rw [Set.image_image]
    have e2 : (fun g => jc (g * ∏ b, μ b ^ d b)) = (fun g => g * ∏ b, jc (μ b) ^ d b) ∘ jc := by
      funext g; simp [map_prod, map_pow]
    rw [e2, Set.image_comp, span_image_mul_right, ← hmO d hd O hOy.1]
    congr 1
    show Submodule.span O (jc '' span R₀ _) = Submodule.span O (span R'₀ _)
    rw [span_image_span_of_le_comap jc O hOc.1, setOf_dominates_map_eq_image A₀.F.var ic (J d) hR₀s hOval hOc hdR₀s, Set.image_image,
      submoduleSpan_span_eq_span_of_le hOR'.1, setOf_dominates_map_eq_image A₀.F.var (jc.comp ic) (J d) hR₁ hO hOR' hdR₁, e₁]
    rfl
  have hT : Submodule.span O (⋃ d ∈ S, (fun g => g * ∏ b, jc (μ b) ^ d b) '' {m d}) =
      ⨆ d ∈ S, Submodule.span O {m d} * Submodule.span O {∏ b, jc (μ b) ^ d b} := by
    rw [Submodule.span_iUnion₂]
    refine iSup_congr fun d => iSup_congr fun hd => ?_
    rw [span_image_mul_right]
  rw [hL1, ← hM, ← hH, hHom, hT]
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CubeSquareResolves

import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.SpanImageComap
open scoped BigOperators

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.MonomialImages
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem spanIn_idem {K : Type u} [Field K] [Algebra k K] (R : Subalgebra k K) (X : Set K) :
    spanIn R (spanIn R X) = spanIn R X := by
  show ((Submodule.span R (spanIn R X) : Submodule R K) : Set K) = _
  rw [span_spanIn_eq_span_of_le le_rfl]; rfl

theorem span_spanIn_of_le {K : Type u} [Field K] [Algebra k K] {O y : Subalgebra k K} (h : y ≤ O) (X : Set K) :
    Submodule.span O (spanIn y X) = Submodule.span O X := span_spanIn_eq_span_of_le h X
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.MonomialImages

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GoodIdealOnSquareExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.MonomialImages
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem homogeneousMonotone_of_orderCalculus (hL : CommutativeAlgebraHypotheses k) (hFL : FamilyProperties k) (hC : OrderCalculus k) (hMC : MonomialsMapToCube k) (hPC : PrincipalPullbackToCube k) :
    IntegralClosureMonomialOnSquare k := by
  intro A₀ Ac AU B ι υ _ _ ic μ iU u N jc jU Ξ₁ S J n z hcube hsq hΞ hJ hhom hz hzR hprin
  have hx : ∀ a, B.IsStable (principalIdeal (jc (μ a))) := fun a => ((hFL.cubeProperties _ _ _ _ _ _ hsq.BU).2.2.2.2.2.1 a).1
  have hPst : B.IsStable (principalIdeal (jc ((∏ b, μ b) ^ n))) := by
    have := isStable_principalIdeal_pow hC.see B _ (isStable_principalIdeal_prod hC.see B _ hx Finset.univ) n
    simpa [map_pow, map_prod] using this
  refine ⟨principalIdeal (jc ((∏ b, μ b) ^ n)), hPst, fun y' hy' ⟨R', hR', hd⟩ => pullback_principalIdeal hL B _ hy' hR' hd, ?_⟩
  rintro y' hy' ⟨R'₀, hR'₀, hd₀⟩ hdz
  have hyL : BirationalSubalgebras.IsLocalSubalgebra y' := (hL.base.pt hy').1
  have hmono : ∀ d ∈ S, ∃ m ∈ monomials B.boundaryIdeal y', ∀ O : Subalgebra k B.K, y' ≤ O →
      Submodule.span O (pullbackIdeal (jc.comp ic) A₀.space (J d) R'₀) = Submodule.span O {m} := fun d hd =>
    exists_monomial_generator_of_isPrincipalAt hL hC B _ ((hFL.cubeProperties _ _ _ _ _ _ hsq.B0).2.2.2.1 _ (hJ d)) hy' hR'₀ hd₀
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
  suffices key : Submodule.span O (pullback B.space (mulIdeal (pullbackIdeal jc Ac.space Ξ₁) (principalIdeal (jc ((∏ b, μ b) ^ n)))) y') =
      Submodule.span O (⋃ d ∈ S, (fun g => g * ∏ b, jc (μ b) ^ d b) '' {m d}) by
    simp only [spanIn]; rw [key]
  have hR'X : R'₀ ∈ monomialCube jc Ac.F.X Ac.F.π (fun a => jU (u a)) N := hsq.Bc.X_eq ▸ hR'₀
  obtain ⟨R₀, hR₀, hdR₀, -⟩ := hR'X
  have hR₀X : R₀ ∈ monomialCube ic A₀.F.X A₀.F.π μ (fun _ => 1) := hcube.X_eq ▸ hR₀
  obtain ⟨R₀s, hR₀s, hdR₀s, -⟩ := hR₀X
  have hR'X0 : R'₀ ∈ monomialCube (jc.comp ic) A₀.F.X A₀.F.π (Sum.elim (fun b => jc (μ b)) fun a => jU (u a))
      (Sum.elim (fun _ => 1) N) := hsq.B0.X_eq ▸ hR'₀
  obtain ⟨R₁, hR₁, hdR₁, -⟩ := hR'X0
  have hOR' : Dominates O R'₀ := dominates_trans hOy hd₀
  have hOc : Dominates (O.comap jc) R₀ := dominates_comap_of_dominates_map jc (dominates_trans hOR' hdR₀)
  have hOcc : Dominates ((O.comap jc).comap ic) R₀s := dominates_comap_of_dominates_map ic (dominates_trans hOc hdR₀s)
  have hOval : IsValuationSubalgebra (O.comap jc) := isValuationSubalgebra_comap jc hO
  have e₁ : R₁ = R₀s := A₀.F.var.2 R₁ hR₁ R₀s hR₀s (O.comap (jc.comp ic)) (isValuationSubalgebra_comap _ hO)
    (dominates_comap_of_dominates_map _ (dominates_trans hOR' hdR₁)) (by rw [← comap_comap]; exact hOcc)
  have hL1 : Submodule.span O (pullback B.space (mulIdeal (pullbackIdeal jc Ac.space Ξ₁) (principalIdeal (jc ((∏ b, μ b) ^ n)))) y') =
      Submodule.span O (jc '' Ξ₁ R₀) * Submodule.span O {jc ((∏ b, μ b) ^ n)} := by
    show Submodule.span O (spanIn y' _) = _
    rw [span_spanIn_of_le hOy.1, setOf_dominated_eq B.F.var _ hR'₀ hO hOy hd₀]
    show Submodule.span O (spanIn R'₀ _) = _
    rw [span_spanIn_eq_span_of_le hOR'.1, span_products_eq_span_mul_span]
    congr 1
    · show Submodule.span O (spanIn R'₀ _) = _
      rw [span_spanIn_eq_span_of_le hOR'.1, setOf_dominated_map_eq_image Ac.F.var jc Ξ₁ hR₀ hO hOR' hdR₀]
    · show Submodule.span O (spanIn R'₀ _) = _
      rw [span_spanIn_eq_span_of_le hOR'.1]
  have hH : Submodule.span O (jc '' monomialIdealSum A₀ Ac ic μ S J R₀) =
      Submodule.span O (jc '' mulIdeal Ξ₁ (principalIdeal ((∏ b, μ b) ^ n)) R₀) :=
    span_image_eq_of_span_comap_eq jc O (span_eq_of_integralClosureIdeal_eq hL (spanIn_idem _ _) (spanIn_idem _ _) (hhom R₀ hR₀) hOval hOc.1)
  have hM : Submodule.span O (jc '' mulIdeal Ξ₁ (principalIdeal ((∏ b, μ b) ^ n)) R₀) =
      Submodule.span O (jc '' Ξ₁ R₀) * Submodule.span O {jc ((∏ b, μ b) ^ n)} := by
    show Submodule.span O (jc '' spanIn R₀ _) = _
    rw [span_image_spanIn_of_le_comap jc O hOc.1, image_products_eq_products_image, span_products_eq_span_mul_span]
    congr 1
    show Submodule.span O (jc '' spanIn R₀ _) = _
    rw [span_image_spanIn_of_le_comap jc O hOc.1, Set.image_singleton]
  have hHom : Submodule.span O (jc '' monomialIdealSum A₀ Ac ic μ S J R₀) =
      ⨆ d ∈ S, Submodule.span O {m d} * Submodule.span O {∏ b, jc (μ b) ^ d b} := by
    show Submodule.span O (jc '' spanIn R₀ _) = _
    rw [span_image_spanIn_of_le_comap jc O hOc.1, Set.image_iUnion₂, Submodule.span_iUnion₂]
    refine iSup_congr fun d => iSup_congr fun hd => ?_
    rw [Set.image_image]
    have e2 : (fun g => jc (g * ∏ b, μ b ^ d b)) = (fun g => g * ∏ b, jc (μ b) ^ d b) ∘ jc := by
      funext g; simp [map_prod, map_pow]
    rw [e2, Set.image_comp, span_image_mul_right, ← hmO d hd O hOy.1]
    congr 1
    show Submodule.span O (jc '' spanIn R₀ _) = Submodule.span O (spanIn R'₀ _)
    rw [span_image_spanIn_of_le_comap jc O hOc.1, setOf_dominated_map_eq_image A₀.F.var ic (J d) hR₀s hOval hOc hdR₀s, Set.image_image,
      span_spanIn_eq_span_of_le hOR'.1, setOf_dominated_map_eq_image A₀.F.var (jc.comp ic) (J d) hR₁ hO hOR' hdR₁, e₁]
    rfl
  have hT : Submodule.span O (⋃ d ∈ S, (fun g => g * ∏ b, jc (μ b) ^ d b) '' {m d}) =
      ⨆ d ∈ S, Submodule.span O {m d} * Submodule.span O {∏ b, jc (μ b) ^ d b} := by
    rw [Submodule.span_iUnion₂]
    refine iSup_congr fun d => iSup_congr fun hd => ?_
    rw [span_image_mul_right]
  rw [hL1, ← hM, ← hH, hHom, hT]
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GoodIdealOnSquareExists

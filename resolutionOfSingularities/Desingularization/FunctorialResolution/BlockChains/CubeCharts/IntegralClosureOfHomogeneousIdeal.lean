import Desingularization.SemistableReduction.CubeCharts.IntegralClosureOfHomogeneousIdeal
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.SpanImageComap
open scoped BigOperators

namespace Desingularization.SemistableReduction.CubeTranslations.MonomialIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

end Desingularization.SemistableReduction.CubeTranslations.MonomialIdeals

namespace Desingularization.SemistableReduction.CubeTranslations.ExistsGoodModelOnProductCube
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations.MonomialIdeals
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.integralClosureMonomialOfHomogeneousIdeal_of_monomialsMapUnderCube (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hFL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hMC : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.MonomialsMapUnderCube k) (hPC : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.IsPrincipalAtPullbackCube k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.IntegralClosureMonomialOfHomogeneousIdeal k := by
  intro A₀ Ac AU B ι υ _ _ ic μ iU u N jc jU Ξ₁ S J n z hcube hsq hΞ hJ hhom hz hzR hprin
  have hx : ∀ a, B.IsStable (principalIdeal (jc (μ a))) := fun a => ((hFL.cubeProperties _ _ _ _ _ _ hsq.BU).2.2.2.2.2.1 a).1
  have hPst : B.IsStable (principalIdeal (jc ((∏ b, μ b) ^ n))) := by
    have := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.MonomialIdeals.isStable_principalIdeal_pow hC.see B _ (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.MonomialIdeals.isStable_principalIdeal_prod hC.see B _ hx Finset.univ) n
    simpa [map_pow, map_prod] using this
  refine ⟨principalIdeal (jc ((∏ b, μ b) ^ n)), hPst, fun y' hy' ⟨R', hR', hd⟩ => _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.MonomialIdeals.pullback_principalIdeal hL B _ hy' hR' hd, ?_⟩
  rintro y' hy' ⟨R'₀, hR'₀, hd₀⟩ hdz
  have hyL : BirationalAlgebra.IsLocalSubalgebra y' := (hL.base.pt hy').1
  have hmono : ∀ d ∈ S, ∃ m ∈ Desingularization.LogRegularModels.monomials B.uniformizerIdeal y', ∀ O : Subalgebra k B.K, y' ≤ O →
      Submodule.span O (pullAlong (jc.comp ic) A₀.space (J d) R'₀) = Submodule.span O {m} := fun d hd =>
    _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.MonomialIdeals.exists_monomial_generator_of_isPrincipalAt hL hC B _ ((hFL.cubeProperties _ _ _ _ _ _ hsq.B0).2.2.2.1 _ (hJ d)) hy' hR'₀ hd₀
      (hPC A₀ Ac AU B ι υ ic μ iU u N jc jU hsq (J d) (hJ d) z y' hz hzR hy' ⟨R'₀, hR'₀, hd₀⟩ hdz (hprin d hd))
  choose! m hm hmO using hmono
  have hmu : ∀ b, jc (μ b) ∈ Desingularization.LogRegularModels.monomials B.uniformizerIdeal y' :=
    (hMC AU B jU ι (fun b => jc (μ b)) (fun _ => 1) hsq.BU y' hyL ⟨R'₀, hR'₀, hd₀⟩).1
  refine ⟨⋃ d ∈ S, (fun g => g * ∏ b, jc (μ b) ^ d b) '' {m d}, ?_, ?_⟩
  · intro x hx'
    simp only [Set.mem_iUnion, Set.image_singleton, Set.mem_singleton_iff] at hx'
    obtain ⟨d, hd, rfl⟩ := hx'
    exact mul_prod_pow_mem_monomials _ d hmu Finset.univ _ (hm d hd)
  ext f
  rw [hL.icl.val_dom hyL, hL.icl.val_dom hyL]
  refine forall_congr' fun O => imp_congr_right fun hO => imp_congr_right fun hOy => ?_
  suffices key : Submodule.span O (Desingularization.LogRegularModels.pullback B.space (mulIdeal (pullAlong jc Ac.space Ξ₁) (principalIdeal (jc ((∏ b, μ b) ^ n)))) y') =
      Submodule.span O (⋃ d ∈ S, (fun g => g * ∏ b, jc (μ b) ^ d b) '' {m d}) by
    simp only [Desingularization.LogRegularModels.spanIn]; rw [key]
  have hR'X : R'₀ ∈ cubeExtensionSpace jc Ac.F.X Ac.F.π (fun a => jU (u a)) N := hsq.Bc.X_eq ▸ hR'₀
  obtain ⟨R₀, hR₀, hdR₀, -⟩ := hR'X
  have hR₀X : R₀ ∈ cubeExtensionSpace ic A₀.F.X A₀.F.π μ (fun _ => 1) := hcube.X_eq ▸ hR₀
  obtain ⟨R₀s, hR₀s, hdR₀s, -⟩ := hR₀X
  have hR'X0 : R'₀ ∈ cubeExtensionSpace (jc.comp ic) A₀.F.X A₀.F.π (Sum.elim (fun b => jc (μ b)) fun a => jU (u a))
      (Sum.elim (fun _ => 1) N) := hsq.B0.X_eq ▸ hR'₀
  obtain ⟨R₁, hR₁, hdR₁, -⟩ := hR'X0
  have hOR' : Desingularization.LogRegularModels.Dominates O R'₀ := dominates_trans hOy hd₀
  have hOc : Desingularization.LogRegularModels.Dominates (O.comap jc) R₀ := dominates_comap_of_dominates_map jc (dominates_trans hOR' hdR₀)
  have hOcc : Desingularization.LogRegularModels.Dominates ((O.comap jc).comap ic) R₀s := dominates_comap_of_dominates_map ic (dominates_trans hOc hdR₀s)
  have hOval : IsValuationSubalgebra (O.comap jc) := isValuationSubalgebra_comap jc hO
  have e₁ : R₁ = R₀s := A₀.F.var.2 R₁ hR₁ R₀s hR₀s (O.comap (jc.comp ic)) (isValuationSubalgebra_comap _ hO)
    (dominates_comap_of_dominates_map _ (dominates_trans hOR' hdR₁)) (by rw [← comap_comap]; exact hOcc)
  have hL1 : Submodule.span O (Desingularization.LogRegularModels.pullback B.space (mulIdeal (pullAlong jc Ac.space Ξ₁) (principalIdeal (jc ((∏ b, μ b) ^ n)))) y') =
      Submodule.span O (jc '' Ξ₁ R₀) * Submodule.span O {jc ((∏ b, μ b) ^ n)} := by
    show Submodule.span O (Desingularization.LogRegularModels.spanIn y' _) = _
    rw [span_spanIn_eq_span hOy.1, union_of_dominated_eq B.F.var _ hR'₀ hO hOy hd₀]
    show Submodule.span O (Desingularization.LogRegularModels.spanIn R'₀ _) = _
    rw [span_spanIn_of_le hOR'.1, span_setOfMul_eq_mul_span]
    congr 1
    · show Submodule.span O (Desingularization.LogRegularModels.spanIn R'₀ _) = _
      rw [span_spanIn_of_le hOR'.1, union_image_of_dominated_eq Ac.F.var jc Ξ₁ hR₀ hO hOR' hdR₀]
    · show Submodule.span O (Desingularization.LogRegularModels.spanIn R'₀ _) = _
      rw [span_spanIn_of_le hOR'.1]
  have hH : Submodule.span O (jc '' _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.homogeneousIdeal A₀ Ac ic μ S J R₀) =
      Submodule.span O (jc '' mulIdeal Ξ₁ (principalIdeal ((∏ b, μ b) ^ n)) R₀) :=
    span_image_eq_of_span_comap_eq jc O (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.MonomialIdeals.span_eq_of_integralClosureIdeal_eq hL (spanIn_idem _ _) (spanIn_idem _ _) (hhom R₀ hR₀) hOval hOc.1)
  have hM : Submodule.span O (jc '' mulIdeal Ξ₁ (principalIdeal ((∏ b, μ b) ^ n)) R₀) =
      Submodule.span O (jc '' Ξ₁ R₀) * Submodule.span O {jc ((∏ b, μ b) ^ n)} := by
    show Submodule.span O (jc '' Desingularization.LogRegularModels.spanIn R₀ _) = _
    rw [span_image_spanIn jc O hOc.1, image_setOfMul, span_setOfMul_eq_mul_span]
    congr 1
    show Submodule.span O (jc '' Desingularization.LogRegularModels.spanIn R₀ _) = _
    rw [span_image_spanIn jc O hOc.1, Set.image_singleton]
  have hHom : Submodule.span O (jc '' _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.homogeneousIdeal A₀ Ac ic μ S J R₀) =
      ⨆ d ∈ S, Submodule.span O {m d} * Submodule.span O {∏ b, jc (μ b) ^ d b} := by
    show Submodule.span O (jc '' Desingularization.LogRegularModels.spanIn R₀ _) = _
    rw [span_image_spanIn jc O hOc.1, Set.image_iUnion₂, Submodule.span_iUnion₂]
    refine iSup_congr fun d => iSup_congr fun hd => ?_
    rw [Set.image_image]
    have e2 : (fun g => jc (g * ∏ b, μ b ^ d b)) = (fun g => g * ∏ b, jc (μ b) ^ d b) ∘ jc := by
      funext g; simp [map_prod, map_pow]
    rw [e2, Set.image_comp, span_image_mul_right, ← hmO d hd O hOy.1]
    congr 1
    show Submodule.span O (jc '' Desingularization.LogRegularModels.spanIn R₀ _) = Submodule.span O (Desingularization.LogRegularModels.spanIn R'₀ _)
    rw [span_image_spanIn jc O hOc.1, union_image_of_dominated_eq A₀.F.var ic (J d) hR₀s hOval hOc hdR₀s, Set.image_image,
      span_spanIn_of_le hOR'.1, union_image_of_dominated_eq A₀.F.var (jc.comp ic) (J d) hR₁ hO hOR' hdR₁, e₁]
    rfl
  have hT : Submodule.span O (⋃ d ∈ S, (fun g => g * ∏ b, jc (μ b) ^ d b) '' {m d}) =
      ⨆ d ∈ S, Submodule.span O {m d} * Submodule.span O {∏ b, jc (μ b) ^ d b} := by
    rw [Submodule.span_iUnion₂]
    refine iSup_congr fun d => iSup_congr fun hd => ?_
    rw [span_image_mul_right]
  rw [hL1, ← hM, ← hH, hHom, hT]
end Desingularization.SemistableReduction.CubeTranslations.ExistsGoodModelOnProductCube

import Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.Basic
import Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.LocalizedReesModules
import Desingularization.FunctorialResolution.GoodSetups.BaseChangeBasics
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.BigradedReesAlgebra
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.BaseChange
universe u

section

open TensorProduct

noncomputable section

variable {B KB B' KB' : Type u} [CommRing B] [CommRing KB] [CommRing B'] [CommRing KB'] [Algebra B KB]
  [Algebra B B'] [Algebra B' KB'] [Algebra KB KB'] [Algebra B KB'] [IsScalarTower B KB KB'] [IsScalarTower B B' KB']
  (s : B) [IsLocalization.Away s B'] [IsLocalization.Away (algebraMap B KB s) KB']

abbrev _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizedReesData (𝔈B : Submodule B KB) (ISB : Ideal B) : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B' KB' :=
  _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.reesData (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizedReesSubmodule (B' := B') (KB' := KB') 𝔈B) (ISB.map (algebraMap B B'))

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizeCoefficients_mem (QB : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B KB) (𝔈B : Submodule B KB) (ISB : Ideal B) (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData QB 𝔈B ISB) (z : QB.bigradedAlgebra) :
    _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizeCoefficients (B := B) (KB' := KB') (z : AddMonoidAlgebra KB (ℕ × ℕ)) ∈ (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizedReesData (B' := B') (KB' := KB') 𝔈B ISB).bigradedAlgebra := by
  obtain ⟨z, hz0⟩ := z
  have hz' : z ∈ Algebra.adjoin B {f | ∃ (ν : ℕ × ℕ) (x : KB), x ∈ QB.piece ν ∧ f = _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial ν x} := hz0
  induction hz' using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨ν, x, hx, rfl⟩ := hy
    change _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizeCoefficients (AddMonoidAlgebra.single ν x) ∈ _
    rw [_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizeCoefficients_single]
    refine _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData.bigradedMonomial_mem _ ?_
    rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mem_piece_iff (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.reesData_isNormalized _ _)]
    exact _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.isIntegralOverSubmodule_algebraMap (fun i => _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.algebraMap_mem_pow (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.algebraMap_mem_reesDegreeSubmodule 𝔈B ISB ν) i) ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mem_piece_iff hQ ν x).1 hx)
  | algebraMap b =>
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply B B' (AddMonoidAlgebra KB' (ℕ × ℕ))]
    exact Subalgebra.algebraMap_mem _ _
  | add y z hy hz ihy ihz => rw [map_add]; exact Subalgebra.add_mem _ (ihy hy) (ihz hz)
  | mul y z hy hz ihy ihz => rw [map_mul]; exact Subalgebra.mul_mem _ (ihy hy) (ihz hz)

include s in
theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.tensorReesMap_range (QB : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B KB) (𝔈B : Submodule B KB) (ISB : Ideal B) (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData QB 𝔈B ISB) :
    (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.tensorReesMap (B' := B') (KB' := KB') QB).range = (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizedReesData (B' := B') (KB' := KB') 𝔈B ISB).bigradedAlgebra := by
  apply le_antisymm
  · rintro _ ⟨t, rfl⟩
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Subalgebra.zero_mem _
    | tmul b z =>
      show _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.tensorReesMap (B' := B') (KB' := KB') QB (b ⊗ₜ z) ∈ _
      rw [_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.tensorReesMap_tmul]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizeCoefficients_mem QB 𝔈B ISB hQ z)
    | add x y hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨ν, x', hx', rfl⟩
    rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mem_piece_iff (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.reesData_isNormalized _ _)] at hx'
    obtain ⟨n, x, hx, e⟩ := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.exists_pow_mul_eq_of_isIntegralOverSubmodule s (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.reesDegreeSubmodule_pow_le s 𝔈B ISB ν) hx'
    have hxM : x ∈ QB.piece ν := (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mem_piece_iff hQ ν x).2 hx
    refine ⟨(IsLocalization.Away.invSelf (S := B') s ^ n) ⊗ₜ[B] QB.generator hxM, ?_⟩
    show _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.tensorReesMap (B' := B') (KB' := KB') QB _ = _
    have h1 : algebraMap B' KB' (IsLocalization.Away.invSelf (S := B') s) * algebraMap B KB' s = 1 := by
      rw [← _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.algebraMap_away_algebraMap (B := B) (B' := B') (KB' := KB'), ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
    rw [_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.tensorReesMap_tmul_reesElement, ← e, map_pow, ← mul_assoc, ← mul_pow, h1, one_pow, one_mul]
    rfl

include s in
theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.isBaseChange_away (QB : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B KB) (𝔈B : Submodule B KB) (ISB : Ideal B) (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData QB 𝔈B ISB) :
    _root_.Desingularization.FunctorialResolution.GoodSetups.IsBaseChangeData (algebraMap KB KB') QB (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizedReesData (B' := B') (KB' := KB') 𝔈B ISB) := by
  refine ⟨RingHom.ext fun b => ?_, by rw [hQ.1]; rfl, ?_⟩
  · simp only [RingHom.coe_comp, Function.comp_apply, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.algebraMap_algebraMap_away]
  · refine ⟨(AlgEquiv.ofInjective _ (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.tensorReesMap_injective s QB)).trans (Subalgebra.equivOfEq _ _ (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.tensorReesMap_range s QB 𝔈B ISB hQ)),
      fun ν x hx b => ?_⟩
    exact _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.tensorReesMap_tmul_reesElement QB hx b

omit [IsLocalization.Away s B'] [IsLocalization.Away (algebraMap B KB s) KB'] in
theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.span_image_fg (N : Submodule B KB) (hN : N.FG) :
    (Submodule.span B' (algebraMap KB KB' '' (N : Set KB))).FG := by
  classical
  obtain ⟨G, hG⟩ := hN
  refine ⟨G.image (algebraMap KB KB'), le_antisymm ?_ ?_⟩
  · rw [Finset.coe_image]
    exact Submodule.span_mono (Set.image_mono (by rw [← hG]; exact Submodule.subset_span))
  · rw [Finset.coe_image, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rw [← hG] at hx
    induction hx using Submodule.span_induction with
    | mem g hg => exact Submodule.subset_span ⟨g, hg, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha =>
      rw [Algebra.smul_def, map_mul, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.algebraMap_algebraMap_away, ← _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.algebraMap_away_algebraMap (B' := B'), ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ ha

include s in
theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.reesDatum_localizedReesData [IsArtinianRing KB'] [IsReduced KB'] (QB : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B KB) (𝔈B : Submodule B KB) (ISB : Ideal B)
    (hR : _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum QB 𝔈B ISB) :
    _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizedReesData (B' := B') (KB' := KB') 𝔈B ISB) (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizedReesSubmodule 𝔈B) (ISB.map (algebraMap B B')) := by
  obtain ⟨-, -, hQ, hFG, ⟨u, hu, huu⟩, ⟨g, hg, hgu⟩, hSS, hM, hrat⟩ := hR
  have hbc := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.isBaseChange_away (B' := B') (KB' := KB') s QB 𝔈B ISB hQ
  have hB := _root_.Desingularization.FunctorialResolution.GoodSetups.isBaseChange_properties B KB B' KB' _ QB _ hbc
  refine ⟨inferInstance, inferInstance, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.reesData_isNormalized _ _, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.span_image_fg _ hFG,
    ⟨_, Submodule.subset_span ⟨u, hu, rfl⟩, huu.map _⟩, ⟨algebraMap B B' g, Ideal.mem_map_of_mem _ hg, ?_⟩,
    hB.2.2.1 hSS, fun ν => ?_, fun y' => ?_⟩
  · rw [_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.algebraMap_away_algebraMap, ← _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.algebraMap_algebraMap_away (KB := KB)]; exact hgu.map _
  · rw [hB.2.1 ν]; exact _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.span_image_fg _ (hM ν)
  · obtain ⟨m, y, hy⟩ := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.exists_pow_mul_eq_algebraMap (KB := KB) s y'
    obtain ⟨n, x₁, x₂, h₁, h₂, hu₂, he⟩ := hrat y
    have hp : ∀ x ∈ 𝔈B ^ n, algebraMap KB KB' x ∈ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizedReesSubmodule (B' := B') 𝔈B ^ n :=
      _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.algebraMap_mem_pow (fun x hx => Submodule.subset_span (Set.mem_image_of_mem _ hx)) n
    refine ⟨n, IsLocalization.Away.invSelf (S := B') s ^ m • algebraMap KB KB' x₁, algebraMap KB KB' x₂,
      Submodule.smul_mem _ _ (hp x₁ h₁), hp x₂ h₂, hu₂.map _, ?_⟩
    have hy' : algebraMap KB KB' x₁ = algebraMap B KB' s ^ m * y' * algebraMap KB KB' x₂ := by
      rw [← he, map_mul, ← hy]
    have h1 : algebraMap B' KB' (IsLocalization.Away.invSelf s) * algebraMap B KB' s = 1 := by
      rw [← _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.algebraMap_away_algebraMap (B := B) (B' := B') (KB' := KB'), ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
    rw [Algebra.smul_def, hy', map_pow, ← mul_assoc, ← mul_assoc, ← mul_pow, h1, one_pow, one_mul]

end

end

end Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.BaseChange

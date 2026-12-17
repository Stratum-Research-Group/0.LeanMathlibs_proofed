import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelLifting.LocalSncPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelSpace
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ExtensionFields.ListProductPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.PrincipalPullback
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.BlowupFoundationsOfFrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Set
open scoped Pointwise
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness
universe u

namespace SeenLocusInterior
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K]

theorem subset_interior_setOf_seen_prod {F : EquivariantBoundaryVariety k K 0} (h : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms F) [FaithfulSMul k K] (hM : ModelProperties k) (s : StableModel F)
    (C : Set (NormSphere F)) (h1 : C ⊆ @interior _ (NormSphere.topology F) {w | IsMonomiallyBoundedAt s unitIdeal w}) :
    ∀ L : List (IdealSheaf k K), (∀ x ∈ L, F.IsAdmissibleIdeal F.X x) → (∀ x ∈ L, C ⊆ @interior _ (NormSphere.topology F) {w | IsMonomiallyBoundedAt s x w}) →
      C ⊆ @interior _ (NormSphere.topology F) {w | IsMonomiallyBoundedAt s (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.IdealListProducts.listProd L) w}
  | [], _, _ => h1
  | x :: l, hq, hC => by
    let _ := NormSphere.topology F
    have hx := hq x List.mem_cons_self
    have hl : ∀ y ∈ l, F.IsAdmissibleIdeal F.X y := fun y hy => hq y (List.mem_cons_of_mem _ hy)
    have e : {w | IsMonomiallyBoundedAt s (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.IdealListProducts.listProd (x :: l)) w} =
        {w | IsMonomiallyBoundedAt s x w} ∩ {w | IsMonomiallyBoundedAt s (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.IdealListProducts.listProd l) w} := by
      ext w
      exact h.2.2.2.2.2.1 s x (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.IdealListProducts.listProd l) w hx (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.IdealListProducts.isAdmissibleIdeal_listProd hM l hl)
    rw [e, interior_inter]
    exact subset_inter (hC x List.mem_cons_self)
      (subset_interior_setOf_seen_prod h hM s C h1 l hl (fun y hy => hC y (List.mem_cons_of_mem _ hy)))

end SeenLocusInterior

section
variable {k : Type u} [CommRing k] [IsLocalRing k] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : k →+* κ} {e m : ℕ} {s : Fin e → k} {t : Fin m → k} {φ : k →+* k}

theorem stableModelStep_of_localStepOnAllFrames (hSL : UniformLocalSncPrincipalization k p κ red s t φ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ExistsSncBaseNearCompact k p κ red s t φ := by
  intro hB K _ _ _ F h hP hM hFX s n a C _ hC1 hCa
  let _ := NormSphere.topology F.toEquivariantBoundaryVariety
  set L : List (IdealSheaf k K) := List.ofFn (fun l => (a l).J) with hLdef
  have hLq : ∀ x ∈ L, F.IsAdmissibleIdeal F.X x := by
    intro x hx
    obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hx
    exact (a l).hJ
  have hJq := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.IdealListProducts.isAdmissibleIdeal_listProd hM L hLq
  obtain ⟨s', V, hVv, hVo, hVR, hVw⟩ := hSL hB K F hFX h s (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.IdealListProducts.listProd L) hJq
  have hC1' : C ⊆ interior {w | IsMonomiallyBoundedAt s unitIdeal w} := hC1
  have hCL : ∀ x ∈ L, C ⊆ interior {w | IsMonomiallyBoundedAt s x w} := by
    intro x hx
    obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hx
    exact hCa l
  have hCJ := SeenLocusInterior.subset_interior_setOf_seen_prod h hM s C hC1' L hLq hCL
  have hW : F.toEquivariantBoundaryVariety.IsBlowupModel (normalizedBlowup F.X s'.1) := ⟨s'.1, s'.2, rfl⟩
  refine ⟨s', V, hVv, hVo, fun R hR => ⟨(hVR R hR).1, (hVR R hR).2.2, fun l => ?_⟩, ?_, ?_⟩
  · have hRn : R ∈ normalizedBlowup F.X s'.1 := hVo.1 hR
    obtain ⟨R0, h0, hd⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.exists_dominates_mem_space_of_isBlowupModel hM hW hRn
    obtain ⟨A, -, hRA, -⟩ := exists_isNormalAffineChart_of_mem hVv hR
    have hloc : IsLocalSubalgebra R := ((chartAxioms_of_frobeniusLiftBase hB).spec_iff.mp hRA).1
    obtain ⟨g, hg⟩ := (hVR R hR).2.1
    have hg0 := (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.mem_and_ne_zero_of_pullback_eq_spanIn_singleton F.var hJq.1 h0 hd hg).2
    exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.IdealListProducts.isPrincipalAt_pullback_of_listProd hloc
      (fun x y => ((idealSheafProperties_of_frobeniusLiftBase hB).pull_ops F.var hloc ⟨R0, h0, hd⟩).1) L ⟨g, hg0, hg⟩ (a l).J
      (List.mem_ofFn.2 ⟨l, rfl⟩)
  · refine hCJ.trans (interior_mono ?_)
    intro w hw
    obtain ⟨⟨R, hRV, hc⟩, -, -⟩ := hVw w hw
    exact ⟨w.2.1.1, w.2.1.2.1, R, hRV, hc⟩
  · intro w hw
    have hJw := hCJ hw
    refine ⟨interior_mono ?_ hJw, interior_mono ?_ hJw⟩
    · intro w' hw'
      exact (hVw w' hw').2.1
    · intro w' hw'
      exact (hVw w' hw').2.2

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization

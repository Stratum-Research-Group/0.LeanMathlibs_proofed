import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GermBaseDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StableModelGoodNearStructure
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StructureOfStrictNormalCrossings
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.PrincipalPullbackOfProduct
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.PrincipalFamily
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.Patching Desingularization.Patching Desingularization.Patching.UniformizationData Desingularization.LogResolution.ExistenceOfResolution.FamilyPrincipalization Set
universe u

namespace IdealProducts

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem mem_grading_piece_zero (F : EquivariantBoundaryVariety Λ K 0) (x : K) : x ∈ F.G.pc 0 := by
  have e : (⨆ l, F.G.pc l) = F.G.pc 0 :=
    le_antisymm (iSup_le fun l => by rw [Subsingleton.elim l 0]) (le_iSup _ 0)
  obtain ⟨a, ha, b, hb, -, rfl⟩ := F.G.frac x
  rw [e] at ha hb
  have hm := F.G.mul 0 (-0) a b⁻¹ ha (F.G.inv 0 b hb)
  rw [Subsingleton.elim (0 + -0 : Fin 0 → ℤ) 0] at hm
  rwa [div_eq_mul_inv]

theorem isAdmissibleIdeal_of_isCosupportedIn (F : EquivariantBoundaryVariety Λ K 0) {J : IdealSheaf Λ K} (hJ : IsCoherentIdeal F.X J) (hc : IsCosupportedIn F.X J F.π) :
    F.IsAdmissibleIdeal F.X J := by
  refine ⟨hJ, fun A hA _ hAX => ?_, fun R hR => ?_⟩
  · obtain ⟨S, -, hSA, -, hS⟩ := hJ A hA hAX
    exact ⟨S, hSA, fun f _ => ⟨0, mem_grading_piece_zero F f⟩, hS⟩
  · rw [StrictNormalCrossingsStructure.pullback_space_eq F F.idl hR]; exact hc R hR

theorem eq_of_idealNorm_eq {F : EquivariantBoundaryVariety Λ K 0} (h : NormSphereGermAxioms F) {w w' : NormSphere F}
    (H : ∀ J, IsCoherentIdeal F.X J → IsCosupportedIn F.X J F.π → idealNorm F.X J w.1 = idealNorm F.X J w'.1) : w = w' := by
  letI : TopologicalSpace (NormSphere F) := NormSphere.topology F
  haveI : T2Space (NormSphere F) := h.2.1
  have e1 : ∀ x : NormSphere F, @nhds (NormSphere F) (NormSphere.topology F) x = Filter.comap (fun y : NormSphere F => (y.1 : LocalSeminorm Λ K)) (@nhds (LocalSeminorm Λ K) F.topology x.1) :=
    fun x => @nhds_induced _ _ F.topology _ _
  have e2 : ∀ x : LocalSeminorm Λ K, @nhds (LocalSeminorm Λ K) F.topology x =
      ⨅ J : {J : IdealSheaf Λ K // IsCoherentIdeal F.X J ∧ IsCosupportedIn F.X J F.π}, Filter.comap (idealNorm F.X J.1) (nhds (idealNorm F.X J.1 x)) :=
    fun x => by unfold EquivariantBoundaryVariety.topology; rw [nhds_iInf]; exact iInf_congr fun J => nhds_induced _ _
  apply Inseparable.eq
  show @nhds (NormSphere F) (NormSphere.topology F) w = @nhds (NormSphere F) (NormSphere.topology F) w'
  rw [e1, e1, e2, e2]
  congr 1
  exact iInf_congr fun J => by rw [H J.1 J.2.1 J.2.2]

variable (F : EquivariantBoundaryVariety Λ K 0) (h : NormSphereGermAxioms F) (hP : ValuativePointProperties Λ) (hM : ModelProperties Λ)

include h hM in
theorem eq_of_logNorm_eq (w x : NormSphere F) (hx : ∀ J : RationalIdeal F, logNorm J x = logNorm J w) : x = w := by
  refine (eq_of_idealNorm_eq h fun J hJ hc => ?_).symm
  have hQ := isAdmissibleIdeal_of_isCosupportedIn F hJ hc
  have e := hx ⟨J, 1, hQ, le_rfl⟩
  simp only [logNorm, Nat.cast_one, div_one] at e
  exact (Real.log_injOn_pos (LevelModels.idealNorm_pos_of_isAdmissibleIdeal hM hQ x) (LevelModels.idealNorm_pos_of_isAdmissibleIdeal hM hQ w) e).symm

theorem hasLocalCharts_germOfNormSphere (hPF : PrincipalFamilyWithoutLeaves (germOfNormSphere F h hP hM) 0) (hN : HasStructureNearEveryPoint F) : (germOfNormSphere F h hP hM).HasLocalCharts := by
  intro w J
  let w0 : NormSphere F := w
  obtain ⟨s, U, hU, hwU, hUs⟩ := EmptyNormSphere.stableModelGoodNearStructure F w0 (hN w0.1 w0.2)
  have hsub := @interior_maximal (NormSphere F) (NormSphere.topology F) {x | IsMonomiallyBoundedAt s (fun R => (R : Set K)) x} U (fun x hx => hUs x hx) hU
  have hw : w0 ∈ @interior (NormSphere F) (NormSphere.topology F) {x | IsMonomiallyBoundedAt s (fun R => (R : Set K)) x} := hsub hwU
  refine TorsorLogResolution.exists_subset_seenLocus_of_principalFamilyWithoutLeaves hPF (Desingularization.Patching.UniformizationData.SeenByAllFunctions.isSaturated_levelClass w) (s := (s : (germOfNormSphere F h hP hM).Str 0)) ?_ J
  intro x hx
  have e : x = w := eq_of_logNorm_eq F h hM w x hx
  rw [e]
  exact hw

end

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

def idealProd : (l : ℕ) → (Fin l → IdealSheaf Λ K) → IdealSheaf Λ K
  | 0, _ => unitIdeal
  | l+1, I => idealMul (I 0) (idealProd l (Fin.tail I))

theorem exists_ne_zero_mem_of_isCoherentIdeal {F : EquivariantBoundaryVariety Λ K 0} {J : IdealSheaf Λ K} (hJ : IsCoherentIdeal F.X J) {R : Subalgebra Λ K} (hR : R ∈ F.X) :
    ∃ f ∈ J R, f ≠ 0 := by
  obtain ⟨A, hA, hRA, hAX⟩ := LiftedSeminorms.exists_isNormalAffineChart_of_mem F.var hR
  obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hS⟩ := hJ A hA hAX
  exact ⟨f, by rw [hS R hRA]; exact Submodule.subset_span hfS, hf0⟩

theorem exists_ne_zero_mem_idealProd (F : EquivariantBoundaryVariety Λ K 0) : ∀ (l : ℕ) (I : Fin l → IdealSheaf Λ K), (∀ i, IsCoherentIdeal F.X (I i)) →
    ∀ {R : Subalgebra Λ K}, R ∈ F.X → ∃ f ∈ idealProd l I R, f ≠ 0
  | 0, _, _, R, _ => ⟨1, R.one_mem, one_ne_zero⟩
  | l+1, I, hI, R, hR => by
    obtain ⟨a, ha, ha0⟩ := exists_ne_zero_mem_of_isCoherentIdeal (hI 0) hR
    obtain ⟨b, hb, hb0⟩ := exists_ne_zero_mem_idealProd F l (Fin.tail I) (fun j => hI j.succ) hR
    exact ⟨a * b, Submodule.subset_span ⟨a, ha, b, hb, rfl⟩, mul_ne_zero ha0 hb0⟩

theorem isAdmissibleIdeal_idealProd (F : EquivariantBoundaryVariety Λ K 0) (hM : ModelProperties Λ) : ∀ (l : ℕ) (I : Fin l → IdealSheaf Λ K),
    (∀ i, F.IsAdmissibleIdeal F.X (I i)) → F.IsAdmissibleIdeal F.X (idealProd l I)
  | 0, _, _ => LevelModels.isAdmissibleIdeal_unitIdeal hM
  | l+1, I, hI => (LevelModels.isAdmissibleIdeal_mul_add_pow hM (hI 0) (isAdmissibleIdeal_idealProd F hM l (Fin.tail I) fun j => hI j.succ)).1

end

end IdealProducts
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

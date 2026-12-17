import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.AmbientVariety
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

namespace AmbientProjectiveLift
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ExistsClosedEmbeddingIntoAmbient Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.AmbientProjectiveLift

variable {Λ : Type u} [CommRing Λ] [IsDomain Λ] [IsRegularLocalRing Λ] {N : ℕ} {K : Type u} [Field K]
  [Algebra Λ K] [FaithfulSMul Λ K] {s : Fin (N + 1) → K} (F : EquivariantBoundaryVariety Λ K 0)

theorem boundaryIdeal_subset {R : Subalgebra Λ K} (hR : R ∈ F.X) : F.π R ⊆ R := by
  have hB := chartAxioms_of_isNoetherianRing Λ
  have hV := varietyProperties_of_gradingProperties (k := Λ) hB (gradingProperties_of_chartAxioms (k := Λ) hB)
  obtain ⟨A, hA, hRA, hAX⟩ := hV.pt F.var hR
  obtain ⟨S, -, hSA, -, hgen⟩ := F.idl A hA hAX
  rw [hgen R hRA]
  have hAR : A ≤ R := ((hB.spec_iff).1 hRA).2.1
  intro x hx
  refine Submodule.span_induction (p := fun y _ => y ∈ R) (fun y hy => hAR (hSA hy)) R.zero_mem
    (fun _ _ _ _ h1 h2 => R.add_mem h1 h2) (fun r y _ hy => ?_) hx
  rw [Algebra.smul_def]
  exact R.mul_mem r.2 hy

noncomputable def closedEmbedding (hs : ∀ a, s a ≠ 0) (hXo : IsOpenSubspace F.X (projectiveClosure (k := Λ) s)) :
    ClosedEmbedding F (ambientVariety F hs hXo) where
  η := localizationAtKernel s
  mem := localizationAtKernel_mem_projectiveLiftSpace F hs hXo
  ρ := residueAlgHom s
  surj z := by obtain ⟨x, hx, rfl⟩ := exists_mem_localizationAtKernel_residue_eq F hs hXo z; exact ⟨⟨x, hx⟩, rfl⟩
  ker x := by
    rw [residueAlgHom_apply]
    exact ⟨fun h hU => (residue_ne_zero_iff s x.2).2 hU h, fun h => by_contra fun h' => h ((residue_ne_zero_iff s x.2).1 h')⟩
  pts R := by
    constructor
    · intro hR
      have h := hXo.1 hR
      simp only [projectiveClosure, Set.mem_iUnion] at h
      obtain ⟨c, hc⟩ := h
      obtain ⟨RY, hRY, hRYη, hRYe⟩ := exists_mem_spec_residueImage_eq s (chartAxioms_of_isNoetherianRing Λ) (mapsOntoByResidue_projectiveChart hs c) hc
      exact ⟨RY, (show RY ∈ projectiveLiftSpace s F.X from ⟨spec_projectiveChart_subset _ c hRY, fun _ => hRYe ▸ hR⟩), hRYη, hRYe.symm⟩
    · rintro ⟨RY, hRY, h, rfl⟩
      have hRY' : RY ∈ projectiveLiftSpace s F.X := hRY
      exact hRY'.2 h
  π_eq RY hRY h := by
    have hRY' : RY ∈ projectiveLiftSpace s F.X := hRY
    ext z
    constructor
    · intro hz
      have hzR := boundaryIdeal_subset F (hRY'.2 h) hz
      obtain ⟨x, hx, hxη, rfl⟩ := (mem_residueImage s).1 hzR
      refine ⟨⟨x, hxη⟩, ?_, rfl⟩
      show x ∈ liftedBoundaryIdeal s F.π RY
      rw [liftedBoundaryIdeal_of_le s h]; exact ⟨hx, hxη, hz⟩
    · rintro ⟨x, hx, rfl⟩
      change (x : PolynomialFractionField Λ N) ∈ liftedBoundaryIdeal s F.π RY at hx
      rw [liftedBoundaryIdeal_of_le s h] at hx
      exact hx.2.2
  π_pre RY hRY h x hx := by
    show (x : PolynomialFractionField Λ N) ∈ liftedBoundaryIdeal s F.π RY ↔ residue s (x : PolynomialFractionField Λ N) ∈ F.π (residueImage s RY)
    rw [liftedBoundaryIdeal_of_le s h]
    exact ⟨fun h' => h'.2.2, fun h' => ⟨hx, x.2, h'⟩⟩
  off RY hRY h := by
    show (1 : PolynomialFractionField Λ N) ∈ liftedBoundaryIdeal s F.π RY
    rw [liftedBoundaryIdeal_of_not_le s h]; exact RY.one_mem

end AmbientProjectiveLift

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift

import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DescendedNormEqIdealNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsIdealOfLocalRootsOfMaxNorm
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K Kh : Type u} [CommRing Λ] [Field K] [Field Kh] [Algebra Λ K] [Algebra Λ Kh] [Algebra K Kh]
  [IsScalarTower Λ K Kh] [FaithfulSMul Λ K] [FaithfulSMul Λ Kh] [Algebra Λ (WittVector p O)]

theorem homogeneous_component_mem_idealIntegralClosure (hB : ChartAxioms Λ) (hVar : VarietyProperties Λ) (hGr : GradingProperties Λ) (hIclInv : IntegralClosureInvariant Λ) {jj jj' : ℕ}
    (F : EquivariantBoundaryVariety Λ K jj) (Fh : EquivariantBoundaryVariety Λ Kh jj') (O' : PointSpace Λ K) (J : IdealSheaf Λ Kh) (hJ : IsCoherentIdeal (preimageSpace Fh.X O') J)
    (hJinv : Fh.G.IsHomogeneousIdeal (preimageSpace Fh.X O') J) (φ : (Fin jj → ℤ) →+ (Fin jj' → ℤ)) (hφ : Function.Injective φ)
    (hlink : ∀ (l : Fin jj → ℤ) (x : K), x ∈ F.G.pc l → algebraMap K Kh x ∈ Fh.G.pc (φ l))
    {A : Subalgebra Λ K} (hA : IsNormalAffineChart A) (hAinv : F.G.IsHomogeneous A) (hAO : spec A ⊆ O') {x : K}
    (s : Finset (Fin jj → ℤ)) (c : (Fin jj → ℤ) → K) (hc : ∀ l, c l ∈ F.G.pc l ∧ c l ∈ A)
    (hx : x = ∑ l ∈ s, c l)
    (hcond : ∀ R' ∈ Fh.X, mapToExtensionField (K' := Kh) A ≤ R' → algebraMap K Kh x ∈ idealIntegralClosure R' (J R')) :
    ∀ l ∈ s, ∀ R' ∈ Fh.X, mapToExtensionField (K' := Kh) A ≤ R' → algebraMap K Kh (c l) ∈ idealIntegralClosure R' (J R') := by
  classical
  intro l hl R' hR'X hup
  have hupInv : Fh.G.IsHomogeneous (mapToExtensionField (K' := Kh) A) := by
    intro y hy
    rw [Subalgebra.mem_toSubmodule] at hy
    obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.mp hy
    obtain ⟨s', c', hc', hac⟩ := hGr.decomp hAinv ha
    rw [hac, map_sum]
    apply Submodule.sum_mem
    intro l' _
    apply Submodule.mem_iSup_of_mem (φ l')
    refine Submodule.mem_inf.mpr ⟨hlink l' _ (hc' l').1, ?_⟩
    rw [Subalgebra.mem_toSubmodule]
    exact Subalgebra.mem_map.mpr ⟨c' l', (hc' l').2, rfl⟩
  obtain ⟨-, hUinv⟩ := hVar.above Fh.var (hA.1.map (IsScalarTower.toAlgHom Λ K Kh))
  obtain ⟨A'', hA''c, hA''inv, hR'A'', hA''U⟩ := hUinv Fh.G Fh.inv hupInv R' ⟨hR'X, hup⟩
  have hA''pre : spec A'' ⊆ preimageSpace Fh.X O' := by
    intro R hR
    obtain ⟨-, -, -, h⟩ := exists_dominates_and_mem_preimageSpace hB hVar Fh.var hAO (hA''U hR).1 (hA''U hR).2
    exact h
  obtain ⟨S'', hS''A, hS''hom, hS''⟩ := hIclInv hJ hJinv A'' hA''c hA''inv hA''pre
  have hxspan : algebraMap K Kh x ∈ spanIn A'' S'' := by
    rw [hB.span_local]
    intro R hR
    rw [← hS'' R hR]
    exact hcond R (hA''U hR).1 (hA''U hR).2
  set c' : (Fin jj' → ℤ) → Kh := fun m => ∑ l' ∈ s.filter (fun l' => φ l' = m), algebraMap K Kh (c l')
    with hc'def
  have hc'pc : ∀ m, c' m ∈ Fh.G.pc m := by
    intro m
    apply Submodule.sum_mem
    intro l' hl'
    have := (Finset.mem_filter.mp hl').2
    rw [← this]; exact hlink l' _ (hc l').1
  have hsum : ∑ m ∈ s.image φ, c' m = algebraMap K Kh x := by
    rw [hx, map_sum]
    exact Finset.sum_fiberwise_of_maps_to (fun l' hl' => Finset.mem_image_of_mem φ hl') _
  have hcomp := hGr.comp (s.image φ) c' hA''inv hS''hom hc'pc (by rw [hsum]; exact hxspan)
  have hfil : s.filter (fun l' => φ l' = φ l) = {l} := by
    ext l'
    simp only [Finset.mem_filter, Finset.mem_singleton, hφ.eq_iff]
    constructor
    · rintro ⟨-, rfl⟩; rfl
    · rintro rfl; exact ⟨hl, rfl⟩
  have hcl : c' (φ l) = algebraMap K Kh (c l) := by
    rw [hc'def]; simp only; rw [hfil, Finset.sum_singleton]
  have := hcomp (φ l) (Finset.mem_image_of_mem φ hl)
  rw [hcl] at this
  show algebraMap K Kh (c l) ∈ integralClosureIdeal J R'
  rw [hS'' R' hR'A'']
  exact (hB.span_local.mp this) R' hR'A''

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct

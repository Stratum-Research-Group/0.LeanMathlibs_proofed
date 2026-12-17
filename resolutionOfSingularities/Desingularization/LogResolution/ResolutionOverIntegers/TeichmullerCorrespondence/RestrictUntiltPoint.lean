import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.LocalMaxForm
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K Kh : Type u} [CommRing Λ] [Field K] [Field Kh] [Algebra Λ K] [Algebra Λ Kh] [Algebra K Kh]
  [IsScalarTower Λ K Kh] [FaithfulSMul Λ K] [FaithfulSMul Λ Kh] [Algebra Λ (WittVector p O)]

noncomputable def comapBaseInclusion (R' : Subalgebra Λ Kh) : comapBase (K := K) R' →ₐ[Λ] R' :=
  AlgHom.codRestrict ((IsScalarTower.toAlgHom Λ K Kh).comp (comapBase (K := K) R').val) R' (fun x => x.2)

theorem comapBaseInclusion_coe (R' : Subalgebra Λ Kh) (x : comapBase (K := K) R') :
    ((comapBaseInclusion R' x : R') : Kh) = algebraMap K Kh x := rfl

theorem isUnitIn_comapBase_iff {R' : Subalgebra Λ Kh} {x : K} (hx : x ∈ comapBase (K := K) R') :
    IsUnitIn R' (algebraMap K Kh x) ↔ IsUnitIn (comapBase (K := K) R') x := by
  constructor
  · rintro ⟨-, h0, hi⟩
    refine ⟨hx, fun h => h0 (by rw [h, map_zero]), ?_⟩
    rw [mem_comapBase, map_inv₀]
    exact hi
  · rintro ⟨-, h0, hi⟩
    refine ⟨hx, fun h => h0 ((map_eq_zero_iff _ (algebraMap K Kh).injective).mp h), ?_⟩
    have h := hi
    rw [mem_comapBase, map_inv₀] at h
    exact h

def withResidueChar {jj' : ℕ} (Fh : EquivariantBoundaryVariety Λ Kh jj') (q : ℕ) (hq : q.Prime) (hnu : ¬ IsUnit (q : Λ))
    (hqπ : ∀ R ∈ Fh.X, (q : Kh) ∈ Fh.π R) : EquivariantBoundaryVariety Λ Kh jj' :=
  { Fh with p := q, p_prime := hq, p_nonunit := hnu, pπ := hqπ }

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct

import Desingularization.FunctorialResolution.JetTubes.CharacterGradings.DiagonalRepresentations
import Desingularization.FunctorialResolution.JetTubes.JetSetup.FormalPoints
import Desingularization.FunctorialResolution.JetTubes.TorusCoaction.LaurentEvaluation
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

noncomputable section

namespace Desingularization.FunctorialResolution.JetTubes.TorusCoaction

open AddMonoidAlgebra Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.JetTubes.CharacterGradings

section

variable {R : Type*} [CommRing R] {M : Type*} [AddCommMonoid M]

def coefficientIdeal (I : Ideal R) : Ideal (AddMonoidAlgebra R M) where
  carrier := {F | ∀ m, F.coeff m ∈ I}
  add_mem' := fun {a b} ha hb m => by rw [coeff_add, Finsupp.add_apply]; exact add_mem (ha m) (hb m)
  zero_mem' := fun m => by simp
  smul_mem' := fun c F hF m => by
    classical
    rw [smul_eq_mul, coeff_mul]
    simp only [Finsupp.sum]
    exact sum_mem fun m₁ _ => sum_mem fun m₂ _ => by
      split_ifs
      · exact I.mul_mem_left _ (hF m₂)
      · exact I.zero_mem

end

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m) (hρ : IsRepresentation S.ρ)

def coordWeight (i : Fin S.L) : CharacterLattice S.jetData.rank :=
  Classical.choose (eq_single_of_isGroupLike (diagonalEntry S.ρ i (latticeGenerator (k := k))) (comul_diagonalEntry_generator S.ρ hρ i) (counit_diagonalEntry_generator S.ρ hρ i))

theorem coordWeight_spec (i : Fin S.L) : diagonalEntry S.ρ i (latticeGenerator (k := k)) = single (coordWeight S hρ i) 1 := by
  exact Classical.choose_spec (eq_single_of_isGroupLike (diagonalEntry S.ρ i (latticeGenerator (k := k)))
    (comul_diagonalEntry_generator S.ρ hρ i) (counit_diagonalEntry_generator S.ρ hρ i))

include hρ in
theorem rep_torus_eq_diagonal {D : Type u} [CommRing D] [Algebra k D] (s : Fin (S.jetData.rank + 2) → Dˣ) :
    representationEval S.ρ (diagonalUnits s) (s (Fin.natAdd S.jetData.rank 0)) (s (Fin.natAdd S.jetData.rank 1)) = Matrix.diagonal fun i => diagonalEntry S.ρ i s := by
  obtain ⟨-, -, hdiag⟩ := hρ D
  have hd : (diagonalUnits s : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) D).IsDiag := by
    rw [diagonalUnits_val]
    exact Matrix.isDiag_diagonal _
  exact (hdiag _ _ _ hd).diagonal_diag.symm

theorem diagonal_entry_eq_prod_pow_coordWeight {D : Type u} [CommRing D] [Algebra k D] (s : Fin (S.jetData.rank + 2) → Dˣ) (i : Fin S.L) :
    diagonalEntry S.ρ i s = ((∏ a, s a ^ coordWeight S hρ i a : Dˣ) : D) := by
  let χ : AddMonoidAlgebra k (CharacterLattice S.jetData.rank) →ₐ[k] D :=
    AddMonoidAlgebra.lift k D (CharacterLattice S.jetData.rank) (monomialUnits s)
  have hχ : ∀ w : CharacterLattice S.jetData.rank, χ (single w 1) = ((∏ a, s a ^ w a : Dˣ) : D) := by
    intro w
    simp [χ, monomialUnits]
  have hs : (fun a => Units.map (χ : AddMonoidAlgebra k (CharacterLattice S.jetData.rank) →* D)
      (latticeGenerator (k := k) a)) = s := by
    funext a
    ext
    simp only [Units.coe_map, MonoidHom.coe_coe]
    rw [show ((latticeGenerator (k := k) a : (AddMonoidAlgebra k (CharacterLattice S.jetData.rank))ˣ) :
        AddMonoidAlgebra k (CharacterLattice S.jetData.rank)) = single (Pi.single a 1) 1 from rfl, hχ]
    congr 1
    rw [Finset.prod_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
    simp
  have h := diagonalEntry_map S.ρ i χ (latticeGenerator (k := k))
  rw [hs, coordWeight_spec S hρ i, hχ] at h
  exact h.symm

def coactionBasePoly : MvPolynomial (Fin S.L) k →ₐ[k] AddMonoidAlgebra (MvPolynomial (Fin S.L) k) (CharacterLattice S.jetData.rank) :=
  MvPolynomial.aeval fun i => single (coordWeight S hρ i) (MvPolynomial.X i)

theorem coactionBasePoly_mem_coefficientIdeal (p : MvPolynomial (Fin S.L) k) (hp : p ∈ S.quotientIdealI) : coactionBasePoly S hρ p ∈ coefficientIdeal S.quotientIdealI := by
  classical
  have key := (S.quotientStable (AddMonoidAlgebra k (CharacterLattice S.jetData.rank)) (diagonalUnits (latticeGenerator (k := k)))
    (latticeGenerator (k := k) (Fin.natAdd S.jetData.rank 0))
    (latticeGenerator (k := k) (Fin.natAdd S.jetData.rank 1))).1 p hp
  rw [rep_torus_eq_diagonal S hρ] at key
  simp only [coordWeight_spec S hρ] at key
  have hsub : (fun i => ∑ x, MvPolynomial.C (Matrix.diagonal (fun i => (single (coordWeight S hρ i) 1 : AddMonoidAlgebra k (CharacterLattice S.jetData.rank))) i x) *
      (MvPolynomial.X x : MvPolynomial (Fin S.L) (AddMonoidAlgebra k (CharacterLattice S.jetData.rank)))) =
      fun i => MvPolynomial.C (single (coordWeight S hρ i) 1 : AddMonoidAlgebra k (CharacterLattice S.jetData.rank)) * MvPolynomial.X i := by
    funext i
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [Matrix.diagonal_apply_ne _ (Ne.symm hb)]) (by simp)]
    simp
  rw [hsub] at key
  let Ψ : MvPolynomial (Fin S.L) (AddMonoidAlgebra k (CharacterLattice S.jetData.rank)) →+* AddMonoidAlgebra (MvPolynomial (Fin S.L) k) (CharacterLattice S.jetData.rank) :=
    MvPolynomial.eval₂Hom (AddMonoidAlgebra.mapRingHom (CharacterLattice S.jetData.rank) MvPolynomial.C)
      (fun i => single 0 (MvPolynomial.X i))
  have hcomp : Ψ.comp (MvPolynomial.aeval fun i => MvPolynomial.C (single (coordWeight S hρ i) 1 : AddMonoidAlgebra k (CharacterLattice S.jetData.rank)) *
      MvPolynomial.X i).toRingHom = (coactionBasePoly S hρ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_C]
      simp [Ψ, coactionBasePoly, AddMonoidAlgebra.coe_algebraMap, AddMonoidAlgebra.mapRingHom_single]
    · intro i
      simp [Ψ, coactionBasePoly, AddMonoidAlgebra.mapRingHom_single, AddMonoidAlgebra.single_mul_single]
  have hbase : Ψ.comp (MvPolynomial.map (algebraMap k (AddMonoidAlgebra k (CharacterLattice S.jetData.rank)))) =
      AddMonoidAlgebra.singleZeroRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [Ψ, AddMonoidAlgebra.coe_algebraMap, AddMonoidAlgebra.mapRingHom_single]
    · intro i
      simp [Ψ]
  have h2 := Ideal.mem_map_of_mem Ψ key
  rw [Ideal.map_map, hbase] at h2
  have h1 : coactionBasePoly S hρ p = Ψ ((MvPolynomial.aeval fun i => MvPolynomial.C (single (coordWeight S hρ i) 1 : AddMonoidAlgebra k (CharacterLattice S.jetData.rank)) *
      MvPolynomial.X i) p) := (RingHom.congr_fun hcomp p).symm
  rw [h1]
  refine Ideal.map_le_iff_le_comap.2 ?_ h2
  intro f hf n
  show (AddMonoidAlgebra.single 0 f).coeff n ∈ S.quotientIdealI
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs
  · exact hf
  · exact S.quotientIdealI.zero_mem

end Desingularization.FunctorialResolution.JetTubes.TorusCoaction

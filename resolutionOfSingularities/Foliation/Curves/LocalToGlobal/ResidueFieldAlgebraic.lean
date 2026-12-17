import Foliation.Curves.LocalToGlobal.GoodDerivationTransfer

universe u

namespace Foliation.Curves.LocalToGlobal

open IsLocalRing

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem residueField_algebraic_of_localIndEtale (P St R : Subalgebra k E) (hPS : P ≤ St) (hSR : St ≤ R)
    [IsLocalRing P] [IsLocalRing St] [IsLocalRing R]
    (hind : @Algebra.LocalIndEtale P R _ _ (Subalgebra.inclusion (hPS.trans hSR)).toRingHom.toAlgebra)
    (hlocSR : letI := (Subalgebra.inclusion hSR).toRingHom.toAlgebra; IsLocalHom (algebraMap St R)) :
    letI := (Subalgebra.inclusion hSR).toRingHom.toAlgebra
    Algebra.IsAlgebraic (ResidueField St) (ResidueField R) := by
  classical
  letI iPS : Algebra P St := (Subalgebra.inclusion hPS).toRingHom.toAlgebra
  letI iSR : Algebra St R := (Subalgebra.inclusion hSR).toRingHom.toAlgebra
  letI iPR : Algebra P R := (Subalgebra.inclusion (hPS.trans hSR)).toRingHom.toAlgebra
  haveI : IsScalarTower P St R := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨hlocPR, ι, Rα, -, hcov, hpieces⟩ := hind
  haveI := hlocPR
  haveI := hlocSR
  haveI hlocPS : IsLocalHom (algebraMap P St) := ⟨fun a ha => by
    have : IsUnit (algebraMap P R a) := by
      rw [IsScalarTower.algebraMap_apply P St R]; exact ha.map (algebraMap St R)
    exact IsLocalHom.map_nonunit a this⟩

  haveI hPR : Algebra.IsAlgebraic (ResidueField P) (ResidueField R) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨r, rfl⟩ := residue_surjective x
    obtain ⟨i, hri⟩ := hcov r
    obtain ⟨hval, hess⟩ := hpieces i
    haveI := hval
    haveI : IsLocalRing (Rα i) := by
      obtain ⟨E', _, _, -, q, _, ⟨e⟩⟩ := hess
      exact IsLocalRing.of_surjective' e.toRingEquiv.toRingHom e.surjective
    letI : CommRing (Rα i) := (Rα i).toCommRing
    letI aPα : Algebra P (Rα i) := (Rα i).algebra
    letI aαR : Algebra (Rα i) R := (Rα i).toAlgebra
    letI : @IsScalarTower P (Rα i) R aPα.toSMul aαR.toSMul iPR.toSMul :=
      @IsScalarTower.of_algebraMap_eq P (Rα i) R P.toCommSemiring
        (Rα i).toCommSemiring R.toCommSemiring.toSemiring aPα aαR iPR (fun _ => rfl)
    haveI : IsLocalHom (algebraMap P (Rα i)) := ⟨fun a ha => by
      have : IsUnit (algebraMap P R a) := by
        rw [IsScalarTower.algebraMap_apply P (Rα i) R]; exact ha.map (Rα i).val
      exact IsLocalHom.map_nonunit a this⟩
    obtain ⟨-, -, halg⟩ := flatUnramifiedOfEssEtaleLocal P (Rα i) hess
    have h1 : IsAlgebraic (ResidueField P) (residue (Rα i) ⟨r, hri⟩) :=
      @Algebra.IsAlgebraic.isAlgebraic (ResidueField P) (ResidueField (Rα i)) _ _ _ halg _
    let φ : ResidueField (Rα i) →ₐ[ResidueField P] ResidueField R :=
      { ResidueField.map (Rα i).val with
        commutes' := fun x => by
          obtain ⟨p, rfl⟩ := residue_surjective x
          show ResidueField.map (Rα i).val (algebraMap (ResidueField P) (ResidueField (Rα i)) (residue P p)) =
            algebraMap (ResidueField P) (ResidueField R) (residue P p)
          rw [ResidueField.algebraMap_residue, ResidueField.algebraMap_residue, ResidueField.map_residue]
          rfl }
    have h2 := h1.algHom φ
    have e : φ (residue (Rα i) ⟨r, hri⟩) = residue R r := by
      show ResidueField.map (Rα i).val (residue (Rα i) ⟨r, hri⟩) = residue R r
      rw [ResidueField.map_residue]; rfl
    rwa [e] at h2
  exact Algebra.IsAlgebraic.tower_top (K := ResidueField P) (ResidueField St)

end Foliation.Curves.LocalToGlobal

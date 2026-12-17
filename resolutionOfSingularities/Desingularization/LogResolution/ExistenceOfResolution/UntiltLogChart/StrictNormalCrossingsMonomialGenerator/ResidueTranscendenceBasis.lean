import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.EtaleCoordinatesOfMonomialEquation
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.ResidueTranscendenceBasis
section

open IsLocalRing MvPolynomial

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.exists_residue_transcendence_basis {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] (M : Submonoid ℤ)
    [IsLocalization M k] {R : Subalgebra k K} (hRpt : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsChartPoint R) [IsLocalRing R] (p : ℕ) [Fact p.Prime]
    (hpR : (p : R) ∈ maximalIdeal R) :
    ∃ (d : ℕ) (w : Fin d → R), ∀ (_ : Algebra (ZMod p) (ResidueField R)),
      AlgebraicIndependent (ZMod p) (fun j => residue R (w j)) ∧
      Algebra.IsSeparable (IntermediateField.adjoin (ZMod p) (Set.range fun j => residue R (w j)))
        (ResidueField R) := by
  classical
  have : IsNoetherianRing k := IsLocalization.isNoetherianRing M k inferInstance
  obtain ⟨-, -, -, -, -, -, hEFT⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalSubalgebra_and_isNormal_of_isChartPoint hRpt
  have hpκ : (p : ResidueField R) = 0 := by
    rw [← map_natCast (residue R), residue_eq_zero_iff]; exact hpR
  have : CharP (ResidueField R) p := (CharP.charP_iff_prime_eq_zero (Fact.out)).2 hpκ
  letI inst0 : Algebra (ZMod p) (ResidueField R) := ZMod.algebra _ p
  have hEκ : Algebra.EssFiniteType k (ResidueField R) :=
    Algebra.EssFiniteType.of_surjective (IsScalarTower.toAlgHom k R (ResidueField R))
      (residue_surjective)
  have : Algebra.EssFiniteType ℤ k := Algebra.EssFiniteType.of_isLocalization k M
  have : Algebra.EssFiniteType ℤ (ResidueField R) := Algebra.EssFiniteType.comp ℤ k (ResidueField R)
  have := IsScalarTower.of_algebraMap_eq (R := ℤ) (S := ZMod p) (A := ResidueField R) (fun z => by simp)
  have : Algebra.EssFiniteType (ZMod p) (ResidueField R) := Algebra.EssFiniteType.of_comp ℤ (ZMod p) _
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField (ZMod p) (ResidueField R)
  let e := s.equivFin
  choose w hw using fun j : Fin s.card => residue_surjective (R := R) ((e.symm j : ResidueField R))
  refine ⟨s.card, w, fun inst => ?_⟩
  have hinst : inst = inst0 := Algebra.algebra_ext _ _ fun r => by
    have : (@algebraMap (ZMod p) (ResidueField R) _ _ inst) = (@algebraMap (ZMod p) (ResidueField R) _ _ inst0) :=
      Subsingleton.elim _ _
    exact DFunLike.congr_fun this r
  subst hinst
  have hfun : (fun j => residue R (w j)) = (fun j => ((e.symm j : s) : ResidueField R)) := funext hw
  rw [hfun]
  refine ⟨hs.1.comp _ e.symm.injective, ?_⟩
  have hr : Set.range (fun j => ((e.symm j : s) : ResidueField R)) = (s : Set (ResidueField R)) := by
    ext y; constructor
    · rintro ⟨j, rfl⟩; exact (e.symm j).2
    · intro hy; exact ⟨e ⟨y, hy⟩, by simp⟩
  rw [hr]; exact hsep

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.exists_etale_coords_localization_of_p_eq_prod_mul {Λ A : Type u} [CommRing Λ] [IsNoetherianRing Λ] [CommRing A] [IsDomain A] [Algebra Λ A]
    [Algebra.FiniteType Λ A] (p : ℕ) [Fact p.Prime] (q : Ideal A) [q.IsPrime]
    (Rl : Type u) [CommRing Rl] [Algebra A Rl] [IsLocalization.AtPrime Rl q] [IsLocalRing Rl]
    {m d : ℕ} (x : Fin m → A) (w : Fin d → A) (α : Fin m → ℕ) (g1 : A)
    (hp : (p : A) = (∏ i, x i ^ α i) * g1) (hα : ∃ i, α i ≠ 0) (hxq : ∀ i, x i ∈ q)
    (hmax : q.map (algebraMap A Rl) = Ideal.span (Set.range fun i => algebraMap A Rl (x i)))
    (hdim : ringKrullDim Rl = m)
    (hΛ : ∀ a : Λ, ∃ n : ℤ, a - (n : Λ) ∈ Ideal.span {(p : Λ)})
    (hws : ∀ (_ : Algebra (ZMod p) (ResidueField Rl)),
      AlgebraicIndependent (ZMod p) (fun j => residue Rl (algebraMap A Rl (w j))) ∧
      Algebra.IsSeparable (IntermediateField.adjoin (ZMod p)
        (Set.range fun j => residue Rl (algebraMap A Rl (w j)))) (ResidueField Rl)) :
    ∃ h : A, h ∉ q ∧ ∃ (B : Type u) (_ : CommRing B) (_ : Algebra A B) (_ : IsLocalization.Away h B)
      (S : Type u) (_ : CommRing S) (τ : MvPolynomial (Fin (m + d)) Λ →+* S),
      τ.FormallyEtale ∧ τ.FinitePresentation ∧ ∃ (gg : S) (σ : S →+* B), Function.Surjective σ ∧
      RingHom.ker σ = Ideal.span {(p : S) - (∏ i : Fin m, τ (X (Fin.castAdd d i)) ^ α i) * gg} ∧
      ∀ i, σ (τ (X (Fin.castAdd d i))) = algebraMap A B (x i) := by
  have hpq : (p : A) ∈ q := by
    obtain ⟨i, hi⟩ := hα
    rw [hp]
    refine Ideal.mul_mem_right _ _ ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    refine Ideal.mul_mem_right _ _ ?_
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [hk, pow_succ]
    exact Ideal.mul_mem_left _ _ (hxq i)
  let Lq := Localization.AtPrime q
  let e : Rl ≃ₐ[A] Lq := IsLocalization.algEquiv q.primeCompl Rl Lq
  have hAe : algebraMap A Lq = (e : Rl →+* Lq).comp (algebraMap A Rl) := by
    ext a; simp
  have hmax' : q.map (algebraMap A Lq) = Ideal.span (Set.range fun i => algebraMap A Lq (x i)) := by
    rw [hAe, ← Ideal.map_map, hmax, Ideal.map_span, ← Set.range_comp]
    rfl
  have hdim' : ringKrullDim Lq = m := by
    rw [← hdim]; exact (ringKrullDim_eq_of_ringEquiv e.toRingEquiv).symm
  have hpκ : (p : q.ResidueField) = 0 := by
    rw [← map_natCast (algebraMap A q.ResidueField), Ideal.algebraMap_residueField_eq_zero]
    exact hpq
  have : CharP q.ResidueField p := (CharP.charP_iff_prime_eq_zero (Fact.out)).2 hpκ
  letI : Algebra (ZMod p) q.ResidueField := ZMod.algebra _ p
  have hmaxRl : q.map (algebraMap A Rl) = maximalIdeal Rl := IsLocalization.AtPrime.map_eq_maximalIdeal q Rl
  have hpR : (p : ResidueField Rl) = 0 := by
    rw [← map_natCast (residue Rl), residue_eq_zero_iff, ← hmaxRl, ← map_natCast (algebraMap A Rl)]
    exact Ideal.mem_map_of_mem _ hpq
  have : CharP (ResidueField Rl) p := (CharP.charP_iff_prime_eq_zero (Fact.out)).2 hpR
  letI iR : Algebra (ZMod p) (ResidueField Rl) := ZMod.algebra _ p
  obtain ⟨hw0, hsep0⟩ := hws iR
  let eκ : ResidueField Rl ≃+* q.ResidueField := ResidueField.mapEquiv e.toRingEquiv
  have heκ : ∀ a : A, eκ (residue Rl (algebraMap A Rl a)) = algebraMap A q.ResidueField a := by
    intro a
    simp only [eκ, ResidueField.mapEquiv_apply, IsScalarTower.algebraMap_apply A Lq q.ResidueField]
    rw [ResidueField.map_residue]
    show residue Lq (e (algebraMap A Rl a)) = _
    rw [AlgEquiv.commutes]
    rfl
  have hcomm : ∀ r : ZMod p, eκ (algebraMap (ZMod p) _ r) = algebraMap (ZMod p) q.ResidueField r := by
    intro r
    have : (eκ : ResidueField Rl →+* q.ResidueField).comp (algebraMap (ZMod p) _) =
      algebraMap (ZMod p) q.ResidueField := Subsingleton.elim _ _
    exact DFunLike.congr_fun this r
  let eA : ResidueField Rl ≃ₐ[ZMod p] q.ResidueField := AlgEquiv.ofRingEquiv (f := eκ) hcomm
  have hw : AlgebraicIndependent (ZMod p) (fun j => algebraMap A q.ResidueField (w j)) := by
    have := hw0.map' (f := eA.toAlgHom) eA.injective
    convert this using 1
    funext j
    simp [eA, heκ]
  have hsep : Algebra.IsSeparable
      (IntermediateField.adjoin (ZMod p) (Set.range fun j => algebraMap A q.ResidueField (w j)))
      q.ResidueField := by
    set v1 : Fin d → ResidueField Rl := fun j => residue Rl (algebraMap A Rl (w j))
    have hv : (fun j => algebraMap A q.ResidueField (w j)) = eA ∘ v1 := funext fun j => (heκ (w j)).symm
    have hL : IntermediateField.adjoin (ZMod p) (Set.range (eA ∘ v1)) =
        (IntermediateField.adjoin (ZMod p) (Set.range v1)).map eA.toAlgHom := by
      rw [IntermediateField.adjoin_map, Set.range_comp]; rfl
    rw [hv, hL]
    have := hsep0
    exact Algebra.IsSeparable.of_equiv_equiv
      (IntermediateField.equivMap (IntermediateField.adjoin (ZMod p) (Set.range v1)) eA.toAlgHom).toRingEquiv
      eκ (by ext l; rfl)
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.exists_etale_coords_of_p_eq_prod_mul (Λ := Λ) p q x w α g1 hp hα hxq hmax' hdim' hΛ hw hsep

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.ResidueTranscendenceBasis

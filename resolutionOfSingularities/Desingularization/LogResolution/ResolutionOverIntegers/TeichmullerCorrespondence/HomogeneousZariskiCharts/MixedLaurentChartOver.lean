import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ResidueMapUnits
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RetractingPlaces
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocalTriviality
universe u

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Field K'] [Algebra Λ K] [Algebra K K'] [Algebra Λ K']
  [IsScalarTower Λ K K'] [FaithfulSMul Λ K'] {j j' : ℕ} {G : TorusGrading Λ K j} {G' : TorusGrading Λ K' j'}
  {X : PointSpace Λ K} {X' : PointSpace Λ K'}

theorem exists_awayMixedLaurentExtension_chart_over (hX' : IsNormalVariety X') (hLocTrivial : IsLocallyTrivialOverEveryChart G G' X X') (hOn : ∀ R ∈ X, ∃ R' ∈ X', Dominates (comapBase R') R)
    (θ : (Fin j → ℤ) → (Fin j' → ℤ)) (hθ : ∀ l x, x ∈ G.pc l → algebraMap K K' x ∈ G'.pc (θ l))
    {C R : Subalgebra Λ K} (hC : IsNormalAffineChart C) (hCi : G.IsHomogeneous C) (hCX : spec C ⊆ X) (hR : R ∈ spec C) :
    ∃ (h : K) (e₁ e₂ : ℕ) (z : Fin (e₁ + e₂) → K') (P : RetractingPlace (algebraMap K K')) (R' : Subalgebra Λ K'),
      h ∈ C ∧ h ≠ 0 ∧ R ∈ spec (adjoinInverse C h) ∧ IsNormalAffineChart (awayMixedLaurentExtension C h z) ∧ G'.IsHomogeneous (awayMixedLaurentExtension C h z) ∧
      spec (awayMixedLaurentExtension C h z) ⊆ X' ∧ P.MapsTo (awayMixedLaurentExtension C h z : Set K') (adjoinInverse C h : Set K) ∧
      R' ∈ spec (awayMixedLaurentExtension C h z) ∧ ∀ y, IsUnitIn R' y → y ∈ P.O ∧ IsUnitIn R (P.E y) := by
  obtain ⟨R'₀, hR'₀, hdom⟩ := hOn R (hCX hR)
  obtain ⟨h, l, e₁, e₂, z, hhC, hhl, hh0, hRh, hind, hzh, hR'₀B, hspec⟩ :=
    hLocTrivial R'₀ hR'₀ C R hC hCi hCX hR hdom
  have hsub : spec (awayMixedLaurentExtension C h z) ⊆ X' := by
    rw [hspec]
    exact fun _ h => h.1
  have hch : IsNormalAffineChart (awayMixedLaurentExtension C h z) :=
    isNormalAffineChart_of_fg_of_spec_subset hX' (fg_awayMixedLaurentExtension hC.1 h z) (exists_eq_div_of_mem_spec hX' hR'₀B (hsub hR'₀B)) hsub
  have hinv := isHomogeneous_awayMixedLaurentExtension θ hθ hCi hhl z hzh
  obtain ⟨P, hP⟩ := exists_retractingPlace_eval z hind (fun i => if (i : ℕ) < e₁ then 1 else 0)
  have hf : ∀ c : Λ, algebraMap K K' (algebraMap Λ K c) = algebraMap Λ K' c :=
    fun c => (IsScalarTower.algebraMap_apply Λ K K' c).symm
  have hm : P.MapsTo (awayMixedLaurentExtension C h z : Set K') (adjoinInverse C h : Set K) := by
    refine P.mapsTo_adjoin (T := adjoinInverse C h) hf ?_
    rintro s ((hs | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · obtain ⟨c, hc, rfl⟩ := Subalgebra.mem_map.1 hs
      exact ⟨P.f_mem c, by show P.E (algebraMap K K' c) ∈ _; rw [P.E_f]; exact hc⟩
    · refine ⟨(hP i).1, ?_⟩
      rw [(hP i).2]
      split_ifs
      · exact (adjoinInverse C h).one_mem
      · exact (adjoinInverse C h).zero_mem
    · have h1 : P.E (z (Fin.castAdd e₂ i)) = 1 := by rw [(hP _).2]; simp
      have h10 : P.E (z (Fin.castAdd e₂ i)) ≠ 0 := by rw [h1]; exact one_ne_zero
      refine ⟨P.inv_mem (hP _).1 h10, ?_⟩
      rw [P.residueMap_inv (hP _).1 h10, h1, inv_one]
      exact (adjoinInverse C h).one_mem
  have hRL : IsLocalSubalgebra R := (mem_spec_iff_isLocalSubalgebra.1 hR).1
  have hCR : (adjoinInverse C h : Set K) ⊆ (R : Set K) := (mem_spec_iff_isLocalSubalgebra.1 hRh).2.1
  obtain ⟨R', hR', hu⟩ := exists_mem_spec_isUnitIn_residueMap P hRL (B' := awayMixedLaurentExtension C h z) (P.mapsTo_mono hm le_rfl hCR)
  exact ⟨h, e₁, e₂, z, P, R', hhC, hh0, hRh, hch, hinv, hsub, hm, hR', hu⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RetractingPlaces

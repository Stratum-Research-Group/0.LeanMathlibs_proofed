import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.SncDescentPolynomialLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

namespace AscendingCharts.BlowupProjection.ProductChartBlowup.RegularParameterDescent

open IsLocalRing

universe u

theorem isPartOfRegularSystemOfParameters_of_span_eq_maximalIdeal {R : Type*} [CommRing R] [IsRegularLocalRing R] {m : ℕ} (z : Fin m → R)
    (hspan : Ideal.span (Set.range z) = maximalIdeal R) (hdim : ringKrullDim R = m) : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters z := by
  have hzm : ∀ i, z i ∈ maximalIdeal R := fun i => hspan ▸ Ideal.subset_span ⟨i, rfl⟩
  refine ⟨hzm, ?_⟩
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · have h1 : Submodule.span R (Set.range (fun i => (⟨z i, hzm i⟩ : maximalIdeal R))) = ⊤ := by
      apply Submodule.map_injective_of_injective (maximalIdeal R).injective_subtype
      rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
      exact hspan
    have h2 := (IsLocalRing.CotangentSpace.span_image_eq_top_iff (R := R)).2 h1
    rw [← Set.range_comp] at h2
    exact h2.ge
  · rw [Fintype.card_fin]
    have h := (IsRegularLocalRing.iff_finrank_cotangentSpace (R := R)).1 inferInstance
    rw [hdim] at h
    exact_mod_cast h.symm

theorem isPartOfRegularSystemOfParameters_comp_of_injective {R : Type*} [CommRing R] [IsLocalRing R] {s t : ℕ} (x : Fin s → R) (hx : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters x)
    (j : Fin t → Fin s) (hj : Function.Injective j) : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun l => x (j l)) :=
  ⟨fun l => hx.1 (j l), hx.2.comp j hj⟩

section
variable {R B C : Type u} [CommRing R] [IsLocalRing R] [CommRing B] [IsLocalRing B] [CommRing C] [IsLocalRing C]
  (f0 : R →+* B) (φ : B ≃+* C) (f : R →+* C) (hf : f = (φ : B →+* C).comp f0)
include hf

theorem comap_maximalIdeal_eq_of_comap_maximalIdeal_eq (hloc : (maximalIdeal B).comap f0 = maximalIdeal R) : (maximalIdeal C).comap f = maximalIdeal R := by
  have h1 : (maximalIdeal C).comap (φ : B →+* C) = maximalIdeal B := by
    ext y
    simp only [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact not_congr (isUnit_map_iff φ y)
  rw [hf, ← Ideal.comap_comap, h1, hloc]

theorem isPrime_map_of_isPrime_map (hprime : ∀ Q : Ideal R, Q.IsPrime → (Q.map f0).IsPrime) :
    ∀ Q : Ideal R, Q.IsPrime → (Q.map f).IsPrime := by
  intro Q hQ
  have := hprime Q hQ
  rw [hf, ← Ideal.map_map]
  exact Ideal.map_isPrime_of_equiv φ

theorem comap_map_eq_of_comap_map_eq (hcm : ∀ I : Ideal R, (I.map f0).comap f0 = I) : ∀ I : Ideal R, (I.map f).comap f = I := by
  intro I
  rw [hf, ← Ideal.map_map, ← Ideal.comap_comap, Ideal.comap_map_of_bijective (φ : B →+* C) φ.bijective, hcm]

theorem isPrincipal_of_map_isPrincipal_of_forall (hprinc : ∀ I : Ideal R, (I.map f0).IsPrincipal → I.IsPrincipal) :
    ∀ I : Ideal R, (I.map f).IsPrincipal → I.IsPrincipal := by
  intro I hI
  refine hprinc I ?_
  rw [hf, ← Ideal.map_map] at hI
  obtain ⟨a, ha⟩ := hI
  refine ⟨⟨φ.symm a, ?_⟩⟩
  have h2 : Ideal.map (φ.symm : C →+* B) (Ideal.map (φ : B →+* C) (I.map f0)) = I.map f0 :=
    Ideal.map_of_equiv φ
  rw [← h2, ha, Ideal.submodule_span_eq, Ideal.map_span, Set.image_singleton]
  rfl
end

end AscendingCharts.BlowupProjection.ProductChartBlowup.RegularParameterDescent

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

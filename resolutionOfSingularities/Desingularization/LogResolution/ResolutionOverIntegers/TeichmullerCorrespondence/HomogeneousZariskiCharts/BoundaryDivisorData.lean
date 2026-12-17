import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.LocalEquationCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorDivisors
universe u

theorem existsBoundaryDivisorData (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] : ExistsBoundaryDivisorData Λ := by
  intro K₁ _ _ _ jj F₁ A₁ hA₁ hX hsnc
  classical
  have hb := chartAxioms_of_isNoetherianRing Λ
  have hg := gradingProperties_of_chartAxioms (k := Λ) hb
  have hv := varietyProperties_of_gradingProperties (k := Λ) hb hg
  have hI := idealSheafProperties_of_varietyProperties (k := Λ) hb hg hv
  have hm0 := MonomialDegreeIdeal.monomialIdealIntersectColonPrime_of_isNoetherianRing Λ
  have hAinv : F₁.G.IsHomogeneous A₁ := isHomogeneous_of_cover F₁.G A₁ fun R hR => by
    obtain ⟨A, hA, hAi, hRA, hAX⟩ := F₁.inv R (by rw [hX]; exact hR)
    exact ⟨A, hA, hAi, hRA, by rw [← hX]; exact hAX⟩
  obtain ⟨S, hSf, ⟨hSA, hSgen⟩, hSh, -, -⟩ :=
    hI.inv_fin F₁.idl F₁.πinv hA₁ hAinv (fun R hR => by rw [hX]; exact hR)
  have hJS : ∀ R ∈ spec A₁, pullback F₁.X F₁.π R = spanIn R S := fun R hR =>
    (hI.pull_self F₁.var F₁.idl (by rw [hX]; exact hR)).trans (hSgen R hR)
  have hAn : IsNoetherianRing A₁ := (hb.chart hA₁).1
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing A₁ (idealOfSet A₁ S)
  let eP := hfin.toFinset.equivFin.symm
  let P : Fin hfin.toFinset.card → Ideal A₁ := fun i => (eP i).1
  have d : GlobalDivisorData F₁.G A₁ S (pullback F₁.X F₁.π) _ P :=
    { chart := hA₁, inv := hAinv, sub := hSA, hom := hSh, fin := hSf, gen := hJS
      min := fun i => hfin.mem_toFinset.1 (eP i).2
      surj := fun Q hQ => ⟨eP.symm ⟨Q, hfin.mem_toFinset.2 hQ⟩, by simp [P]⟩
      inj := fun i i' h => eP.injective (Subtype.ext h) }
  have hsnc' : ∀ R ∈ spec A₁, IsStrictNormalCrossingsPrincipal (pullback F₁.X F₁.π) R := fun R hR => hsnc R (by rw [hX]; exact hR)
  let E : Fin hfin.toFinset.card → Subalgebra Λ K₁ := fun i => localizationAt A₁ (P i)
  let α : Fin hfin.toFinset.card → ℕ := fun i => orderAlong (pullback F₁.X F₁.π) (E i)
  let T : Set K₁ := {f | f ∈ A₁ ∧ f ≠ 0 ∧ ∃ x, IsLocalEquationChart F₁.G F₁.X (pullback F₁.X F₁.π) E α (away A₁ f) x}
  obtain ⟨T', hT'T, hT'f, hcov⟩ := AwayLocalization.exists_finite_subcover_isUnitIn hA₁ (T := T) fun f hf => hf.1
  let eT := hT'f.toFinset.equivFin.symm
  have hmemT : ∀ a, (eT a).1 ∈ T := fun a => hT'T (hT'f.mem_toFinset.1 (eT a).2)
  refine ⟨_, _, E, α, fun a => away A₁ (eT a).1, fun a => (hmemT a).2.2.choose, ?_⟩
  unfold IsBoundaryDivisorData
  refine ⟨fun i => by rw [hX]; exact ⟨P i, (d.min i).1.1, rfl⟩, fun i i' h => d.inj ?_,
    fun i => one_le_orderAlong hm0 d hsnc' i, fun a => (hmemT a).2.2.choose_spec, ?_⟩
  · exact le_antisymm ((localizationAt_le_localizationAt_iff (d.min i').1.1 (d.min i).1.1).1 (le_of_eq h.symm))
      ((localizationAt_le_localizationAt_iff (d.min i).1.1 (d.min i').1.1).1 (le_of_eq h))
  · intro R hR
    rw [hX] at hR
    obtain ⟨p, hp, rfl⟩ := hR
    obtain ⟨f, hfA, hf0, hfU, x, hx⟩ := exists_away_isLocalEquationChart hm0 hg d hAn hX hp (hsnc' _ ⟨p, hp, rfl⟩)
    obtain ⟨f', hf'T', hf'U⟩ := hcov _ ⟨p, hp, rfl⟩ ⟨f, ⟨hfA, hf0, x, hx⟩, hfU⟩
    refine ⟨eT.symm ⟨f', hT'f.mem_toFinset.2 hf'T'⟩, ?_⟩
    simp only [eT, Equiv.symm_symm, Equiv.symm_apply_apply]
    rw [(AwayLocalization.isNormalAffineChart_away hA₁ (hT'T hf'T').1 (hT'T hf'T').2.1).2]
    exact ⟨⟨p, hp, rfl⟩, hf'U⟩

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc

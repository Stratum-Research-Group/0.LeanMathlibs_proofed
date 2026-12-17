import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.AffineTorsorAffineness
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

theorem affineTorsorPullbackSnc_of_sncPrincipalOfPolynomialExtension (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] (hB : ChartAxioms Λ) (hV : VarietyProperties Λ) (hSncPrincipalOfPolyExt : SncPrincipalOfPolynomialExtension Λ) :
    AffineTorsorPullbackSnc Λ := by
  intro K _ _ _ jj F Q K₁ _ _ _ _ _ z hz _ hsnc R₁ hR₁
  obtain ⟨b, Ab, hAbc, hAbeq, hR₁b⟩ := hR₁
  have hR₁loc : IsLocalSubalgebra R₁ := (hB.spec_iff.1 hR₁b).1
  have hAbR₁ : ∀ x ∈ Ab, algebraMap K K₁ x ∈ R₁ := fun x hx => CubeExtension.le_of_mem_spec hR₁b
    (Algebra.subset_adjoin (Or.inl (JouanolouTrick.mem_mapToExtensionField.2 ⟨x, hx, rfl⟩)))
  obtain ⟨R, ⟨hRAb, hd⟩, _⟩ := hB.centre (JouanolouTrick.isLocalSubalgebra_comapBase hR₁loc) (JouanolouTrick.le_comapBase_iff.2 hAbR₁)
  have hRX : R ∈ F.X := by
    have h := hRAb
    rw [hAbeq] at h
    exact h.1
  obtain ⟨⟨C, hC⟩, hprin⟩ := hsnc R hRX
  have hw := affineTorsorCoordsAlgebraicIndependent Λ K K₁ Q.M Q.s z Q.ne hz b
  have hmid : R₁ ∈ spec (Algebra.adjoin Λ ((mapToExtensionField (K' := K₁) R : Set K₁) ∪ Set.range (affineTorsorFiberCoords Q.s z b))) := by
    refine hB.mid hR₁b ?_ ?_
    · apply Algebra.adjoin_mono
      refine Set.union_subset_union_left _ ?_
      intro y hy
      obtain ⟨x, hx, rfl⟩ := JouanolouTrick.mem_mapToExtensionField.1 hy
      exact JouanolouTrick.mem_mapToExtensionField.2 ⟨x, CubeExtension.le_of_mem_spec hRAb hx, rfl⟩
    · apply Algebra.adjoin_le
      rintro y (hy | ⟨i, rfl⟩)
      · obtain ⟨x, hx, rfl⟩ := JouanolouTrick.mem_mapToExtensionField.1 hy
        exact hd.1 hx
      · exact CubeExtension.le_of_mem_spec hR₁b (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))
  obtain ⟨hsncR₁, hprinR₁⟩ :=
    hSncPrincipalOfPolyExt K K₁ Q.M (affineTorsorFiberCoords Q.s z b) R (F.π R) hw ⟨Ab, hAbc, hRAb⟩ ⟨C, hC⟩ hprin R₁ hmid hd
  have heq : spanIn R₁ (algebraMap K K₁ '' F.π R) = pullToExtension F.X F.π R₁ := by
    unfold pullToExtension
    congr 2
    ext f
    constructor
    · intro hf
      exact ⟨R, hRX, hd, hf⟩
    · rintro ⟨R', hR'X, hd', hf⟩
      rwa [hV.dom_eq F.var hR'X hRX (JouanolouTrick.isLocalSubalgebra_comapBase hR₁loc) hd' hd] at hf
  exact JouanolouTrick.isStrictNormalCrossingsPrincipal_congr (π := fun R' => spanIn R' (algebraMap K K₁ '' F.π R)) heq ⟨hsncR₁, hprinR₁⟩

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc

import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.MapComapLocalSubalgebras
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ClosureNormalizationProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}

section
variable {L : Type u} [Field L] [Algebra k L]
theorem normalization_le_of_isValuation (hB : SubalgebraSpecProperties k) {A O : Subalgebra k L} (hO : IsValuationSubalgebra O) (hAO : A ≤ O) :
    GlobalPresentations.normalization A ≤ O :=
  Algebra.adjoin_le (fun _ hy => (hB.normal_val.1 hy) O hO hAO)

theorem mem_normalization_iff (hB : SubalgebraSpecProperties k) {A : Subalgebra k L} {x : L} : x ∈ GlobalPresentations.normalization A ↔ IsIntegral A x :=
  ⟨fun hx => hB.normal_val.2 (fun O hO hAO => normalization_le_of_isValuation hB hO hAO hx),
    fun hx => Algebra.subset_adjoin hx⟩

theorem le_normalization (hB : SubalgebraSpecProperties k) (A : Subalgebra k L) : A ≤ GlobalPresentations.normalization A := fun x hx =>
  (mem_normalization_iff hB).2 (hB.normal_val.2 (fun _ _ hAO => hAO hx))

theorem normalization_mono (hB : SubalgebraSpecProperties k) {A B : Subalgebra k L} (h : A ≤ B) : GlobalPresentations.normalization A ≤ GlobalPresentations.normalization B :=
  fun x hx => (mem_normalization_iff hB).2 (hB.normal_val.2 (fun O hO hBO =>
    (hB.normal_val.1 ((mem_normalization_iff hB).1 hx)) O hO (h.trans hBO)))

theorem normalization_le_of_normal (hB : SubalgebraSpecProperties k) {A R : Subalgebra k L} (h : A ≤ R) (hR : IsNormal R) :
    GlobalPresentations.normalization A ≤ R := fun x hx => hR x (hB.normal_val.2 (fun O hO hRO =>
    (hB.normal_val.1 ((mem_normalization_iff hB).1 hx)) O hO (h.trans hRO)))

theorem normalization_eq_self_of_normal (hB : SubalgebraSpecProperties k) {A : Subalgebra k L} (hA : IsNormal A) : GlobalPresentations.normalization A = A :=
  le_antisymm (normalization_le_of_normal hB le_rfl hA) (le_normalization hB A)
end

theorem fg_map {O : Subalgebra k K} (hO : O.FG) (hOξ : O ≤ ξ) : (residueImage ρ O).FG := by
  unfold residueImage
  apply Subalgebra.FG.map
  apply Subalgebra.fg_of_fg_map _ ξ.val Subtype.val_injective
  have : (O.comap ξ.val).map ξ.val = O := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, hOξ hx⟩, hx, rfl⟩
  rw [this]; exact hO

theorem isFractionField_map (hρ : IsResidueMap ξ ρ) {O : Subalgebra k K} (hξ : ξ ∈ spec O) : IsFractionSubalgebra (residueImage ρ O) := by
  have hl := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.1 hξ).2
  have h := isLocalizationOf_map hρ le_rfl hl
  intro x
  obtain ⟨f, rfl⟩ := hρ.1 x
  obtain ⟨a, ha, b, hb, hbu, e⟩ := h.2 _ (apply_mem_map f f.2)
  exact ⟨a, ha, b, hb, hbu.2.1, e⟩

theorem mem_spec_and_isAffineChart_normalization_map (hV : VarietyProperties k) (hN : NormalizationFinite k) (hρ : IsResidueMap ξ ρ) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X)
    (hξX : ξ ∈ X) {O : Subalgebra k K} (hO : GlobalPresentations.IsAffineChart O) (hOX : spec O ⊆ X) (hOξ : O ≤ ξ) :
    ξ ∈ spec O ∧ GlobalPresentations.IsAffineChart (GlobalPresentations.normalization (residueImage ρ O)) := by
  have hξ := hV.chart_mem hX hOX hξX hOξ
  exact ⟨hξ, (hN (fg_map hO.1 hOξ) (isFractionField_map hρ hξ)).1⟩

theorem exists_liesOverInClosure_of_mem_spec_normalization (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hN : NormalizationFinite k) (hρ : IsResidueMap ξ ρ) {X : BirationalSpace k K}
    (hX : IsNormalSeparatedVariety X) (hξX : ξ ∈ X) {O : Subalgebra k K} (hO : GlobalPresentations.IsAffineChart O) (hOX : spec O ⊆ X) (hOξ : O ≤ ξ)
    {R' : Subalgebra k K'} (h : R' ∈ spec (GlobalPresentations.normalization (residueImage ρ O))) :
    ∃ R ∈ spec O, LiesOverInClosure X ρ R' R ∧ R' ∈ spec (GlobalPresentations.normalization (residueImage ρ R)) := by
  have hl := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.1 h
  have hNR : GlobalPresentations.normalization (residueImage ρ O) ≤ R' := hl.2.1
  have hOP : O ≤ preimageSubalgebra ρ R' := fun o ho =>
    mem_comap.2 ⟨hOξ ho, hNR (le_normalization hB _ (apply_mem_map ⟨o, hOξ ho⟩ ho))⟩
  obtain ⟨R, ⟨hRO, hdom⟩, -⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.existsUnique_mem_spec_dominates (isLocalSubalgebra_comap hρ hl.1) hOP
  have hRξ : R ≤ ξ := hdom.1.trans (comap_le R')
  have hRR' : residueImage ρ R ≤ R' := fun x hx => by
    obtain ⟨f, hf, rfl⟩ := mem_map.1 hx
    exact (mem_comap.1 (hdom.1 hf)).2
  have hb : LiesOverInClosure X ρ R' R := by
    refine ⟨hOX hRO, hRξ, hRR', fun x hx => ?_⟩
    obtain ⟨f, hf, rfl⟩ := exists_mem_nonUnits_of_mem_nonUnits_map hρ hRξ hx
    exact ⟨hRR' (apply_mem_map f hf.1), fun hu => (hdom.2 hf).2 (isUnit_comap_of_isUnit_apply hρ f hu)⟩
  have hnorm : IsNormal R' := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.isLocalSubalgebra_and_essFiniteType_of_isPoint ⟨_, (mem_spec_and_isAffineChart_normalization_map hV hN hρ hX hξX hO hOX hOξ).2, h⟩).2.1
  exact ⟨R, hRO, hb, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_of_le_of_le h (normalization_mono hB (map_mono (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.le_of_mem_spec hRO)))
    (normalization_le_of_normal hB hRR' hnorm)⟩

theorem mem_spec_normalization_residueImage_iff (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hN : NormalizationFinite k) (hρ : IsResidueMap ξ ρ) {X : BirationalSpace k K}
    (hX : IsNormalSeparatedVariety X) (hξX : ξ ∈ X) {O : Subalgebra k K} (hO : GlobalPresentations.IsAffineChart O) (hOX : spec O ⊆ X) (hOξ : O ≤ ξ)
    (R' : Subalgebra k K') :
    R' ∈ spec (GlobalPresentations.normalization (residueImage ρ O)) ↔ R' ∈ restrictSpace X ρ ∧ ∃ R ∈ spec O, LiesOverInClosure X ρ R' R := by
  constructor
  · intro h
    obtain ⟨R, hRO, hb, hs⟩ := exists_liesOverInClosure_of_mem_spec_normalization hB hV hN hρ hX hξX hO hOX hOξ h
    exact ⟨⟨R, hb, hs⟩, R, hRO, hb⟩
  · rintro ⟨⟨R₀, hb₀, hs₀⟩, R, hRO, hb⟩
    have hl := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.1 hs₀
    have e := liesOverInClosure_unique hV hρ hX hl.1 hb₀ hb
    subst e
    have hNR : GlobalPresentations.normalization (residueImage ρ O) ≤ R' :=
      (normalization_mono hB (map_mono (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.le_of_mem_spec hRO))).trans hl.2.1
    obtain ⟨R'', ⟨hR''N, hd⟩, -⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.existsUnique_mem_spec_dominates hl.1 hNR
    obtain ⟨R₁, -, hb₁, hs₁⟩ := exists_liesOverInClosure_of_mem_spec_normalization hB hV hN hρ hX hξX hO hOX hOξ hR''N
    have hb₁' : LiesOverInClosure X ρ R' R₁ := ⟨hb₁.1, hb₁.2.1, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.dominates_trans hd hb₁.2.2⟩
    have e := liesOverInClosure_unique hV hρ hX hl.1 hb₁' hb₀
    subst e
    obtain ⟨_, -, hu⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.existsUnique_mem_spec_dominates hl.1 hl.2.1
    have e1 := hu R' ⟨hs₀, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.dominates_refl R'⟩
    have e2 := hu R'' ⟨hs₁, hd⟩
    rw [e1, ← e2]; exact hR''N

theorem isNormalSeparatedVariety_restrictSpace (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hN : NormalizationFinite k) (hρ : IsResidueMap ξ ρ) {X : BirationalSpace k K}
    (hX : IsNormalSeparatedVariety X) (hξX : ξ ∈ X) : IsNormalSeparatedVariety (restrictSpace X ρ) := by
  obtain ⟨⟨s, hsf, -, hsc, hXe⟩, -⟩ := id hX
  have hsX : ∀ A ∈ s, spec A ⊆ X := fun A hA R hR => by
    rw [hXe]; exact Set.mem_biUnion hA hR
  have hmem : ∀ R ∈ X, ∃ A ∈ s, R ∈ spec A := fun R hR => by
    rw [hXe] at hR
    simpa using hR
  refine ⟨⟨(fun A => GlobalPresentations.normalization (residueImage ρ A)) '' {A | A ∈ s ∧ A ≤ ξ}, (hsf.subset (fun A (h : A ∈ {A | A ∈ s ∧ A ≤ ξ}) => h.1)).image _,
    ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨A, hA, hξA⟩ := hmem ξ hξX
    exact ⟨_, A, ⟨hA, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.le_of_mem_spec hξA⟩, rfl⟩
  · rintro _ ⟨A, ⟨hA, hAξ⟩, rfl⟩
    exact (mem_spec_and_isAffineChart_normalization_map hV hN hρ hX hξX (hsc A hA) (hsX A hA) hAξ).2
  · ext R'
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_setOf_eq, exists_prop]
    constructor
    · intro h
      obtain ⟨R, hb, -⟩ := id h
      obtain ⟨A, hA, hRA⟩ := hmem R hb.1
      have hAξ : A ≤ ξ := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.le_of_mem_spec hRA).trans hb.2.1
      refine ⟨_, ⟨A, ⟨hA, hAξ⟩, rfl⟩, ?_⟩
      exact (mem_spec_normalization_residueImage_iff hB hV hN hρ hX hξX (hsc A hA) (hsX A hA) hAξ R').2 ⟨h, R, hRA, hb⟩
    · rintro ⟨_, ⟨A, ⟨hA, hAξ⟩, rfl⟩, h⟩
      exact ((mem_spec_normalization_residueImage_iff hB hV hN hρ hX hξX (hsc A hA) (hsX A hA) hAξ R').1 h).1
  · intro R₁' h₁ R₂' h₂ O' hO' hd₁ hd₂
    obtain ⟨R₁, hb₁, hs₁⟩ := h₁
    obtain ⟨R₂, hb₂, hs₂⟩ := h₂
    have hO'l := (hB.val hO').1
    have e : R₁ = R₂ := hV.dom_eq hX hb₁.1 hb₂.1 (isLocalSubalgebra_comap hρ hO'l)
      (dominates_comap_of_dominates_map hρ hb₁.2.1 (isLocalSubalgebra_of_mem hV hX hb₁.1)
        (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.dominates_trans hd₁ hb₁.2.2))
      (dominates_comap_of_dominates_map hρ hb₂.2.1 (isLocalSubalgebra_of_mem hV hX hb₂.1)
        (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.dominates_trans hd₂ hb₂.2.2))
    subst e
    obtain ⟨_, -, hu⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.existsUnique_mem_spec_dominates hO'l (((Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.1 hs₁).2.1).trans hd₁.1)
    rw [hu R₁' ⟨hs₁, hd₁⟩, hu R₂' ⟨hs₂, hd₂⟩]

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ClosureNormalizationProperties

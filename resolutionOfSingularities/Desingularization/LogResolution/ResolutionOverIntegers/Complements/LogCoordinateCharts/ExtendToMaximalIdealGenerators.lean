import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.HomogeneousCommonDenominator
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.HomogeneousRegularity
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
universe u

theorem exists_append_span_eq_maximalIdeal {R : Type u} [CommRing R] [IsRegularLocalRing R] {s : ℕ} (x : Fin s → R) (hx : IsPartOfRegularSystemOfParameters x)
    (T : Set R) (hT : T ⊆ maximalIdeal R) (hTs : Ideal.span T = maximalIdeal R) :
    ∃ (c : ℕ) (y : Fin c → R), (∀ j, y j ∈ T) ∧
      Ideal.span (Set.range (Fin.append x y)) = maximalIdeal R ∧
      ringKrullDim R = ((s + c : ℕ) : WithBot ℕ∞) := by
  classical
  obtain ⟨hxm, hli⟩ := hx
  let κ := ResidueField R
  let cot := (maximalIdeal R).toCotangent
  let v : Fin s ⊕ T → CotangentSpace R := Sum.elim (fun i => cot ⟨x i, hxm i⟩) (fun t => cot ⟨t.1, hT t.2⟩)
  have hs : LinearIndepOn κ v (Set.range Sum.inl) := (linearIndepOn_range_iff Sum.inl_injective v).2 hli
  obtain ⟨b, -, hsb, hspan, hlib⟩ := exists_linearIndepOn_extension hs (Set.subset_univ _)
  have hbfin : b.Finite := hlib.finite
  let bT : Set T := Sum.inr ⁻¹' b
  have hbT : bT.Finite := hbfin.preimage Sum.inr_injective.injOn
  let c := hbT.toFinset.card
  let e : Fin c ≃ hbT.toFinset := hbT.toFinset.equivFin.symm
  let y : Fin c → R := fun j => ((e j : T) : R)
  have hyT : ∀ j, y j ∈ T := fun j => (e j : T).2
  have hym : ∀ j, y j ∈ maximalIdeal R := fun j => hT (hyT j)
  let z := Fin.append x y
  have hzm : ∀ i, z i ∈ maximalIdeal R := fun i => by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [z, Fin.append_left]; exact hxm i
    · simp only [z, Fin.append_right]; exact hym j
  let φ : Fin (s + c) → Fin s ⊕ T := Fin.append (fun i => Sum.inl i) (fun j => Sum.inr (e j : T))
  have hφ : ∀ i, v (φ i) = cot ⟨z i, hzm i⟩ := fun i => by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp [φ, v, z]
    · simp [φ, v, z, y]
  have hφb : Set.range φ ⊆ b := by
    rintro _ ⟨i, rfl⟩
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [φ, Fin.append_left]; exact hsb ⟨i, rfl⟩
    · simp only [φ, Fin.append_right]
      have := (e j).2
      rw [Set.Finite.mem_toFinset] at this
      exact this
  have hbφ : b ⊆ Set.range φ := by
    intro w hw
    rcases w with i | t
    · exact ⟨Fin.castAdd c i, by simp [φ]⟩
    · have ht : t ∈ hbT.toFinset := by rw [Set.Finite.mem_toFinset]; exact hw
      refine ⟨Fin.natAdd s (e.symm ⟨t, ht⟩), ?_⟩
      simp [φ]
  have hφinj : Function.Injective φ := by
    intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      intro hij <;> simp [φ] at hij
    all_goals rw [hij]
  have hzli : LinearIndependent κ (fun i => cot ⟨z i, hzm i⟩) := by
    have h1 := (linearIndepOn_range_iff hφinj v).1 (hlib.mono hφb)
    convert h1 using 1
    funext i
    exact (hφ i).symm
  have hT' : Submodule.span R {w : maximalIdeal R | (w : R) ∈ T} = ⊤ := by
    apply Submodule.map_injective_of_injective (Submodule.injective_subtype (maximalIdeal R))
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
    convert hTs using 2
    ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, Submodule.coe_subtype]
    exact ⟨fun ⟨w, hw, hwr⟩ => hwr ▸ hw, fun hr => ⟨⟨r, hT hr⟩, hr, rfl⟩⟩
  have htop1 := (CotangentSpace.span_image_eq_top_iff (R := R)).2 hT'
  have htop : Submodule.span κ (Set.range fun i => cot ⟨z i, hzm i⟩) = ⊤ := by
    refine eq_top_iff.2 (htop1.symm.le.trans (Submodule.span_le.2 ?_))
    rintro _ ⟨w, hw, rfl⟩
    have h1 : cot w ∈ v '' Set.univ := ⟨Sum.inr ⟨w, hw⟩, trivial, rfl⟩
    have h2 := hspan h1
    refine (Submodule.span_mono ?_) h2
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨i, rfl⟩ := hbφ ha
    exact ⟨i, (hφ i).symm⟩
  have hspz : Submodule.span R (Set.range fun i => (⟨z i, hzm i⟩ : maximalIdeal R)) = ⊤ := by
    apply (CotangentSpace.span_image_eq_top_iff (R := R)).1
    rw [← Set.range_comp]
    exact htop
  have hzspan : Ideal.span (Set.range z) = maximalIdeal R := by
    have := congrArg (Submodule.map (maximalIdeal R).subtype) hspz
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at this
    exact this
  refine ⟨c, y, hyT, hzspan, le_antisymm ?_ ?_⟩
  · calc ringKrullDim R ≤ ((maximalIdeal R).spanFinrank : WithBot ℕ∞) := ringKrullDim_le_spanFinrank_maximalIdeal R
      _ ≤ ((s + c : ℕ) : WithBot ℕ∞) := by
        rw [← hzspan]
        have h1 := Submodule.spanFinrank_span_le_ncard_of_finite (R := R) (Set.finite_range z)
        have h2 : (Set.range z).ncard ≤ s + c := by
          rw [← Set.image_univ]
          exact (Set.ncard_image_le Set.finite_univ).trans (by simp [Set.ncard_univ])
        exact_mod_cast h1.trans h2
  · have h1 := hzli.fintype_card_le_finrank
    have h2 := (IsRegularLocalRing.iff_finrank_cotangentSpace (R := R)).1 inferInstance
    rw [Fintype.card_fin] at h1
    rw [← h2]
    exact_mod_cast h1

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.HomogeneousRegularity

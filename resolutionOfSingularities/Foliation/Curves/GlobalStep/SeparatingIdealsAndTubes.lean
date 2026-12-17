import Foliation.Curves.GlobalStep.CompactUnionStructureStatements

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

theorem sharedPresentationsStructuresExist_of_rationalFunctionLatticeDense_rationalFunctionsContinuousBounded_structureRefinementSeesFamily (h5 : RationalFunctionLatticeDense.{u}) (hd5 : RationalFunctionsContinuousBounded.{u}) (h9 : StructureRefinementSeesFamily.{u}) : SharedPresentationsStructuresExist.{u} := by
  intro k K _ _ _ _ D X W β hX hF Kc₀ Kc₁ hK₀ hK₁ W₀ V₀ W₁ V₁ hs₀ hs₁ ψ χ hψ hχ hneg hbig hpos hsub
  obtain ⟨hQQ, -, -, -, -⟩ := h5 k K D X W β hX hF
  obtain ⟨-, -, hconst, -⟩ := hd5 k K D X W β hX hF
  have hψq : ∀ q : ℚ, ∃ p : IdealQuotientPresentation k K, p.IsFrameSupported W β ∧ (fun w => ψ w - (q : ℝ)) = p.toFun W β := by
    intro q
    have hm : (fun w => ψ w - (q : ℝ)) ∈ rationalIdealFunctions W β := Submodule.sub_mem _ hψ (hconst q)
    exact (hQQ _).1 hm
  choose pψ hpψB hpψfn using hψq
  obtain ⟨pχ, hpχB, hpχfn⟩ := (hQQ χ).1 hχ
  obtain ⟨l, hl⟩ : ∃ l : List (IdealQuotientPresentation k K), l = pχ :: psiThresholds.toList.map pψ := ⟨_, rfl⟩
  have hlB : ∀ p ∈ l, p.IsFrameSupported W β := by
    intro p hp
    rw [hl, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨q, -, rfl⟩
    · exact hpχB
    · exact hpψB q
  have hΨB : ∀ i : Fin l.length, (l.get i).IsFrameSupported W β := fun i => hlB _ (List.get_mem l i)
  have hχl : pχ ∈ l := by rw [hl]; exact List.mem_cons.2 (Or.inl rfl)
  have hψl : ∀ q ∈ psiThresholds, pψ q ∈ l := by
    intro q hq
    rw [hl]
    exact List.mem_cons.2 (Or.inr (List.mem_map.2 ⟨q, Finset.mem_toList.2 hq, rfl⟩))
  obtain ⟨W₀', V₀', hs₀', hO₀, hV₀, ht₀, hβ₀, hsee₀⟩ :=
    h9 k K D X W β hX hF Kc₀ hK₀ W₀ V₀ hs₀ l.length (fun i => l.get i) hΨB
  obtain ⟨W₁', V₁', hs₁', hO₁, hV₁, ht₁, hβ₁, hsee₁⟩ :=
    h9 k K D X W β hX hF Kc₁ hK₁ W₁ V₁ hs₁ l.length (fun i => l.get i) hΨB
  have hall₀ : ∀ p ∈ l, SeesPresentationStrongly W β V₀' p p.minZero := by
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hp
    exact hsee₀ i
  have hall₁ : ∀ p ∈ l, SeesPresentationStrongly W β V₁' p p.minZero := by
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hp
    exact hsee₁ i
  obtain ⟨J₀, hJ₀, hW₀'⟩ := hs₀'.1
  obtain ⟨J₁, hJ₁, hW₁'⟩ := hs₁'.1
  subst hW₀' hW₁'
  have hI₀ : interiorTube W β V₀' = interiorTube W β V₀ := by unfold interiorTube; rw [ht₀]
  have hI₁ : interiorTube W β V₁' = interiorTube W β V₁ := by unfold interiorTube; rw [ht₁]
  let G : GluingPairData D X W β :=
    { compactSet₀ := Kc₀, compactSet₁ := Kc₁, modelIdeal₀ := J₀, modelIdeal₁ := J₁, structureSpace₀ := V₀', structureSpace₁ := V₁', ψ := ψ, χ := χ, pχ := pχ,
      pχm := pχ.minZero, pψ := pψ, pψm := fun q => (pψ q).minZero, isCompact_compactSet₀ := hK₀, isCompact_compactSet₁ := hK₁,
      isFrameSupportedIdeal_isStructure₀ := ⟨hJ₀, hs₀'⟩, isFrameSupportedIdeal_isStructure₁ := ⟨hJ₁, hs₁'⟩,
      ψ_neg := by rw [hI₁]; exact hneg,
      ψ_big := by rw [hI₀]; exact hbig,
      χ_pos := hpos,
      χ_sub := by rw [hI₀, hI₁]; exact hsub,
      χ_fn := hpχfn.symm, χ_N := rfl,
      ψ_fn := fun q _ => (hpψfn q).symm, ψ_N := fun q _ => rfl,
      seeβ₀ := hβ₀, seeβ₁ := hβ₁,
      seeχ₀ := hall₀ pχ hχl, seeχ₁ := hall₁ pχ hχl,
      seeψ₀ := fun q hq => hall₀ (pψ q) (hψl q hq),
      seeψ₁ := fun q hq => hall₁ (pψ q) (hψl q hq) }
  exact ⟨G, rfl, rfl, rfl, rfl, hO₀, hO₁, hV₀, hV₁, ht₀, ht₁⟩

theorem tubeOfChiPartEqNonnegLocus_of_strongSeeingSplitsBySign (h7 : StrongSeeingSplitsBySign.{u}) : TubeOfChiPartEqNonnegLocus.{u} := by
  intro k K _ _ _ _ D X W β hX hF G
  have h0 := (h7 k K D X W β hX hF (normalizedBlowup W G.modelIdeal₀) G.structureSpace₀ ⟨G.modelIdeal₀, G.isFrameSupportedIdeal_isStructure₀.1, rfl⟩ G.isFrameSupportedIdeal_isStructure₀.2.2.1.1 G.pχ G.pχm
    G.seeχ₀).2.2
  have h1 := (h7 k K D X W β hX hF (normalizedBlowup W G.modelIdeal₁) G.structureSpace₁ ⟨G.modelIdeal₁, G.isFrameSupportedIdeal_isStructure₁.1, rfl⟩ G.isFrameSupportedIdeal_isStructure₁.2.2.1.1 G.pχ G.pχm
    G.seeχ₁).2.2
  rw [G.χ_fn] at h0 h1
  refine ⟨?_, ?_⟩
  · show tube W β (effectiveLocus W G.pχ G.structureSpace₀) = _
    rw [h0]
    exact Set.inter_eq_right.2 (fun w hw => interior_subset (G.χ_sub hw).1)
  · show tube W β (effectiveLocus W G.pχ G.structureSpace₁) = _
    rw [h1]
    exact Set.inter_eq_right.2 (fun w hw => interior_subset (G.χ_sub hw).2)

end Foliation.Curves.GlobalStep

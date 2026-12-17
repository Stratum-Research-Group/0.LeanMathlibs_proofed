import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.LogBlowupPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.IntegralClosureIdealFinite
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.MonomialGenerators
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]
variable (L : AlgebraicLemmas vk)
include L

theorem div_mem_normalization_adjoin_of_mem_integralClosureIdeal {R : Subalgebra vk.integer K} {T0 : Set K} {t f : K} (ht : t ∈ T0) (ht0 : t ≠ 0)
    (hf : f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R T0) :
    f / t ∈ normalization (Algebra.adjoin vk.integer ((R : Set K) ∪ (fun x => x / t) '' T0)) := by
  refine mem_normalize.2 (L.base.normal_val.2 fun O hO hBO => ?_)
  have hRO : R ≤ O := fun z hz => hBO (Algebra.subset_adjoin (Or.inl hz))
  have h1 := L.icl.val.1 hf O hO hRO
  have h2 : span O T0 ⊆ span O {t} := by
    refine Submodule.span_le.2 (fun x hx => ?_)
    refine mem_span_singleton.2 ⟨x / t, hBO (Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)), ?_⟩
    rw [div_mul_cancel₀ _ ht0]
  obtain ⟨o, ho, e⟩ := mem_span_singleton.1 (h2 h1)
  rw [e, mul_div_cancel_right₀ _ ht0]
  exact ho

theorem isPointOfLogBlowup_of_integralClosureIdeal_eq_monomials {j} {F : EquivariantVarietyWithBoundary vk K j} {s s' : IdealSheaf vk K} {w : SeminormPoint vk K} {R S : Subalgebra vk.integer K} {T : Set K}
    (hs : F.IsAdmissibleIdeal F.X s) (hs' : F.IsAdmissibleIdeal F.X s') (hw : w ∈ F.tube F.X) (cR : IsCenterOnModel F s w R) (cS : IsCenterOnModel F s' w S)
    (hSR : Dominates S R) (hT : T ⊆ monomials (pullback F.X F.π) R)
    (hicl : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (pullback F.X s' R) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R T) : IsPointOfLogBlowup (pullback F.X F.π) R S := by
  have hX := F.var
  have hB := L.base
  have hI := L.icl
  have ptR : IsPoint R := isPoint_of_mem_normalizedBlowup L hX hs.1 cR.1
  have ptS : IsPoint S := isPoint_of_mem_normalizedBlowup L hX hs'.1 cS.1
  obtain ⟨lR, nR, -⟩ := hB.pt ptR
  obtain ⟨lS, nS, -⟩ := hB.pt ptS
  obtain ⟨R0, hR0, -, -, -, -, -, -, dRR0⟩ := cR.1
  obtain ⟨R0', hR0', j0, hj0, hj00, A, hA, hSA, dSR0'⟩ := cS.1
  obtain rfl : R0' = R0 := L.var.dom_eq hX hR0' hR0 lS dSR0' (dominates_trans hSR dRR0)
  have hpR : pullback F.X s' R = span R (s' R0') := L.idls.pull_at hX hR0 lR dRR0
  have hTR : T ⊆ R := fun x hx => (hT hx).1
  obtain ⟨-, -, G, hGf, -, hG⟩ := L.idls.at_pt ⟨subset_rfl, fun _ hR => L.var.pt hX hR⟩ hs'.1 hR0
  have hGi : G ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R T := fun g hg => by
    rw [← hicl]
    exact (hI.span (R := R) (I := pullback F.X s' R)).2.2.1
      (subset_span R _ (hpR ▸ subset_span R _ (hG ▸ subset_span R0' _ hg)))
  obtain ⟨T0, hT0T, hT0f, hT0g⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.IntegralClosureIdealFiniteness.exists_finite_subset_of_subset_integralClosureIdeal hGf hGi
  have hicl0 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R T0 = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (pullback F.X s' R) := by
    apply Set.Subset.antisymm
    · rw [hicl]
      exact hI.mono le_rfl (fun x hx => (hI.span (R := R) (I := T)).2.2.1 (subset_span R _ (hT0T hx)))
    · refine hI.mono le_rfl ?_
      have h1 : G ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R T0 := fun g hg => by
        obtain ⟨T1, h1, h2⟩ := hT0g g hg
        exact hI.mono le_rfl (fun x hx => (hI.span (R := R) (I := T0)).2.2.1 (subset_span R _ (h1 hx))) h2
      have h2 : span R0' G ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R T0 := fun y hy => by
        rw [← (hI.span (R := R) (I := T0)).1]
        exact Submodule.span_mono h1 (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.IntegralClosureIdealFiniteness.span_subset_span_of_le dRR0.1 G hy)
      rw [hpR, hG]
      intro x hx
      rw [← (hI.span (R := R) (I := T0)).1]
      exact Submodule.span_mono h2 hx
  have hsub : ∀ f ∈ s' R0', f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R T0 := by
    intro f hf
    rw [hicl0]
    exact (hI.span (R := R) (I := pullback F.X s' R)).2.2.1 (subset_span R _ (hpR ▸ subset_span R _ hf))
  have hT0S : T0 ⊆ S := fun x hx => hSR.1 (hTR (hT0T hx))
  have hAS : A ≤ S := (hB.spec_iff.1 (hA ▸ hSA)).2.1
  have hjS' : ∀ f ∈ s' R0', f / j0 ∈ S := fun f hf =>
    hAS (hA ▸ le_normalize _ (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)))
  have hO : ∀ O, IsValuationSubalgebra O → S ≤ O → span O T0 = span O {j0} := by
    intro O hOv hSO
    have hRO : R ≤ O := hSR.1.trans hSO
    apply Set.Subset.antisymm
    · refine Submodule.span_le.2 (fun x hx => ?_)
      have h1 : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (pullback F.X s' R) :=
        hicl0 ▸ (hI.span (R := R) (I := T0)).2.2.1 (subset_span R _ hx)
      have h2 := hI.val.1 h1 O hOv hRO
      rw [hpR] at h2
      change x ∈ Submodule.span O ((Submodule.span R (s' R0') : Submodule R K) : Set K) at h2
      rw [span_span_of_le hRO] at h2
      refine Submodule.span_le.2 (fun f hf => ?_) h2
      refine mem_span_singleton.2 ⟨f / j0, hSO (hjS' f hf), ?_⟩
      rw [div_mul_cancel₀ _ hj00]
    · refine Submodule.span_le.2 (fun x hx => ?_)
      rw [Set.mem_singleton_iff.1 hx]
      exact hI.val.1 (hsub j0 hj0) O hOv hRO
  have hT0j : ∀ t ∈ T0, t ∈ span S {j0} := fun t ht => by
    have : t ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal S {j0} := hI.val.2 (fun O hOv hSO => (hO O hOv hSO) ▸ subset_span O T0 ht)
    rwa [hI.princ nS] at this
  have hjicl : j0 ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal S T0 :=
    hI.val.2 (fun O hOv hSO => (hO O hOv hSO).symm ▸ subset_span O {j0} rfl)
  have hjS : j0 ∈ S := (hI.sub nS hT0S hjicl).1
  have hpos : ∀ t ∈ T, 0 < w.v t := by
    intro t ht
    obtain ⟨htR, -, hπ⟩ := hT ht
    obtain ⟨hwX, h1, -⟩ := hw
    have hRw : R ≤ w.R := cR.2.1
    have e1 : F.π w.R = span w.R (F.π R0') := L.idls.gen hX F.idl hR0 hwX (dRR0.1.trans hRw)
    have e2 : pullback F.X F.π R = span R (F.π R0') := L.idls.pull_at hX hR0 lR dRR0
    have h3 : F.π R0' ⊆ radical w.R {t} := fun f hf =>
      radical_subset_of_le hRw _ (hπ (e2 ▸ subset_span R _ hf))
    have h4 : (1 : K) ∈ radical w.R {t} := span_subset_radical h3 (e1 ▸ h1)
    have hu := isUnitIn_of_mem_radical_singleton (hRw htR) h4 (LogBlowupPoints.isUnitIn_one _)
    rcases (w.nonneg t).lt_or_eq with h | h
    · exact h
    · exact absurd ((w.supp t (hRw htR)).1 h.symm) (not_not.2 hu)
  have hne : T0.Nonempty := by
    rcases Set.eq_empty_or_nonempty T0 with h | h
    · exfalso
      obtain ⟨O, hOv, hOd⟩ := hB.val_ex lS
      have e := hO O hOv hOd.1
      rw [h] at e
      have hj : j0 ∈ span O (∅ : Set K) := e ▸ subset_span O {j0} rfl
      change j0 ∈ Submodule.span O (∅ : Set K) at hj
      rw [Submodule.span_empty, Submodule.mem_bot] at hj
      exact hj00 hj
    · exact h
  obtain ⟨t, htT0, hmax⟩ := Set.exists_max_image T0 (fun x => w.v x) hT0f hne
  have ht0 : t ≠ 0 := (hT (hT0T htT0)).2.1
  obtain ⟨u, hu, htu⟩ := mem_span_singleton.1 (hT0j t htT0)
  have cSw := cS.2
  have hvj : w.v j0 ≤ w.v t :=
    hI.norm cSw (fun x hx => cSw.1 (hT0S hx)) (cSw.1 hjS) hjicl (w.nonneg t) hmax
  have hvt := hpos t (hT0T htT0)
  have hUu : IsUnitIn S u := by
    by_contra hn
    have h1 := (cSw.2 u hu).2.2 hn
    have h2 : w.v t = w.v u * w.v j0 := by rw [htu]; exact w.mul _ (cSw.1 hu) _ (cSw.1 hjS)
    nlinarith [w.nonneg u, w.nonneg j0]
  have hB0S : normalization (Algebra.adjoin vk.integer ((R : Set K) ∪ (fun x => x / t) '' T0)) ≤ S := by
    refine normalize_le hB (Algebra.adjoin_le ?_) nS
    rintro z (hz | ⟨x, hx, rfl⟩)
    · exact hSR.1 hz
    · obtain ⟨u', hu', hxu⟩ := mem_span_singleton.1 (hT0j x hx)
      show x / t ∈ S
      have : x / t = u' * u⁻¹ := by rw [hxu, htu]; field_simp
      rw [this]; exact mul_mem hu' hUu.2.2
  obtain ⟨Lp, ⟨hLs, hLd⟩, -⟩ := hB.centre lS hB0S
  obtain ⟨lL, hLoc⟩ := hB.spec_iff.1 hLs
  have nL : IsNormal Lp := normal_of_isLocalizationOf hB hI hLoc (normal_normalize hB _)
  have hjt := div_mem_normalization_adjoin_of_mem_integralClosureIdeal L htT0 ht0 (hsub j0 hj0)
  have hjtU : IsUnitIn S (j0 / t) := by
    have : j0 / t = u⁻¹ := by rw [htu]; field_simp
    rw [this]; exact isUnitIn_inv hUu
  have hjtL := isUnitIn_of_dominates hLd (hLoc.1 hjt) hjtU
  have hAL : A ≤ Lp := by
    rw [hA]; refine normalize_le hB (Algebra.adjoin_le ?_) nL
    rintro z (hz | ⟨f, hf, rfl⟩)
    · exact hLoc.1 (le_normalize _ (Algebra.subset_adjoin (Or.inl (dRR0.1 hz))))
    · show f / j0 ∈ Lp
      have : f / j0 = (f / t) * (j0 / t)⁻¹ := by field_simp
      rw [this]; exact mul_mem (hLoc.1 (div_mem_normalization_adjoin_of_mem_integralClosureIdeal L htT0 ht0 (hsub f hf))) hjtL.2.2
  have hSL : S ∈ spec Lp := hB.mid (hA ▸ hSA) hAL hLd.1
  have e := eq_of_mem_spec_of_dominates L hSL hLd
  refine ⟨hSR, (fun x => x / t) '' T0, hT0f.image _, ?_, e ▸ hLs⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, hT (hT0T hx), t, hT (hT0T htT0), rfl⟩

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints

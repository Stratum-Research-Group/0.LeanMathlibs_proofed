import Desingularization.SemistableReduction.Patching.LogBlowupPointOfIntegralClosure
import Desingularization.FunctorialResolution.BlockChains.Patching.Dominance
namespace Desingularization.SemistableReduction.Cubes.LogBlowupPoint
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]
variable (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k)
include L

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogBlowupPoint.div_mem_normalization_adjoin_of_mem_integralClosureIdeal {R : Subalgebra k K} {T0 : Set K} {t f : K} (ht : t ∈ T0) (ht0 : t ≠ 0)
    (hf : f ∈ Desingularization.LogRegularModels.integralClosureIdeal R T0) :
    f / t ∈ Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((R : Set K) ∪ (fun x => x / t) '' T0)) := by
  refine mem_normalization_iff.2 (L.base.normal_val.2 fun O hO hBO => ?_)
  have hRO : R ≤ O := fun z hz => hBO (Algebra.subset_adjoin (Or.inl hz))
  have h1 := L.icl.val.1 hf O hO hRO
  have h2 : Desingularization.LogRegularModels.spanIn O T0 ⊆ Desingularization.LogRegularModels.spanIn O {t} := by
    refine Submodule.span_le.2 (fun x hx => ?_)
    refine mem_spanIn_singleton_iff.2 ⟨x / t, hBO (Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)), ?_⟩
    rw [div_mul_cancel₀ _ ht0]
  obtain ⟨o, ho, e⟩ := mem_spanIn_singleton_iff.1 (h2 h1)
  rw [e, mul_div_cancel_right₀ _ ht0]
  exact ho

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogBlowupPoint.isLogBlowupPoint_of_integralClosureIdeal_eq_monomials {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s s' : Desingularization.LogRegularModels.IdealSheaf k K} {w : Desingularization.LogRegularModels.SeminormPoint k K} {R S : Subalgebra k K} {T : Set K}
    (hs : F.IsAdmissibleIdeal F.X s) (hs' : F.IsAdmissibleIdeal F.X s') (hw : w ∈ F.tube F.X) (cR : IsCenterOnNormalizedBlowup F s w R) (cS : IsCenterOnNormalizedBlowup F s' w S)
    (hSR : Desingularization.LogRegularModels.Dominates S R) (hT : T ⊆ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) R)
    (hicl : Desingularization.LogRegularModels.integralClosureIdeal R (Desingularization.LogRegularModels.pullback F.X s' R) = Desingularization.LogRegularModels.integralClosureIdeal R T) : IsLogBlowupPoint (Desingularization.LogRegularModels.pullback F.X F.π) R S := by
  have hX := F.var
  have hB := L.base
  have hI := L.icl
  have ptR : IsPoint R := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogBlowupPoint.isPoint_of_mem_normalizedBlowup L hX hs.1 cR.1
  have ptS : IsPoint S := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogBlowupPoint.isPoint_of_mem_normalizedBlowup L hX hs'.1 cS.1
  obtain ⟨lR, nR, -, noR, -⟩ := hB.pt ptR
  obtain ⟨lS, nS, -⟩ := hB.pt ptS
  obtain ⟨R0, hR0, -, -, -, -, -, -, dRR0⟩ := cR.1
  obtain ⟨R0', hR0', j0, hj0, hj00, A, hA, hSA, dSR0'⟩ := cS.1
  obtain rfl : R0' = R0 := L.var.dom_eq hX hR0' hR0 lS dSR0' (dominates_trans hSR dRR0)
  have hpR : Desingularization.LogRegularModels.pullback F.X s' R = Desingularization.LogRegularModels.spanIn R (s' R0') := L.idls.pull_at hX hR0 lR dRR0
  have hTR : T ⊆ R := fun x hx => (hT hx).1
  obtain ⟨T0, hT0T, hT0f, hT0s⟩ := hB.fin_span noR hTR
  have hicl0 : Desingularization.LogRegularModels.integralClosureIdeal R T0 = Desingularization.LogRegularModels.integralClosureIdeal R (Desingularization.LogRegularModels.pullback F.X s' R) := by
    rw [hicl, ← (hI.span (R := R) (I := T0)).2.1, hT0s, (hI.span (R := R) (I := T)).2.1]
  have hsub : ∀ f ∈ s' R0', f ∈ Desingularization.LogRegularModels.integralClosureIdeal R T0 := by
    intro f hf
    rw [hicl0]
    exact (hI.span (R := R) (I := Desingularization.LogRegularModels.pullback F.X s' R)).2.2.1 (subset_spanIn R _ (hpR ▸ subset_spanIn R _ hf))
  have hT0S : T0 ⊆ S := fun x hx => hSR.1 (hTR (hT0T hx))
  have hAS : A ≤ S := (hB.spec_iff.1 (hA ▸ hSA)).2.1
  have hjS' : ∀ f ∈ s' R0', f / j0 ∈ S := fun f hf =>
    hAS (hA ▸ le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)))
  have hO : ∀ O, IsValuationSubalgebra O → S ≤ O → Desingularization.LogRegularModels.spanIn O T0 = Desingularization.LogRegularModels.spanIn O {j0} := by
    intro O hOv hSO
    have hRO : R ≤ O := hSR.1.trans hSO
    apply Set.Subset.antisymm
    · refine Submodule.span_le.2 (fun x hx => ?_)
      have h1 : x ∈ Desingularization.LogRegularModels.integralClosureIdeal R (Desingularization.LogRegularModels.pullback F.X s' R) :=
        hicl0 ▸ (hI.span (R := R) (I := T0)).2.2.1 (subset_spanIn R _ hx)
      have h2 := hI.val.1 h1 O hOv hRO
      rw [hpR] at h2
      change x ∈ Submodule.span O ((Submodule.span R (s' R0') : Submodule R K) : Set K) at h2
      rw [span_coe_span_of_le hRO] at h2
      refine Submodule.span_le.2 (fun f hf => ?_) h2
      refine mem_spanIn_singleton_iff.2 ⟨f / j0, hSO (hjS' f hf), ?_⟩
      rw [div_mul_cancel₀ _ hj00]
    · refine Submodule.span_le.2 (fun x hx => ?_)
      rw [Set.mem_singleton_iff.1 hx]
      exact hI.val.1 (hsub j0 hj0) O hOv hRO
  have hT0j : ∀ t ∈ T0, t ∈ Desingularization.LogRegularModels.spanIn S {j0} := fun t ht => by
    have : t ∈ Desingularization.LogRegularModels.integralClosureIdeal S {j0} := hI.val.2 (fun O hOv hSO => (hO O hOv hSO) ▸ subset_spanIn O T0 ht)
    rwa [hI.princ nS] at this
  have hjicl : j0 ∈ Desingularization.LogRegularModels.integralClosureIdeal S T0 :=
    hI.val.2 (fun O hOv hSO => (hO O hOv hSO).symm ▸ subset_spanIn O {j0} rfl)
  have hjS : j0 ∈ S := (hI.sub nS hT0S hjicl).1
  have hpos : ∀ t ∈ T, 0 < w.v t := by
    intro t ht
    obtain ⟨htR, -, hπ⟩ := hT ht
    obtain ⟨hwX, h1, -⟩ := hw
    have hRw : R ≤ w.R := cR.2.1
    have e1 : F.π w.R = Desingularization.LogRegularModels.spanIn w.R (F.π R0') := L.idls.gen hX F.idl hR0 hwX (dRR0.1.trans hRw)
    have e2 : Desingularization.LogRegularModels.pullback F.X F.π R = Desingularization.LogRegularModels.spanIn R (F.π R0') := L.idls.pull_at hX hR0 lR dRR0
    have h3 : F.π R0' ⊆ Desingularization.LogRegularModels.radical w.R {t} := fun f hf =>
      radical_subset_of_le hRw _ (hπ (e2 ▸ subset_spanIn R _ hf))
    have h4 : (1 : K) ∈ Desingularization.LogRegularModels.radical w.R {t} := spanIn_subset_radical h3 (e1 ▸ h1)
    have hu := isUnit_of_mem_radical_span_singleton (hRw htR) h4 (LogBlowupPoint.isUnitIn_one _)
    rcases (w.nonneg t).lt_or_eq with h | h
    · exact h
    · exact absurd ((w.supp t (hRw htR)).1 h.symm) (not_not.2 hu)
  have hne : T0.Nonempty := by
    rcases Set.eq_empty_or_nonempty T0 with h | h
    · exfalso
      obtain ⟨O, hOv, hOd⟩ := hB.val_ex lS
      have e := hO O hOv hOd.1
      rw [h] at e
      have hj : j0 ∈ Desingularization.LogRegularModels.spanIn O (∅ : Set K) := e ▸ subset_spanIn O {j0} rfl
      change j0 ∈ Submodule.span O (∅ : Set K) at hj
      rw [Submodule.span_empty, Submodule.mem_bot] at hj
      exact hj00 hj
    · exact h
  obtain ⟨t, htT0, hmax⟩ := Set.exists_max_image T0 (fun x => w.v x) hT0f hne
  have ht0 : t ≠ 0 := (hT (hT0T htT0)).2.1
  obtain ⟨u, hu, htu⟩ := mem_spanIn_singleton_iff.1 (hT0j t htT0)
  have cSw := cS.2
  have hvj : w.v j0 ≤ w.v t :=
    hI.norm cSw (fun x hx => cSw.1 (hT0S hx)) (cSw.1 hjS) hjicl (w.nonneg t) hmax
  have hvt := hpos t (hT0T htT0)
  have hUu : Desingularization.LogRegularModels.IsUnitIn S u := by
    by_contra hn
    have h1 := (cSw.2 u hu).2.2 hn
    have h2 : w.v t = w.v u * w.v j0 := by rw [htu]; exact w.mul _ (cSw.1 hu) _ (cSw.1 hjS)
    nlinarith [w.nonneg u, w.nonneg j0]
  have hB0S : Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((R : Set K) ∪ (fun x => x / t) '' T0)) ≤ S := by
    refine normalization_le hB (Algebra.adjoin_le ?_) nS
    rintro z (hz | ⟨x, hx, rfl⟩)
    · exact hSR.1 hz
    · obtain ⟨u', hu', hxu⟩ := mem_spanIn_singleton_iff.1 (hT0j x hx)
      show x / t ∈ S
      have : x / t = u' * u⁻¹ := by rw [hxu, htu]; field_simp
      rw [this]
      exact mul_mem hu' hUu.2.2
  obtain ⟨Lp, ⟨hLs, hLd⟩, -⟩ := hB.centre lS hB0S
  obtain ⟨lL, hLoc⟩ := hB.spec_iff.1 hLs
  have nL : IsNormal Lp := isNormal_of_isLocalizationOf hB hI hLoc (isNormal_normalization hB _)
  have hjt := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogBlowupPoint.div_mem_normalization_adjoin_of_mem_integralClosureIdeal L htT0 ht0 (hsub j0 hj0)
  have hjtU : Desingularization.LogRegularModels.IsUnitIn S (j0 / t) := by
    have : j0 / t = u⁻¹ := by rw [htu]; field_simp
    rw [this]
    exact isUnitIn_inv hUu
  have hjtL := isUnitIn_of_dominates hLd (hLoc.1 hjt) hjtU
  have hAL : A ≤ Lp := by
    rw [hA]
    refine normalization_le hB (Algebra.adjoin_le ?_) nL
    rintro z (hz | ⟨f, hf, rfl⟩)
    · exact hLoc.1 (le_normalization _ (Algebra.subset_adjoin (Or.inl (dRR0.1 hz))))
    · show f / j0 ∈ Lp
      have : f / j0 = (f / t) * (j0 / t)⁻¹ := by field_simp
      rw [this]
      exact mul_mem (hLoc.1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogBlowupPoint.div_mem_normalization_adjoin_of_mem_integralClosureIdeal L htT0 ht0 (hsub f hf))) hjtL.2.2
  have hSL : S ∈ Desingularization.LogRegularModels.spec Lp := hB.mid (hA ▸ hSA) hAL hLd.1
  have e := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogBlowupPoint.eq_of_mem_spec_of_dominates L hSL hLd
  refine ⟨hSR, (fun x => x / t) '' T0, hT0f.image _, ?_, e ▸ hLs⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, hT (hT0T hx), t, hT (hT0T htT0), rfl⟩

end Desingularization.SemistableReduction.Cubes.LogBlowupPoint

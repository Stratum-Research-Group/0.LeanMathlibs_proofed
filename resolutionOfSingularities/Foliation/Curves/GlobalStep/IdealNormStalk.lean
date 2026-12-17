import Foliation.Curves.GlobalStep.OverlapPrincipalGenerators
import Foliation.Curves.GlobalStep.SecondBlowupInBModel
import Foliation.Curves.GlobalStep.IntegralClosureInclusion

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep Seeing

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem inorm_eq_of_stalk_eq [Desingularization.PerfectBaseField k] {V : Model k K} (hV : IsNormalVariety V) {I J : IdealSheaf k K} (hI : IsCoherentIdeal V I)
    (hJ : IsCoherentIdeal V J) {R : Subalgebra k K} (hR : R ∈ V) {w : SeminormPoint k K} (hc : w.HasCenter R) (h : I R = J R) :
    idealNorm V I w = idealNorm V J w := by
  obtain ⟨hsub, -, T, hTf, ⟨f, hfT, -⟩, hIT⟩ := (ChartProperties.idealSheafAxioms k).at_pt (isOpenIn_self hV) hI hR
  have hTR : T ⊆ R := fun x hx => hsub (hIT ▸ Submodule.subset_span hx)
  have hJT : J R = spanIn R T := h ▸ hIT
  obtain ⟨⟨g, hg, hgv⟩, hI2⟩ := (ChartProperties.valuationPointAxioms k).norm hV hR hc hTf ⟨f, hfT⟩ hTR hIT
  obtain ⟨⟨g', hg', hg'v⟩, hJ2⟩ := (ChartProperties.valuationPointAxioms k).norm hV hR hc hTf ⟨f, hfT⟩ hTR hJT
  apply le_antisymm
  · rw [hgv]; exact hJ2 g (hJT ▸ Submodule.subset_span hg)
  · rw [hg'v]; exact hI2 g' (hIT ▸ Submodule.subset_span hg')

end

section
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]
variable {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K}

theorem secondBlowupCentre_eq_spanIn_pow_on_overlap (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) (C : GluingDivisorData D X W β) {m' : ℕ} (hm' : C.IsSecondBlowupMultiple m')
    {R₀ R : Subalgebra k K} (hR₀ : R₀ ∈ C.blowupData.pairData.chiNonnegPart₀ ∩ C.blowupData.pairData.psiGePart 3) (hR : R ∈ C.blowupData.mergeBlowup) (hd : Dominates R R₀)
    {e : K} (he : C.deltaDiffIdeal R = spanIn R {e}) : C.secondBlowupCentre m' R = spanIn R {e ^ (m' / C.deltaDiffMult)} := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨hVχv, hV01v, hOv, hV01W, hV₀v, hVχW⟩ := overlap_isVariety_and_over hX hF C.blowupData hR
  have hRl : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hV01v hR
  have hR₀V : R₀ ∈ C.blowupData.pairData.structureSpace₀ := GluingDivisorData.chiNonnegPart₀_subset_structureSpace₀ _ hR₀.1
  have hR₀' : R₀ ∈ C.blowupData.pairData.chiOrPsiLeOnePart := Or.inl hR₀.1
  have hV₀'v : IsNormalVariety C.blowupData.pairData.chiOrPsiLeOnePart := GluingDivisorData.isVariety_V₀' hX hF C ⟨R₀, hR₀'⟩
  obtain ⟨φ, hφ0, -, hall⟩ := exists_generators_on_overlap hX hF C hR₀ hR hd
  obtain ⟨-, -, -, hc₁, hc₂⟩ := hall e he
  have he0 : e ≠ 0 := coherentIdeal_generator_ne_zero hV01v C.isDeltaDiffIdeal.2.1 hR he
  have hp : ∀ c : IdealSheaf k K, pullback C.blowupData.pairData.chiOrPsiLeOnePart (extendByUnitIdeal C.blowupData.pairData.chiNonnegPart₀ c) R = pullback C.blowupData.pairData.chiNonnegPart₀ c R := by
    intro c
    rw [pull_eq_spanIn hV₀'v _ hR₀' hRl hd, pull_eq_spanIn hVχv _ hR₀.1 hRl hd]
    unfold extendByUnitIdeal; rw [if_pos hR₀.1]
  have hp1 := (hp C.firstCentreIdeal).trans hc₁
  have hp2 := (hp C.secondCentreIdeal).trans hc₂
  obtain ⟨hm'0, q, hq⟩ := hm'
  have hm := GluingDivisorData.m_pos C
  have hN := C.isDeltaDiffIdeal.1
  have hq1 : m' / (C.tauMult * C.deltaDiffMult) = q := by rw [hq, Nat.mul_div_cancel_left _ (Nat.mul_pos hm hN)]
  have hq2 : m' / C.deltaDiffMult = C.tauMult * q := by
    rw [hq, mul_comm C.tauMult C.deltaDiffMult, mul_assoc, Nat.mul_div_cancel_left _ hN]
  have hq3 : m' / C.tauMult = C.deltaDiffMult * q := by rw [hq, mul_assoc, Nat.mul_div_cancel_left _ hm]
  have hOmH : C.defectIdeal m' R = spanIn R {e ^ (m' / C.deltaDiffMult)} := by
    have hx : ((e * φ ^ C.twistExp) ^ C.tauMult / (φ ^ C.tauMult) ^ C.twistExp) ^ q = e ^ (C.tauMult * q) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm C.twistExp C.tauMult, mul_div_assoc, div_self (pow_ne_zero _ hφ0), mul_one,
        ← pow_mul]
    rw [GluingDivisorData.defectIdeal_eq_spanIn C m' (pow_ne_zero _ hφ0) hp1 hp2, hq1, hq2, hx]
  obtain ⟨T, hT⟩ := GluingDivisorData.principal_Iτ C R₀ hR₀V
  have hOτ : C.tauPowIdeal m' R = spanIn R {T ^ (m' / C.tauMult)} := by
    show pullback C.blowupData.pairData.structureSpace₀ (powIdeal C.Iτ (m' / C.tauMult)) R = _
    rw [pull_eq_spanIn hV₀v _ hR₀V hRl hd, IdealExtension.powIdeal_eq_spanIn_pow hT, Seeing.spanIn_spanIn_of_le hd.1]
  have heff := pow_div_pow_mem_on_overlap hX hF C hR₀ hR hd T e hT he
  have hTe : T ^ (m' / C.tauMult) ∈ spanIn R {e ^ (m' / C.deltaDiffMult)} := by
    rw [GluingBlowupData.mem_spanIn_singleton]
    refine ⟨(T ^ C.deltaDiffMult / e ^ C.tauMult) ^ q, R.pow_mem heff q, ?_⟩
    rw [hq2, hq3, div_pow, ← pow_mul, ← pow_mul, pow_mul e C.tauMult q]
    field_simp
  show spanIn R (C.tauPowIdeal m' R ∪ C.defectIdeal m' R) = _
  rw [hOτ, hOmH]
  apply Set.Subset.antisymm
  · apply spanIn_subset_spanIn_singleton le_rfl
    rintro y (hy | hy)
    · rw [GluingBlowupData.mem_spanIn_singleton] at hy ⊢
      obtain ⟨r, hr, rfl⟩ := hy
      rw [GluingBlowupData.mem_spanIn_singleton] at hTe
      obtain ⟨s, hs, hs'⟩ := hTe
      exact ⟨r * s, R.mul_mem hr hs, by rw [hs']; ring⟩
    · exact hy
  · unfold spanIn
    exact Submodule.span_mono (fun z hz => Or.inr (Submodule.subset_span hz))

end

end Foliation.Curves.GlobalStep

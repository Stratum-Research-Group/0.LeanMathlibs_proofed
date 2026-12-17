import Foliation.AllRanks.Global.FieldCriterion.CosupportOverBInZ
import Foliation.AllRanks.Global.FieldCriterion.TransportOfGoodCovers
import Foliation.AllRanks.Global.LocalGoodness.ListedPieceCriteria
import Foliation.AllRanks.Global.InvariantIdeals.ReesValuativeCriterionProof
import Foliation.Compat.Families.PointsOfLocalization

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

section GenJ2

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem exists_mul_mem_ideal_span_of_mem_span_locAt {A : Subalgebra k L} {p : Ideal A} (hp : p.IsPrime) {S : Set L} (hSA : S ⊆ A) {x : L}
    (hx : x ∈ (Submodule.span (Desingularization.LogRegularModels.localizationAt A p) S : Set L)) :
    ∃ b : A, b ∉ p ∧ ∃ y ∈ Ideal.span {s : A | (s : L) ∈ S}, (y : L) = (b : L) * x := by
  have h1 : (1 : A) ∉ p := fun h => hp.ne_top ((Ideal.eq_top_iff_one p).2 h)
  induction hx using Submodule.span_induction with
  | mem x hx =>
    exact ⟨1, h1, ⟨x, hSA hx⟩, Ideal.subset_span hx, by simp⟩
  | zero => exact ⟨1, h1, 0, Ideal.zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨b1, hb1, y1, hy1, e1⟩ := hx
    obtain ⟨b2, hb2, y2, hy2, e2⟩ := hy
    refine ⟨b1 * b2, fun h => (hp.mem_or_mem h).elim hb1 hb2, b2 * y1 + b1 * y2,
      Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy1) (Ideal.mul_mem_left _ _ hy2), ?_⟩
    push_cast
    rw [e1, e2]; ring
  | smul r x _ hx =>
    obtain ⟨b, hb, y, hy, e⟩ := hx
    obtain ⟨a, c, hc, hrc⟩ := (Desingularization.SemistableReduction.BallFamilies.ZeroLocusPoints.mem_localizationAt_iff hp).1 r.2
    have hc0 : (c : L) ≠ 0 := fun h0 => hc (by
      have : c = 0 := Subtype.ext h0
      rw [this]; exact p.zero_mem)
    refine ⟨c * b, fun h => (hp.mem_or_mem h).elim hc hb, a * y, Ideal.mul_mem_left _ _ hy, ?_⟩
    rw [Subalgebra.smul_def]
    push_cast
    rw [e, hrc]
    simp only [smul_eq_mul]
    field_simp

theorem pow_mem_span_of_local {A : Subalgebra k L} {S : Set L} (hSA : S ⊆ A) {g : L} (hg : g ∈ A)
    (hloc : ∀ p : Ideal A, p.IsPrime → g ∈ radical (Desingularization.LogRegularModels.localizationAt A p) (spanIn (Desingularization.LogRegularModels.localizationAt A p) S)) :
    ∃ n : ℕ, (⟨g, hg⟩ : A) ^ n ∈ Ideal.span {s : A | (s : L) ∈ S} := by
  have key : (⟨g, hg⟩ : A) ∈ (Ideal.span {s : A | (s : L) ∈ S}).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro p ⟨hIp, hp⟩
    by_contra hgp
    obtain ⟨-, n, hn⟩ := hloc p hp
    have hn' : g ^ n ∈ (Submodule.span (Desingularization.LogRegularModels.localizationAt A p) S : Set L) := by
      have := hn
      rwa [Seeing.spanIn_spanIn_of_le le_rfl] at this
    obtain ⟨b, hb, y, hy, e⟩ := exists_mul_mem_ideal_span_of_mem_span_locAt hp hSA hn'
    have hyp : y ∈ p := hIp hy
    have hy' : y = b * (⟨g, hg⟩ : A) ^ n := Subtype.ext (by rw [e]; push_cast; rfl)
    rw [hy'] at hyp
    rcases hp.mem_or_mem hyp with h | h
    · exact hb h
    · exact hgp (hp.mem_of_pow_mem n h)
  exact key

end GenJ2

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem pow_mem_spanIn_sectionsOnPiece_of_isCosupportedIn {U : Model k K} {i : IdealSheaf k K} (hiU : IsCoherentIdeal U i) (hcZ : IsCosupportedIn U i (pullback X π))
    {A : Subalgebra k K} (hA : IsAffineChart A) (hAU : spec A ⊆ U) :
    ∀ f ∈ piGens K X π A, ∃ n : ℕ, f ^ n ∈ spanIn (Statement.mapToExtension K A) (InvariantIdeals.sectionsOnPiece K i A) := by
  obtain ⟨S, -, hSA, -, hSi⟩ := hiU A hA hAU
  rintro f ⟨g, hgA, hgall, rfl⟩
  have hloc : ∀ p : Ideal A, p.IsPrime → g ∈ radical (Desingularization.LogRegularModels.localizationAt A p) (spanIn (Desingularization.LogRegularModels.localizationAt A p) S) := by
    intro p hp
    have hR : Desingularization.LogRegularModels.localizationAt A p ∈ spec A := ⟨p, hp, rfl⟩
    have := hcZ _ (hAU hR) (hgall _ hR)
    rwa [hSi _ hR] at this
  obtain ⟨n, hn⟩ := pow_mem_span_of_local hSA hgA hloc
  refine ⟨n, ?_⟩
  have hmap : ∀ y ∈ Ideal.span {s : A | (s : K) ∈ S},
      (((y : A) : K) : E) ∈ (Submodule.span (Statement.mapToExtension K A) (InvariantIdeals.sectionsOnPiece K i A) : Set E) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem s hs =>
      apply Submodule.subset_span
      refine ⟨(s : K), s.2, fun R hR => ?_, rfl⟩
      rw [hSi R hR]
      exact Submodule.subset_span hs
    | zero => simp
    | add x y _ _ hx hy =>
      have := Submodule.add_mem _ hx hy
      simpa using this
    | smul a x _ hx =>
      have ha : (((a : A) : K) : E) ∈ Statement.mapToExtension K A := Subalgebra.mem_map.2 ⟨(a : K), a.2, rfl⟩
      have := Submodule.smul_mem (Submodule.span (Statement.mapToExtension K A) (InvariantIdeals.sectionsOnPiece K i A)) (⟨_, ha⟩ : Statement.mapToExtension K A) hx
      rw [Subalgebra.smul_def] at this
      simpa using this
  have := hmap _ hn
  show _ ∈ ((Submodule.span (Statement.mapToExtension K A) (InvariantIdeals.sectionsOnPiece K i A) : Submodule (Statement.mapToExtension K A) E) : Set E)
  simpa using this

def KummerChartIsEtaleChart : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K) (af : IdealSheaf k K)
    (Mb : DivisorList k K), ListedBlowupData K F X π ff V La af Mb →
    ∀ CS : Stages.ChartSystem k E K, IsKummerChartSystem K F X π ff V La af Mb CS →
      Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS →
    ∀ U : Model k K, IsOpenSubspace U (normalizedBlowup V af) → IsListedPiece ff U (listOnBlowup V La Mb) →
    ∀ (A : Subalgebra k K) (h : Fin (listOnBlowup V La Mb).length → K), IsTrivializedAffine U (listOnBlowup V La Mb) A h →
      Stages.IsEtaleChart K CS.toChartFamily (frameKummerChart ff A (listOnBlowup V La Mb) h)

def DerivationsPreserveReesValuations : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K) (af : IdealSheaf k K)
    (Mb : DivisorList k K), ListedBlowupData K F X π ff V La af Mb →
    ∀ CS : Stages.ChartSystem k E K, IsKummerChartSystem K F X π ff V La af Mb CS →
      Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS →
    ∀ S : Stages.ResolutionSequence k E K, IsResolutionOutput K F X π (normalizedBlowup V af) CS S →
    ∀ i : IdealSheaf k K, IsCoherentIdeal (normalizedBlowup V af) i → IsCosupportedIn (normalizedBlowup V af) i (pullback ff.model ff.β) → S.coarseSpace S.length = normalizedBlowup (normalizedBlowup V af) i →
    ∀ U : Model k K, IsOpenSubspace U (normalizedBlowup V af) → IsListedPiece ff U (listOnBlowup V La Mb) →
    ∀ (A : Subalgebra k K) (h : Fin (listOnBlowup V La Mb).length → K), IsTrivializedAffine U (listOnBlowup V La Mb) A h →
      Stages.IsEtaleChart K CS.toChartFamily (frameKummerChart ff A (listOnBlowup V La Mb) h) →
      InvariantIdeals.IsGoodAdmissibleCover K F (Statement.mapToExtension K A) (frameKummerChart ff A (listOnBlowup V La Mb) h) (piGens K X π A) →
    ∀ μ : AddValuation (InvariantIdeals.fractionFieldIn (frameKummerChart ff A (listOnBlowup V La Mb) h)) (WithTop ℤ),
      InvariantIdeals.IsReesValuation (frameKummerChart ff A (listOnBlowup V La Mb) h) (InvariantIdeals.sectionsOnPiece K i A) μ →
      InvariantIdeals.foliationLogDerivationExtensions K F (frameKummerChart ff A (listOnBlowup V La Mb) h) (piGens K X π A) ⊆
        InvariantIdeals.valuationLogDerivations (InvariantIdeals.fractionFieldIn (frameKummerChart ff A (listOnBlowup V La Mb) h)) μ

theorem isInvariant_of_derivationsPreserveReesValuations (hb : ListedPieceLocallyGoodCover K F X π) (hEt : KummerChartIsEtaleChart K F X π) (hRS : DerivationsPreserveReesValuations K F X π)
    (hS : FoliationSetting K F X π) (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K) (af : IdealSheaf k K)
    (Mb : DivisorList k K) (hD : ListedBlowupData K F X π ff V La af Mb) (CS : Stages.ChartSystem k E K)
    (hK : IsKummerChartSystem K F X π ff V La af Mb CS) (hCP : Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS)
    (S : Stages.ResolutionSequence k E K) (hSo : IsResolutionOutput K F X π (normalizedBlowup V af) CS S) :
    ∀ i : IdealSheaf k K, IsCoherentIdeal (normalizedBlowup V af) i → IsCosupportedIn (normalizedBlowup V af) i (pullback ff.model ff.β) → S.coarseSpace S.length = normalizedBlowup (normalizedBlowup V af) i →
      ∀ U : Model k K, IsOpenSubspace U (normalizedBlowup V af) → IsListedPiece ff U (listOnBlowup V La Mb) →
        InvariantIdeals.IsInvariantIdeal K F (pullback X π) U i := by
  intro i hi hic hYl U hU hLP
  have : CharZero k := hS.2.1
  have : IsAlgClosed k := hS.1
  have : IsAlgClosed E := hS.2.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hUt : ff.IsFrameOpen U := hLP.1.1
  have hiU : IsCoherentIdeal U i := fun A hA hAU => hi A hA (hAU.trans hU.1)
  have hicU : IsCosupportedIn U i (pullback ff.model ff.β) := fun R hR => hic R (hU.1 hR)
  have hcZ : IsCosupportedIn U i (pullback X π) := cosuppInZOfCosuppOverBoundary K F X π hS ff U i hUt hiU hicU
  refine ⟨hcZ, fun R hR => ?_⟩
  obtain ⟨A, h, hAh, hRA, hgc⟩ := hb hS ff U (listOnBlowup V La Mb) hLP R hR
  refine ⟨identityEtaleNbhd hAh.1 hAh.2.1, ⟨hRA, ?_⟩, frameKummerChart ff A (listOnBlowup V La Mb) h, hgc, ?_⟩
  · obtain ⟨p, hp, hRp⟩ := hRA
    let e : A ≃ₐ[k] Statement.mapToExtension K A := Subalgebra.equivMapOfInjective A K.val Subtype.val_injective
    refine ⟨p.comap e.symm.toRingEquiv.toRingHom, Ideal.IsPrime.comap _, fun b hb => ?_⟩
    have key : ∀ x : Statement.mapToExtension K A, (x : E) = (b : E) →
        (x ∈ p.comap e.symm.toRingEquiv.toRingHom ↔ b ∈ nonUnits R) := by
      intro x hx
      have hx' : e.symm x = ⟨b, hb⟩ := by
        apply e.injective
        rw [e.apply_symm_apply]
        exact Subtype.ext hx
      show e.symm x ∈ p ↔ b ∈ nonUnits R
      rw [hx', hRp]
      constructor
      · intro hbp
        exact ⟨Localizations.le_of_mem_spec ⟨p, hp, rfl⟩ hb, fun hU => (AwaySubalgebras.isUnitIn_localizationAt_iff hp ⟨b, hb⟩).1 hU hbp⟩
      · rintro ⟨-, hnU⟩
        by_contra hbp
        exact hnU ((AwaySubalgebras.isUnitIn_localizationAt_iff hp ⟨b, hb⟩).2 hbp)
    exact key _ rfl
  · have hcA : InvariantIdeals.sectionsOnPiece K i A ⊆ Statement.mapToExtension K A := by
      rintro x ⟨f, hf, -, rfl⟩
      exact Subalgebra.mem_map.2 ⟨f, hf, rfl⟩
    have hcr := InvariantIdeals.integralClosureStableIffRees k E K hS.2.2.2.1 F (Statement.mapToExtension K A) (frameKummerChart ff A (listOnBlowup V La Mb) h)
      (piGens K X π A) (hAh.1.1.map K.val) (le_fracE_of_isChart K hAh.1 le_rfl) (piGens_subset K X π A)
      (exists_ne_zero_mem_piGens_of_isChart hS ff hUt hAh.1 hAh.2.1) hgc (InvariantIdeals.sectionsOnPiece K i A) hcA
      (pow_mem_spanIn_sectionsOnPiece_of_isCosupportedIn K X π hiU hcZ hAh.1 hAh.2.1)
    exact hcr.2 fun μ hμ => hRS hS ff V La af Mb hD CS hK hCP S hSo i hi hic hYl U hU hLP A h hAh
      (hEt hS ff V La af Mb hD CS hK hCP U hU hLP A h hAh) hgc μ hμ

end Foliation.AllRanks.Global.FieldCriterion

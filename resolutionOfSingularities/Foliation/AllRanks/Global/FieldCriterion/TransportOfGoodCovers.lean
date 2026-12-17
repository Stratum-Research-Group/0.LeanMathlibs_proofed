import Foliation.AllRanks.Global.FieldCriterion.NonzeroSectionOnTrivialisedAffine
import Foliation.AllRanks.Global.FieldCriterion.EtaleSubalgebraLocalization

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness InvariantIdeals Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem toE_away (K : IntermediateField k E) (A : Subalgebra k K) (g : K) :
    Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A g) = awayIn (Statement.mapToExtension K A) (g : E) := by
  unfold Statement.mapToExtension Desingularization.SemistableReduction.BirationalAlgebra.away awayIn
  rw [AlgHom.map_adjoin, Set.image_union, Set.image_singleton, ← Subalgebra.coe_map, map_inv₀]
  rfl

theorem mem_toE {K : IntermediateField k E} {A : Subalgebra k K} {b : K} (hb : b ∈ A) : (b : E) ∈ Statement.mapToExtension K A :=
  Subalgebra.mem_map.2 ⟨b, hb, rfl⟩

theorem spanIn_piGens_eq_of_isChart_le {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K}
    {π : IdealSheaf k K} [Desingularization.PerfectBaseField k] (hS : FoliationSetting K F X π) (ff : FrameData K F X π) {V : Model k K}
    (hV : ff.IsFrameOpen V) {A A' : Subalgebra k K} (hA : IsAffineChart A) (hAV : spec A ⊆ V)
    (hAA' : A ≤ A') (hspec : spec A' ⊆ spec A) (C : Subalgebra k E) (hC : Statement.mapToExtension K A' ≤ C) :
    spanIn C (piGens K X π A') = spanIn C (piGens K X π A) := by
  obtain ⟨S, hSA, hSgen⟩ := piGens_coherent hS ff hV hA hAV
  have hSpi : ∀ s ∈ S, ((s : K) : E) ∈ piGens K X π A := fun s hs =>
    ⟨s, hSA hs, fun R hR => by rw [hSgen R hR]; exact Submodule.subset_span hs, rfl⟩
  apply Set.Subset.antisymm
  · show ((Submodule.span C (piGens K X π A') : Submodule C E) : Set E) ⊆
      (Submodule.span C (piGens K X π A) : Set E)
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro x ⟨g, hg, hgR, rfl⟩
    have hgS : g ∈ spanIn A' S :=
      (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).span_local.2 fun R hR => by rw [← hSgen R (hspec hR)]; exact hgR R hR
    have hgS' : g ∈ Submodule.span A' S := hgS
    refine Submodule.span_induction (p := fun y _ => ((y : K) : E) ∈ (Submodule.span C (piGens K X π A) : Set E))
      (fun y hy => Submodule.subset_span (hSpi y hy)) ?_ ?_ ?_ hgS'
    · simp
    · intro y z _ _ hy hz
      have := (Submodule.span C (piGens K X π A)).add_mem hy hz
      simpa using this
    · intro a y _ hy
      have haC : ((a : K) : E) ∈ C := hC ⟨(a : K), a.2, rfl⟩
      have := (Submodule.span C (piGens K X π A)).smul_mem (⟨((a : K) : E), haC⟩ : C) hy
      rw [Subalgebra.smul_def] at this ⊢
      simpa using this
  · show ((Submodule.span C (piGens K X π A) : Submodule C E) : Set E) ⊆
      (Submodule.span C (piGens K X π A') : Set E)
    apply Submodule.span_mono
    rintro x ⟨g, hg, hgR, rfl⟩
    exact ⟨g, hAA' hg, fun R hR => hgR R (hspec hR), rfl⟩

theorem le_fracE_of_isChart (K : IntermediateField k E) {B : Subalgebra k K} (hB : IsAffineChart B) {C : Subalgebra k E}
    (hBC : Statement.mapToExtension K B ≤ C) : K ≤ fractionFieldIn C := by
  intro y hy
  obtain ⟨a, ha, b, hb, -, hab⟩ := hB.2.1 ⟨y, hy⟩
  have : y = (a : E) / (b : E) := by
    have := congrArg (fun z : K => (z : E)) hab
    simpa using this
  rw [this]
  exact (fractionFieldIn C).div_mem (mem_fractionFieldIn_of_mem C (hBC (mem_toE ha))) (mem_fractionFieldIn_of_mem C (hBC (mem_toE hb)))

set_option maxHeartbeats 1600000 in

theorem goodCoverOfEtaleNbhd_of_etaleBaseChange (hL6d : EtaleBaseChangeGoodCoverStable.{u}) (K : IntermediateField k E)
    (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) : GoodCoverOfEtaleNbhd K F X π := by
  intro hS ff Sg La hL x hx A h hA hxA N hNx Bx hBx hfr
  haveI : IsAlgClosed k := hS.1
  haveI : CharZero k := hS.2.1
  haveI : IsAlgClosed E := hS.2.2.1
  have hKE : Algebra.IsAlgebraic K E := hS.2.2.2.1
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  obtain ⟨hxNB, q₀, hq₀, hq₀x⟩ := hNx

  obtain ⟨f, hfA, g, hgB, hfx, hgx, heq⟩ := hB.refine hA.1 N.isChart_piece hxA hxNB
  have hf0 : f ≠ 0 := hfx.2.1
  have hg0 : g ≠ 0 := hgx.2.1
  set gE : E := (g : E) with hgE
  have hgE0 : gE ≠ 0 := by
    rw [hgE]; exact fun h0 => hg0 (Subtype.val_injective (by simpa using h0))
  have hfE0 : (f : E) ≠ 0 := fun h0 => hf0 (Subtype.val_injective (by simpa using h0))
  have hgNB : gE ∈ Statement.mapToExtension K N.piece := mem_toE hgB
  have hgNA : gE ∈ N.etaleRing := N.piece_le_etaleRing hgNB
  set A₁ := awayIn N.etaleRing gE with hA₁
  have hEtN : IsEtaleOver (Statement.mapToExtension K N.piece) N.etaleRing := ⟨N.piece_le_etaleRing, N.etale⟩
  have hEt1 : IsEtaleOver N.etaleRing A₁ := isEtaleOver_awayIn_self N.etaleRing hgNA hgE0
  have hEt0 : IsEtaleOver (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A f)) A₁ := by
    rw [heq, toE_away]; exact isEtaleOver_awayIn hEtN hgNB hgE0
  have hEtA0 : IsEtaleOver (Statement.mapToExtension K A) (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A f)) := by
    rw [toE_away]; exact isEtaleOver_awayIn_self (Statement.mapToExtension K A) (mem_toE hfA) hfE0
  have hEtA : IsEtaleOver (Statement.mapToExtension K A) A₁ := isEtaleOver_trans hEtA0 hEt0

  have hA₁n : IsIntegrallyClosed A₁ := by
    letI := (Subalgebra.inclusion (KummerCharts.le_awayIn N.etaleRing gE)).toRingHom.toAlgebra
    haveI := KummerCharts.awayIn_isLocalization N.etaleRing gE hgNA hgE0
    haveI : IsIntegrallyClosed N.etaleRing := N.isIntegrallyClosed
    have hg0A : (⟨gE, hgNA⟩ : N.etaleRing) ≠ 0 := fun h0 => hgE0 (congrArg Subtype.val h0 :)
    exact isIntegrallyClosed_of_isLocalization A₁ (Submonoid.powers (⟨gE, hgNA⟩ : N.etaleRing))
      (powers_le_nonZeroDivisors_of_noZeroDivisors hg0A)
  have hAfg : (Statement.mapToExtension K A).FG := hA.1.1.map _
  have hA₁fg : A₁.FG := fg_of_isEtaleOver hAfg hEtA
  have hKA₁ : K ≤ fractionFieldIn A₁ := le_fracE_of_isChart K hA.1 hEtA.1

  have hprime : ∃ q : Ideal A₁, q.IsPrime ∧ ∀ b : K, b ∈ A → ∀ hb : (b : E) ∈ A₁,
      ((⟨b, hb⟩ : A₁) ∈ q ↔ b ∈ nonUnits x) := by
    letI iA : Algebra N.etaleRing A₁ := (Subalgebra.inclusion (KummerCharts.le_awayIn N.etaleRing gE)).toRingHom.toAlgebra
    haveI hloc := KummerCharts.awayIn_isLocalization N.etaleRing gE hgNA hgE0
    have hgq : (⟨gE, hgNA⟩ : N.etaleRing) ∉ q₀ := by
      intro hmem
      have := (hq₀x g hgB).1 hmem
      exact this.2 hgx
    have hdisj : Disjoint ((Submonoid.powers (⟨gE, hgNA⟩ : N.etaleRing) : Submonoid N.etaleRing) : Set N.etaleRing) (q₀ : Set N.etaleRing) := by
      refine Set.disjoint_left.2 ?_
      rintro y ⟨n, rfl⟩ hyq
      exact hgq (hq₀.mem_of_pow_mem n hyq)
    refine ⟨Ideal.map (algebraMap N.etaleRing A₁) q₀,
      IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (⟨gE, hgNA⟩ : N.etaleRing)) A₁ q₀ hq₀ hdisj, ?_⟩
    have hunder := IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers (⟨gE, hgNA⟩ : N.etaleRing)) A₁ hq₀ hdisj
    have hqP := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (⟨gE, hgNA⟩ : N.etaleRing)) A₁ q₀ hq₀ hdisj
    intro b hbA hb

    have hbA0 : b ∈ Desingularization.SemistableReduction.BirationalAlgebra.away A f := Algebra.subset_adjoin (Or.inl hbA)
    rw [heq] at hbA0
    obtain ⟨n, hn⟩ := (hB.mem_away hgB hg0).1 hbA0
    set c : K := g ^ n * b with hc
    have hcNA : (c : E) ∈ N.etaleRing := N.piece_le_etaleRing (mem_toE hn)
    have hxA' : A ≤ x := Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.le_of_mem_spec hxA
    have hxB' : N.piece ≤ x := Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.le_of_mem_spec hxNB
    have hbx : b ∈ x := hxA' hbA
    have hcx : c ∈ x := hxB' hn
    have hgxm : g ∈ x := hxB' hgB
    have hNonU : c ∈ nonUnits x ↔ b ∈ nonUnits x := by
      constructor
      · rintro ⟨-, hnc⟩
        exact ⟨hbx, fun hbU => hnc (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mul (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_pow hgx n) hbU)⟩
      · rintro ⟨-, hnb⟩
        refine ⟨hcx, fun hcU => hnb ?_⟩
        have hcU' : IsUnitIn x (b * g ^ n) := by rw [mul_comm]; exact hcU
        exact Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.of_mul_left hcU' hbx (pow_mem hgxm n)
    rw [← hNonU, ← hq₀x c hn]

    set gA : A₁ := algebraMap N.etaleRing A₁ ⟨gE, hgNA⟩
    have hcA : gA ^ n * (⟨(b : E), hb⟩ : A₁) = algebraMap N.etaleRing A₁ ⟨(c : E), hcNA⟩ := by
      apply Subtype.ext
      show (gE) ^ n * (b : E) = (c : E)
      rw [hc, hgE]; push_cast; rfl
    have hcq : algebraMap N.etaleRing A₁ ⟨(c : E), hcNA⟩ ∈ Ideal.map (algebraMap N.etaleRing A₁) q₀ ↔
        (⟨(c : E), hcNA⟩ : N.etaleRing) ∈ q₀ := by
      conv_rhs => rw [← hunder]
      rfl
    rw [← hcq, ← hcA]
    constructor
    · intro hbq
      exact Ideal.mul_mem_left _ _ hbq
    · intro hprod
      rcases hqP.mem_or_mem hprod with hgn | hbq
      · exfalso
        have hgA : gA ∈ Ideal.map (algebraMap N.etaleRing A₁) q₀ := hqP.mem_of_pow_mem n hgn
        have : (⟨gE, hgNA⟩ : N.etaleRing) ∈ q₀ := by
          rw [← hunder]; exact hgA
        exact hgq this
      · exact hbq

  have hNAfg : N.etaleRing.FG := fg_of_isEtaleOver (N.isChart_piece.1.map _) hEtN
  have hKNA : K ≤ fractionFieldIn N.etaleRing := le_fracE_of_isChart K N.isChart_piece N.piece_le_etaleRing
  have hPN : piGens K X π N.piece ⊆ N.etaleRing := fun y hy => N.piece_le_etaleRing (piGens_subset K X π N.piece hy)
  have hneN : ∃ f ∈ piGens K X π N.piece, f ≠ 0 := exists_ne_zero_mem_piGens_of_isChart hS ff hL.1 N.isChart_piece N.spec_piece_subset
  obtain ⟨-, hgood, -, -⟩ := hL6d k E K hKE F N.etaleRing Bx (piGens K X π N.piece) hNAfg hKNA hPN hneN hBx
    (piGens K X π N.piece) hPN (fun f hf => ⟨1, by rw [pow_one]; exact Submodule.subset_span hf⟩) A₁ hEt1 hA₁n
  set B₁ := InvariantIdeals.normalizationIn A₁ (fractionFieldIn A₁ ⊔ fractionFieldIn Bx) with hB₁
  have hA₁B₁ : A₁ ≤ B₁ := le_normalizationIn A₁ _ le_sup_left

  have hspan : ∀ C : Subalgebra k E, Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A f) ≤ C →
      spanIn C (piGens K X π N.piece) = spanIn C (piGens K X π A) := by
    intro C hC
    have hAle : A ≤ Desingularization.SemistableReduction.BirationalAlgebra.away A f := fun y hy => Algebra.subset_adjoin (Or.inl hy)
    have h1 := spanIn_piGens_eq_of_isChart_le hS ff hL.1 hA.1 hA.2.1 hAle (spec_away_le hA.1 hfA hf0) C hC
    have hBle : N.piece ≤ Desingularization.SemistableReduction.BirationalAlgebra.away N.piece g := fun y hy => Algebra.subset_adjoin (Or.inl hy)
    have h2 := spanIn_piGens_eq_of_isChart_le hS ff hL.1 N.isChart_piece N.spec_piece_subset hBle (spec_away_le N.isChart_piece hgB hg0) C (by rw [← heq]; exact hC)
    rw [← heq] at h2
    rw [← h2, h1]
  have hPA : piGens K X π A ⊆ A₁ := fun y hy => hEtA.1 (piGens_subset K X π A hy)
  have hPN₁ : piGens K X π N.piece ⊆ A₁ := fun y hy => hEt1.1 (hPN hy)
  have hgoodA := isGoodAdmissibleCover_congr_spanIn K F hPN₁ hPA (hspan A₁ hEt0.1) (hspan B₁ (hEt0.1.trans hA₁B₁)) hgood
  refine ⟨A₁, B₁, hEtA, hA₁n, hA₁fg, hKA₁, hprime, hgoodA, ?_⟩

  have hB₁L : fractionFieldIn B₁ ≤ fractionFieldIn A₁ ⊔ fractionFieldIn Bx := by
    unfold fractionFieldIn
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    exact (Algebra.mem_inf.1 hy).2
  have hNA₁ : fractionFieldIn N.etaleRing ≤ fractionFieldIn A₁ := by
    unfold fractionFieldIn
    exact IntermediateField.adjoin.mono _ _ _ hEt1.1
  refine hB₁L.trans (sup_le le_sup_left (hfr.trans (sup_le (hNA₁.trans le_sup_left) le_sup_right)))

theorem kummerChartGoodOfHenselianCover_of_descentSt (hL6d : EtaleBaseChangeGoodCoverStable.{u}) {K : IntermediateField k E} {F : Submodule K (Derivation k K K)}
    {X : Model k K} {π : IdealSheaf k K} (hNEB : NormalisationCommutesEtaleBaseChange k E) (hL5 : FinerCoverGood.{u})
    (hKD : TrivializedAffineKummerData K F X π) (hD : GoodKummerChartDescends K F X π) : KummerChartGoodOfHenselianCover K F X π :=
  kummerChartGoodOfHenselianCover_of_inputs (goodCoverOfEtaleNbhd_of_etaleBaseChange hL6d K F X π) hNEB hL5 hKD (piSectionNonzero K F X π) hD

end Foliation.AllRanks.Global.FieldCriterion

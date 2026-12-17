import Foliation.AllRanks.Global.FieldCriterion.PrimeSetsOfSubalgebras
import Foliation.AllRanks.Global.FieldCriterion.AutomorphismsExtendingEmbeddings
import Foliation.AllRanks.Global.Stages.IdealDescentAutomorphisms
import Foliation.AllRanks.Global.Stages.RootChartEtaleBaseChangeProof
import Foliation.AllRanks.Global.Stages.SystemChartLocalization
import Foliation.AllRanks.Global.Stages.IntegrallyClosedSubalgebra

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem exists_valuationSubring_dominating_prime {B : Subalgebra k E} {Q : Ideal B} (hQ : Q.IsPrime) :
    ∃ V : ValuationSubring E, (∀ b ∈ B, b ∈ V) ∧ ∀ b ∈ B, (b ∈ Stages.idealSet Q ↔ V.valuation b < 1) := by
  haveI : IsLocalRing (Desingularization.LogRegularModels.localizationAt B Q).toSubring := isLocalRing_localizationAt_toSubring hQ
  obtain ⟨V, hVle⟩ := LocalSubring.exists_le_valuationSubring (LocalSubring.mk (Desingularization.LogRegularModels.localizationAt B Q).toSubring)
  obtain ⟨hsub, hloc⟩ := (LocalSubring.le_def).1 hVle
  have hmem : ∀ x : E, x ∈ Desingularization.LogRegularModels.localizationAt B Q → x ∈ V := fun x hx => hsub hx
  have hBV : ∀ b ∈ B, b ∈ V := fun b hb => hmem b (InvariantIdeals.self_le_localizationAt B Q hb)
  refine ⟨V, hBV, fun b hb => ?_⟩
  have hbV : b ∈ V := hBV b hb
  have hle : V.valuation b ≤ 1 := (V.valuation_le_one_iff b).2 hbV
  constructor
  · intro hbQ
    refine lt_of_le_of_ne hle (fun h1 => ?_)
    have hU : IsUnit (⟨b, hbV⟩ : V) := (V.valuation_eq_one_iff ⟨b, hbV⟩).2 h1
    have hbL : b ∈ Desingularization.LogRegularModels.localizationAt B Q := InvariantIdeals.self_le_localizationAt B Q hb
    have hU' : IsUnit (⟨b, hbL⟩ : (Desingularization.LogRegularModels.localizationAt B Q).toSubring) := hloc.map_nonunit ⟨b, hbL⟩ hU
    obtain ⟨h0, hi⟩ := (isUnit_subring_iff_inv_mem hbL).1 hU'
    have hbQ' : (⟨b, hb⟩ : B) ∈ Q := (mem_idealSet_iff_mem_ideal Q hb).1 hbQ
    have hN := quotient_mem_nonUnits_localizationAt hQ (a := ⟨b, hb⟩) hbQ'
      (show (1 : B) ∉ Q from fun h => hQ.ne_top ((Ideal.eq_top_iff_one Q).2 h))
    simp only [OneMemClass.coe_one, div_one] at hN
    exact hN.2 ⟨hbL, h0, hi⟩
  · intro hlt
    by_contra hbQ
    have hbQ' : (⟨b, hb⟩ : B) ∉ Q := fun h => hbQ ((mem_idealSet_iff_mem_ideal Q hb).2 h)
    have hinv : b⁻¹ ∈ V := hmem _ (InvariantIdeals.inv_mem_localizationAt_of_not_mem ⟨b, hb⟩ hbQ')
    have hb0 : b ≠ 0 := fun h => hbQ' (by
      have : (⟨b, hb⟩ : B) = 0 := Subtype.ext h
      rw [this]; exact Q.zero_mem)
    have hU : IsUnit (⟨b, hbV⟩ : V) := by
      refine isUnit_iff_exists_inv.2 ⟨⟨b⁻¹, hinv⟩, Subtype.ext ?_⟩
      show b * b⁻¹ = 1
      exact mul_inv_cancel₀ hb0
    rw [(V.valuation_eq_one_iff ⟨b, hbV⟩).1 hU] at hlt
    exact lt_irrefl _ hlt

theorem isIntegral_mem_valuationSubring (V : ValuationSubring E) {C : Subalgebra k E} (hC : ∀ c ∈ C, c ∈ V) {x : E}
    (hx : IsIntegral C x) : x ∈ V := by
  obtain ⟨G, hG, hGx⟩ := hx
  exact Foliation.Curves.LocalToGlobal.mem_valuationSubring_of_aeval_eq_zero_of_monic (V := V) hC hG (by rw [Polynomial.aeval_def]; exact hGx)

theorem normE_subset_valuationSubring (V : ValuationSubring E) {C : Subalgebra k E} (hC : ∀ c ∈ C, c ∈ V) :
    ∀ x ∈ Stages.normE C, x ∈ V := fun x hx => isIntegral_mem_valuationSubring V hC hx.1

end Foliation.AllRanks.Global.FieldCriterion

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem autImage_eq_self_of_fixes {K : IntermediateField k E} (τ : E ≃ₐ[K] E) {B : Subalgebra k E} (h : ∀ b ∈ B, τ b = b) :
    Stages.autImage K τ B = B := by
  ext x
  constructor
  · rintro ⟨b, hb, rfl⟩
    show τ b ∈ B
    rw [h b hb]; exact hb
  · intro hx
    exact ⟨x, hx, h x hx⟩

theorem autImage_toE_eq_self (K : IntermediateField k E) (τ : E ≃ₐ[K] E) (B : Subalgebra k K) :
    Stages.autImage K τ (Statement.mapToExtension K B) = Statement.mapToExtension K B :=
  autImage_eq_self_of_fixes τ (fun b hb => by
    obtain ⟨a, -, rfl⟩ := hb
    exact τ.commutes a)

theorem isNormalDomE_awayE_of_ne_zero {B : Subalgebra k E} (hB : Stages.IsNormalDomE B) {g : E} (hg : g ∈ B) (hg0 : g ≠ 0) :
    Stages.IsNormalDomE (Stages.awayE B g) :=
  ⟨Stages.fg_of_isEtaleOver hB.1 (Stages.isEtaleOver_awayE B g hg hg0),
    Stages.isIntClosedInFracE_awayE (Stages.isIntClosedInFracE_of_normal hB) hg hg0⟩

theorem adjoin_subset_valuationSubring (V : ValuationSubring E) {B₀ : Subalgebra k E} (hB₀ : ∀ b ∈ B₀, b ∈ V) {T : Set E}
    (hT : ∀ t ∈ T, t ∈ V) : ∀ x ∈ Algebra.adjoin k T, x ∈ V := by
  let V' : Subalgebra k E :=
    { V.toSubring with algebraMap_mem' := fun c => hB₀ _ (B₀.algebraMap_mem c) }
  have h : Algebra.adjoin k T ≤ V' := Algebra.adjoin_le (fun t ht => hT t ht)
  exact fun x hx => h hx

theorem isIntegral_of_mem_normE_of_le {C T : Subalgebra k E} (hCT : C ≤ T) {x : E} (hx : x ∈ Stages.normE C) :
    IsIntegral T x :=
  Stages.EtaleBaseChange.isIntegral_trans_of_subalgebra C (fun c hc => by
    show IsIntegral T (algebraMap T E ⟨c, hCT hc⟩)
    exact isIntegral_algebraMap) hx.1

theorem normE_subset_adjoin_union {C : Subalgebra k E} {L : IntermediateField k E} {D : Set E}
    (hC : C ≤ (IntermediateField.adjoin k ((L : Set E) ∪ D)).toSubalgebra) :
    ∀ x ∈ Stages.normE C, x ∈ IntermediateField.adjoin k ((L : Set E) ∪ D) := by
  intro x hx
  have h2 : IntermediateField.adjoin k (C : Set E) ≤ IntermediateField.adjoin k ((L : Set E) ∪ D) :=
    IntermediateField.adjoin_le_iff.2 (fun c hc => hC hc)
  exact h2 hx.2

theorem isEtaleInclusion_normE_compositum {B C D : Subalgebra k E} (hC : Stages.IsNormalDomE C) (hBC : B ≤ C) (hBD : B ≤ D)
    (hEt : Stages.EtaleBaseChange.IsEtaleInclusion hBD) :
    ∃ h : C ≤ Stages.normE (Algebra.adjoin k ((C : Set E) ∪ D)), Stages.EtaleBaseChange.IsEtaleInclusion h := by
  set C' := Algebra.adjoin k ((C : Set E) ∪ D) with hC'
  have hCC' : C ≤ C' := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hDC' : D ≤ C' := fun x hx => Algebra.subset_adjoin (Or.inr hx)
  have hND : C ≤ Stages.normE C' := hCC'.trans (Stages.subalgebra_le_normE C')
  refine ⟨hND, Stages.EtaleBaseChange.isEtaleInclusion_of_integral_compositum B C D (Stages.normE C') (IntermediateField.adjoin k (C : Set E)) hBC hBD hEt
    (fun x hx => IntermediateField.subset_adjoin k _ hx) ?_ hND (hDC'.trans (Stages.subalgebra_le_normE C'))
    (fun T hCT hDT x hx => isIntegral_of_mem_normE_of_le (Algebra.adjoin_le (Set.union_subset hCT hDT)) hx) ?_⟩
  · intro x hx hint
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := Curves.LocalToGlobal.exists_div_of_mem_adjoin_subalgebra C hx
    exact hC.2 _ ⟨a, ha, b, hb, hb0, rfl⟩ hint
  · refine normE_subset_adjoin_union (Algebra.adjoin_le (Set.union_subset ?_ ?_))
    · intro x hx
      exact IntermediateField.subset_adjoin k _ (Or.inl (IntermediateField.subset_adjoin k _ hx))
    · intro x hx
      exact IntermediateField.subset_adjoin k _ (Or.inr hx)

variable (K : IntermediateField k E) (X : Model k K) (π : IdealSheaf k K)

theorem compatibleNbhdTransport_holds : CompatibleNbhdTransport K X π := by
  intro hk h0 hE halg hX Y Y' cI hYW hcI hY' y y' hy hy' hdom Bi P hBin hP hKBi hloP hz N B'' Q'' hNy hQ''
    hBiB'' hNB'' htrP'' hEt'' htrN'' B₁ Q₁ hQ₁ hBiB₁ htrP₁ hlo₁ N₀ B₀ Q₀ hc0
  haveI : CharZero k := h0
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  haveI : IsAlgClosed E := hE
  obtain ⟨hN₀y', hQ₀p, hB₁B₀, hN₀B₀, hB₀n, htr₀, hEt₀, htrN₀⟩ := hc0
  obtain ⟨V, hB₀V, hQ₀V⟩ := exists_valuationSubring_dominating_prime hQ₀p
  have hBiB₀ : Bi ≤ B₀ := hBiB₁.trans hB₁B₀
  have hBiV : ∀ b ∈ Bi, b ∈ V := fun b hb => hB₀V b (hBiB₀ hb)
  have hmBi : ∀ b ∈ Bi, V.valuation b < 1 → b ∈ Stages.idealSet Q'' := by
    intro b hb hv
    have h1 : b ∈ Stages.idealSet Q₀ := (hQ₀V b (hBiB₀ hb)).2 hv
    have h2 : b ∈ Stages.idealSet Q₁ := by rw [← htr₀]; exact ⟨h1, hBiB₁ hb⟩
    have h3 : b ∈ Stages.idealSet P := by rw [← htrP₁]; exact ⟨h2, hb⟩
    rw [← htrP''] at h3; exact h3.1

  obtain ⟨-, g, hgB'', hgQ'', hEtS⟩ := hEt''
  have hg0 : g ≠ 0 := by
    rintro rfl; exact hgQ'' (Stages.zero_mem_idealSet Q'')
  obtain ⟨hBiS, hEtBiS⟩ := hEtS
  letI iBiS : Algebra Bi (Stages.awayE B'' g) := (Subalgebra.inclusion hBiS).toRingHom.toAlgebra
  haveI : Algebra.Etale Bi (Stages.awayE B'' g) := hEtBiS
  have hgQ''' : (⟨g, hgB''⟩ : B'') ∉ Q'' := fun h => hgQ'' ⟨_, h, rfl⟩
  obtain ⟨hq, hqiff⟩ := InvariantIdeals.isPrime_map_awayIn Q'' hQ'' hgB'' hg0 hgQ'''
  letI iB''S : Algebra B'' (Stages.awayE B'' g) := (Subalgebra.inclusion (KummerCharts.le_awayIn B'' g)).toRingHom.toAlgebra
  set q : Ideal (Stages.awayE B'' g) := Ideal.map (algebraMap B'' (Stages.awayE B'' g)) Q'' with hqdef
  haveI : q.IsPrime := hq
  let φ : Bi →+* V :=
    { toFun := fun b => ⟨b, hBiV b b.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  have hφq : ∀ r : Bi, φ r ∈ IsLocalRing.maximalIdeal V → algebraMap Bi (Stages.awayE B'' g) r ∈ q := by
    intro r hr
    have hv : V.valuation (r : E) < 1 := (V.valuation_lt_one_iff (φ r)).1 hr
    have hrQ := hmBi r r.2 hv
    have hrB'' : (r : E) ∈ B'' := hBiB'' r.2
    have h1 := hqiff (algebraMap Bi (Stages.awayE B'' g) r) 0 (by rw [pow_zero, one_mul]; exact hrB'')
    simp only [pow_zero, one_mul] at h1
    refine h1.2 ?_
    exact (mem_idealSet_iff_mem_ideal Q'' hrB'').1 hrQ
  obtain ⟨ψ, hψ⟩ := exists_lift_to_valuationRing_of_etale V φ q hφq
  let j : Stages.awayE B'' g →+* E := V.subtype.comp ψ
  have hj : ∀ r : E, ∀ hr : r ∈ Bi, j ⟨r, hBiS hr⟩ = r := by
    intro r hr
    have := hψ ⟨r, hr⟩
    show ((ψ (algebraMap Bi (Stages.awayE B'' g) ⟨r, hr⟩) : V) : E) = r
    rw [this]; rfl
  obtain ⟨τ, hτfix, hτj⟩ := exists_algEquiv_extending_ringHom K hE halg Bi (Stages.awayE B'' g) hBiS hKBi j hj
  have hτV : ∀ s ∈ Stages.awayE B'' g, τ s ∈ V := by
    intro s hs
    rw [show s = ((⟨s, hs⟩ : Stages.awayE B'' g) : E) from rfl, hτj]
    exact (ψ ⟨s, hs⟩).2

  have hNBy' : N.piece ≤ y' := (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.le_of_mem_spec hNy.1).trans hdom.1
  obtain ⟨g', hg'B, hg'U, hNBle⟩ := Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.exists_le_away_of_fg hN₀y'.1 N.isChart_piece.1 hNBy'
  have hg'0 : g' ≠ 0 := hg'U.2.1
  have hg'E0 : (g' : E) ≠ 0 := by exact_mod_cast hg'0
  have hg'A : (g' : E) ∈ N₀.etaleRing := N₀.piece_le_etaleRing (mem_toE hg'B)
  have hg'B₀ : (g' : E) ∈ B₀ := hN₀B₀ hg'A
  have hg'Q₀ : (g' : E) ∉ Stages.idealSet Q₀ := fun h => ((htrN₀ g' hg'B).1 h).2 hg'U
  have hg'v : V.valuation (g' : E) = 1 := by
    have hle := (V.valuation_le_one_iff (g' : E)).2 (hB₀V _ hg'B₀)
    have hnlt : ¬ V.valuation (g' : E) < 1 := fun h => hg'Q₀ ((hQ₀V _ hg'B₀).2 h)
    exact le_antisymm hle (not_lt.1 hnlt)
  have hg'iV : (g' : E)⁻¹ ∈ V := by
    rw [← V.valuation_le_one_iff, map_inv₀, hg'v, inv_one]

  have hch := Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isChart_away_and_spec_away_eq N₀.isChart_piece hg'B hg'0
  have hEt1 : InvariantIdeals.IsEtaleOver (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away N₀.piece g')) (Stages.awayE N₀.etaleRing (g' : E)) := by
    rw [toE_away K N₀.piece g']
    exact isEtaleOver_awayIn ⟨N₀.piece_le_etaleRing, N₀.etale⟩ (mem_toE hg'B) hg'E0
  have hN₀An : Stages.IsNormalDomE N₀.etaleRing := isNormalDomE_of_isIntegrallyClosed_of_fg N₀.etaleRing (InvariantIdeals.etaleNeighborhood_fg N₀) N₀.isIntegrallyClosed
  have hA1n := isNormalDomE_awayE_of_ne_zero hN₀An hg'A hg'E0
  have hNBA1 : Statement.mapToExtension K N.piece ≤ Stages.awayE N₀.etaleRing (g' : E) := by
    refine (Subalgebra.map_mono hNBle).trans ?_
    exact hEt1.1
  have hEtCg : Stages.IsEtaleOver (Statement.mapToExtension K N.piece) (Stages.autImage K τ N.etaleRing) := by
    have e := Foliation.AllRanks.Global.Stages.IdealDescent.isEtaleOver_autImage τ (⟨N.piece_le_etaleRing, N.etale⟩ : Stages.IsEtaleOver (Statement.mapToExtension K N.piece) N.etaleRing)
    rwa [autImage_toE_eq_self] at e
  obtain ⟨hBCg, hEtI⟩ := hEtCg
  obtain ⟨hND, hEtDn⟩ := isEtaleInclusion_normE_compositum hA1n hNBA1 hBCg hEtI
  set Dn := Stages.normE (Algebra.adjoin k ((Stages.awayE N₀.etaleRing (g' : E) : Set E) ∪ Stages.autImage K τ N.etaleRing))
    with hDndef
  have hDnn : Stages.IsNormalDomE Dn :=
    ⟨Stages.fg_of_isEtaleOver hA1n.1 ⟨hND, hEtDn⟩, Stages.isIntClosedInFracE_normE _⟩
  obtain ⟨hle', hEt'⟩ := Stages.isEtaleOver_trans ⟨hEt1.1, hEt1.2⟩ ⟨hND, hEtDn⟩
  let N' : InvariantIdeals.EtaleNeighborhood K Y' :=
    { piece := Desingularization.SemistableReduction.BirationalAlgebra.away N₀.piece g'
      etaleRing := Dn
      isChart_piece := hch.1
      spec_piece_subset := fun R' hR' => by
        rw [hch.2] at hR'
        exact N₀.spec_piece_subset hR'.1
      piece_le_etaleRing := hle'
      etale := hEt'
      isIntegrallyClosed := Stages.isIntegrallyClosed_of_isNormalDomE Dn hDnn }

  have hB0'n := isNormalDomE_awayE_of_ne_zero hB₀n hg'B₀ hg'E0
  have hBiB0' : Bi ≤ Stages.awayE B₀ (g' : E) := hBiB₀.trans (Stages.subalgebra_le_awayE B₀ _)
  have hEtCS : Stages.IsEtaleOver Bi (Stages.autImage K τ (Stages.awayE B'' g)) := by
    have e := Foliation.AllRanks.Global.Stages.IdealDescent.isEtaleOver_autImage τ (⟨hBiS, hEtBiS⟩ : Stages.IsEtaleOver Bi (Stages.awayE B'' g))
    rwa [autImage_eq_self_of_fixes τ (fun b hb => hτfix b (IntermediateField.subset_adjoin k _ hb))] at e
  obtain ⟨hBiCS, hEtICS⟩ := hEtCS
  obtain ⟨hB0'B₃, hEtB₃⟩ := isEtaleInclusion_normE_compositum hB0'n hBiB0' hBiCS hEtICS
  set B₃ := Stages.normE (Algebra.adjoin k ((Stages.awayE B₀ (g' : E) : Set E) ∪
    Stages.autImage K τ (Stages.awayE B'' g))) with hB₃def
  have hB₃n : Stages.IsNormalDomE B₃ :=
    ⟨Stages.fg_of_isEtaleOver hB0'n.1 ⟨hB0'B₃, hEtB₃⟩, Stages.isIntClosedInFracE_normE _⟩
  have hB0'V : ∀ x ∈ Stages.awayE B₀ (g' : E), x ∈ V :=
    adjoin_subset_valuationSubring V hB₀V (fun t ht => by
      rcases ht with ht | ht
      · exact hB₀V t ht
      · rw [Set.mem_singleton_iff] at ht; rw [ht]; exact hg'iV)
  have hCSV : ∀ x ∈ Stages.autImage K τ (Stages.awayE B'' g), x ∈ V := by
    rintro _ ⟨s, hs, rfl⟩
    exact hτV s hs
  have hB₃V : ∀ x ∈ B₃, x ∈ V :=
    normE_subset_valuationSubring V (adjoin_subset_valuationSubring V hB₀V (fun t ht => by
      rcases ht with ht | ht
      · exact hB0'V t ht
      · exact hCSV t ht))
  let ι₃ : B₃ →+* V :=
    { toFun := fun x => ⟨x, hB₃V x x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  let Q₃ : Ideal B₃ := (IsLocalRing.maximalIdeal V).comap ι₃
  have hQ₃p : Q₃.IsPrime := Ideal.IsPrime.comap ι₃
  have hpsQ₃ : ∀ x : E, ∀ hx : x ∈ B₃, (x ∈ Stages.idealSet Q₃ ↔ V.valuation x < 1) := by
    intro x hx
    rw [mem_idealSet_iff_mem_ideal Q₃ hx]
    exact V.valuation_lt_one_iff (ι₃ ⟨x, hx⟩)
  have hB₀B₃ : B₀ ≤ B₃ := (Stages.subalgebra_le_awayE B₀ _).trans hB0'B₃
  have htr₃ : Stages.idealSet Q₃ ∩ (B₀ : Set E) = Stages.idealSet Q₀ := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      exact (hQ₀V x h2).2 ((hpsQ₃ x (hB₀B₃ h2)).1 h1)
    · intro h
      have hx : x ∈ B₀ := mem_subalgebra_of_mem_idealSet Q₀ h
      exact ⟨(hpsQ₃ x (hB₀B₃ hx)).2 ((hQ₀V x hx).1 h), hx⟩
  have hsub₁ : (B₁ : Set E) ⊆ (B₀ : Set E) := hB₁B₀
  have htr₃₁ : Stages.idealSet Q₃ ∩ (B₁ : Set E) = Stages.idealSet Q₁ := by
    rw [← htr₀, ← htr₃, Set.inter_assoc, Set.inter_eq_right.2 hsub₁]
  have h1Q₃ : (1 : E) ∉ Stages.idealSet Q₃ := by
    rw [hpsQ₃ 1 B₃.one_mem, map_one]; exact lt_irrefl _
  have hEtB₀B₃ : Stages.IsEtaleOverAt B₀ B₃ (Stages.idealSet Q₃) := by
    refine ⟨hB₀B₃, 1, B₃.one_mem, h1Q₃, ?_⟩
    rw [Stages.awayE_one]
    exact Stages.isEtaleOver_trans (Stages.isEtaleOver_awayE B₀ _ hg'B₀ hg'E0) ⟨hB0'B₃, hEtB₃⟩
  have hN'B₃ : N'.etaleRing ≤ B₃ :=
    Stages.normE_mono (Algebra.adjoin_mono (Set.union_subset_union
      (show (Stages.awayE N₀.etaleRing (g' : E) : Set E) ⊆ Stages.awayE B₀ (g' : E) from
        Stages.CentreLocus.awayE_mono hN₀B₀ _)
      (show (Stages.autImage K τ N.etaleRing : Set E) ⊆ Stages.autImage K τ (Stages.awayE B'' g) from
        Subalgebra.map_mono (hNB''.trans (Stages.subalgebra_le_awayE B'' g)))))

  have htrN' : ∀ b : K, b ∈ N'.piece → (((b : K) : E) ∈ Stages.idealSet Q₃ ↔ b ∈ nonUnits y') := by
    intro b hb
    obtain ⟨m, hm⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.mem_away_iff hg'B hg'0).1 hb
    have hy'B' : y' ∈ spec (Desingularization.SemistableReduction.BirationalAlgebra.away N₀.piece g') := by rw [hch.2]; exact ⟨hN₀y'.1, hg'U⟩
    have hby' : b ∈ y' := Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.le_of_mem_spec hy'B' hb
    have hbE : ((b : K) : E) ∈ B₃ := hN'B₃ (hle' (mem_toE hb))
    have hmE : ((g' ^ m * b : K) : E) ∈ B₀ := hN₀B₀ (N₀.piece_le_etaleRing (mem_toE hm))
    have hcast : ((g' ^ m * b : K) : E) = (g' : E) ^ m * ((b : K) : E) := by simp
    have hval : V.valuation ((g' ^ m * b : K) : E) = V.valuation ((b : K) : E) := by
      rw [hcast, map_mul, map_pow, hg'v, one_pow, one_mul]
    rw [hpsQ₃ _ hbE, ← hval, ← hQ₀V _ hmE, htrN₀ _ hm, InvariantIdeals.pow_mul_mem_nonUnits_iff hg'U hby' m]
  refine ⟨τ, hτfix, N', B₃, Q₃, ⟨?_, hQ₃p, hB₁B₀.trans hB₀B₃, hN'B₃, hB₃n, htr₃₁,
    isEtaleOverAt_trans hQ₃p htr₃ hEt₀ hEtB₀B₃, htrN'⟩, ?_, ?_⟩
  · refine ⟨by rw [hch.2]; exact ⟨hN₀y'.1, hg'U⟩, Q₃.comap (Subalgebra.inclusion hN'B₃), Ideal.IsPrime.comap _, ?_⟩
    intro b hb
    rw [Ideal.mem_comap]
    have := htrN' b hb
    rw [mem_idealSet_iff_mem_ideal Q₃ (hN'B₃ (hle' (mem_toE hb)))] at this
    exact this
  · exact IntermediateField.adjoin.mono k _ _ (fun z hz =>
      hND (Stages.subalgebra_le_awayE N₀.etaleRing _ hz))
  · intro z hz
    have hmap : (InvariantIdeals.fractionFieldIn N.etaleRing).map (τ.toAlgHom.restrictScalars k) ≤ InvariantIdeals.fractionFieldIn N'.etaleRing := by
      unfold InvariantIdeals.fractionFieldIn
      rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
      rintro _ ⟨a, ha, rfl⟩
      refine IntermediateField.subset_adjoin k _ ?_
      show τ a ∈ Dn
      exact Stages.subalgebra_le_normE _ (Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩))
    exact hmap ⟨z, hz, rfl⟩

end Foliation.AllRanks.Global.FieldCriterion

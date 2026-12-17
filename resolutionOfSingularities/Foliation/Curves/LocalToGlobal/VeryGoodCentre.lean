import Foliation.Curves.LocalToGlobal.DerivationIntegralExtension
import Foliation.Curves.LocalToGlobal.VeryGoodCentreStatement
import Foliation.Curves.LocalToGlobal.RegularParamsIndependence

universe u

namespace Foliation.Curves.LocalToGlobal

open LocalToGlobal StrictHenselianSetting

open Local.Derivations Local.ThickTowers Local.BoundedCase IsLocalRing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

section

variable {S : StrictHenselianSetting k Ω E}

theorem rootsAtCenter_inl (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) (i : Fin S.frame.valueRank) : S.rootsAtCenter c M (.inl i) = S.chartMonomialCoord c i := rfl

theorem rootsAtCenter_inr (hS : S.IsStandard) (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) (j : Fin S.numRoots) :
    S.rootsAtCenter c M (.inr j) = S.scaledParam M ⟨j, lt_of_lt_of_le j.2 hS.numRoots_le⟩ := by
  show (if h : (j : ℕ) < S.dim then S.scaledParam M ⟨j, h⟩ else 0) = _
  rw [dif_pos (lt_of_lt_of_le j.2 hS.numRoots_le)]

theorem veryGoodSubfield_le_kummerExtension (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ}
    (hM : ∀ i, M i ∈ c.lattice) : ∀ x ∈ S.veryGoodSubfield c M, x ∈ S.kummerExtension c := by
  have : S.veryGoodSubfield c M ≤ S.kummerExtension c := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro x (⟨(i | j), rfl⟩ | hx)
    · exact chartMonomialCoord_mem_kummerExtension c i
    · rw [rootsAtCenter_inr hS]; exact omega_mem_kummerExtension hS h1 hc hM _
    · exact IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl (Or.inl hx)))
  exact fun x hx => this hx

theorem rootsAtCenter_mem_veryGoodSubfield (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) (i) : S.rootsAtCenter c M i ∈ S.veryGoodSubfield c M :=
  IntermediateField.subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)

theorem mem_veryGoodRing_iff {c : TowerChart S.frame S.extendedTower} {M : Fin S.dim → ℝ} {x : E} :
    x ∈ S.veryGoodRing c M ↔ x ∈ S.chartInterKummer c M ∧ x ∈ S.veryGoodSubfield c M := Iff.rfl

theorem isNonunitIn_of_norm_ev_lt_one (hS : S.IsStandard) (hL2 : ValuationRingPreimageHenselian S) (hD5 : ChartScaledHenselizationIsRegular S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M i ∈ c.lattice) {z : E} (hz : z ∈ S.chartScaledHenselization c M)
    (hlt : ‖S.residueEval z‖ < 1) (T : Set E) (hT : T ⊆ S.chartScaledHenselization c M) : Statement.CompleteModels.IsNonunitIn T z := by
  by_cases h0 : z = 0
  · exact Or.inl h0
  right
  intro hi
  have hOsh := henselRing_le_Osh hS hL2 hD5 hc hM
  have he := hS.residueEval_mul _ (hOsh hz) _ (hOsh (hT hi))
  rw [mul_inv_cancel₀ h0, ev_one_of_isStandard hS] at he
  have h1' : ‖S.residueEval z⁻¹‖ ≤ 1 := norm_ev_le_one_of_mem_henselRing hS hL2 hD5 hc hM (hT hi)
  have : (1 : ℝ) = ‖S.residueEval z‖ * ‖S.residueEval z⁻¹‖ := by rw [← norm_mul, ← he, norm_one]
  nlinarith [norm_nonneg (S.residueEval z), norm_nonneg (S.residueEval z⁻¹)]

theorem norm_ev_chartMonomialCoord_lt_one (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) (i : Fin S.frame.valueRank) :
    ‖S.residueEval (S.chartMonomialCoord c i)‖ < 1 := by
  have hγQ := hc.isBaseChart.exponent_mem i
  rw [show S.chartMonomialCoord c i = S.residueEvalInv (S.frame.valuePow (c.exponent i)) from rfl, (up_mem_liftFieldAlgClosure_and_ev_up h1 (hS.frame_standard.2.valuePow_mem _ hγQ)).2]
  have hv := hS.frame_standard.2.addValReal_valuePow _ hγQ
  have hpos := hc.isBaseChart.exponent_pos i
  have hne := hS.frame_standard.2.valuePow_ne_zero _ hγQ
  unfold addValReal at hv
  have hn : 0 < ‖S.frame.valuePow (c.exponent i)‖ := norm_pos_iff.2 hne
  have : Real.log ‖S.frame.valuePow (c.exponent i)‖ < 0 := by linarith
  exact (Real.log_neg_iff hn).1 this

theorem hasGoodParametersAtCenter_holds (hS : S.IsStandard) {Ch : ExpansionChoices S} (hOK : Ch.IsValid) (h1 : CoefficientFieldLifts S) (hL2 : ValuationRingPreimageHenselian S)
    (hL4 : ScaledHenselizationPassesDown S) (hD5 : ChartScaledHenselizationIsRegular S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (h5 : BaseMonomialMembership S.residueField S.frame) (hin : ChartRingIndEtaleOverRegularLocal S Ch)
    (hB3 : ScaledDerivationIsGood S Ch) (hVG : VeryGoodCentreInput S Ch)
    (hE28 : Algebra.FaithfullyFlatLocalIndEtaleOverEssentiallyEtale.{u}) (hE28n : Algebra.EssentiallyEtaleOverNormalIsNormal.{u}) (hE28r : Algebra.EssentiallyEtaleOverRegularIsRegular.{u})
    (hE29 : Algebra.UnramifiedOverNormalIsEssentiallyEtale.{u}) (hE30 : Algebra.UnramifiedIffLeInertiaField.{u})
    {Cq : Ω → ℝ} (hCq : S.IsCentreBoundAdmissible Cq) {c : TowerChart S.frame S.extendedTower} {s0 M γT : ℝ}
    (hCM : S.IsScaleChoice Ch Cq c s0 M γT) (hMB : S.ChartMeetsRequirements Ch Cq c s0 M γT) (hC4 : S.ParamResiduesZeroAndResidueDerivationNeZero → S.HasGoodResidueDerivation c γT)
    (hμ : ∀ ζ : Ω, ζ ^ S.kummerDegree c = 1 → ζ ∈ c.residueField) : S.HasGoodParametersAtCenter Ch c (S.scaleExponent s0 M) := by
  classical
  have hc : c.IsTowerChart := hMB.1
  have hM := mv_mem_divisibleValueGroup_and_Lat hCM hMB
  have hMl : ∀ i, S.scaleExponent s0 M i ∈ c.lattice := fun i => (hM i).2
  obtain ⟨hreg', hgood⟩ := hVG Cq hCq c s0 M γT hCM hMB hC4 hμ
  obtain ⟨-, ⟨-, -, ⟨hreg, hspan, hdim⟩, -, -⟩, -⟩ :=
    galoisClosureChartEtale_of_extensionFacts S Ch hS hOK h1 hL2 hL4 hD5 h7 hin hE28 hE28n hE28r hE29 hE30 Cq hCq c s0 M γT hCM hMB hμ
  haveI := hreg
  have hKp := veryGoodSubfield_le_kummerExtension hS h1 hc hMl
  have hKK : ∀ x ∈ S.functionField, x ∈ S.veryGoodSubfield c (S.scaleExponent s0 M) := fun x hx => (S.veryGoodSubfield c (S.scaleExponent s0 M)).algebraMap_mem ⟨x, hx⟩
  have hrootS : ∀ i, S.rootsAtCenter c (S.scaleExponent s0 M) i ∈ S.veryGoodRing c (S.scaleExponent s0 M) := by
    rintro (i | j)
    · exact mem_veryGoodRing_iff.2 ⟨mem_Stil_of_mem_Co hS h1 h7 hc hMl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))), rootsAtCenter_mem_veryGoodSubfield c _ _⟩
    · refine mem_veryGoodRing_iff.2 ⟨?_, rootsAtCenter_mem_veryGoodSubfield c _ _⟩
      rw [rootsAtCenter_inr hS]; exact mem_Stil_of_mem_Co hS h1 h7 hc hMl (Or.inr ⟨_, rfl⟩)
  have hSpR : (S.veryGoodRing c (S.scaleExponent s0 M) : Set E) ⊆ S.chartScaledHenselization c (S.scaleExponent s0 M) := fun x hx => (mem_chartInterKummer_iff_mem_henselRing_and_kummerExtension.1 (mem_veryGoodRing_iff.1 hx).1).1
  have hrootNU : ∀ i, Statement.CompleteModels.IsNonunitIn (S.veryGoodRing c (S.scaleExponent s0 M) : Set E) (S.rootsAtCenter c (S.scaleExponent s0 M) i) := by
    rintro (i | j)
    · exact isNonunitIn_of_norm_ev_lt_one hS hL2 hD5 hc hM (chartMonomialCoord_mem_henselRing h1 hS h7 hc _ i) (norm_ev_chartMonomialCoord_lt_one hS h1 hc i) _ hSpR
    · rw [rootsAtCenter_inr hS]
      refine isNonunitIn_of_norm_ev_lt_one hS hL2 hD5 hc hM (omega_mem_henselRing c _ _) ?_ _ hSpR
      rw [ev_omega_eq_zero' hL2 (fun i => (hM i).1), norm_zero]; exact one_pos
  show (∃ u : E, u ≠ 0 ∧ u ∈ S.veryGoodRing c (S.scaleExponent s0 M) ∧ u⁻¹ ∈ S.veryGoodRing c (S.scaleExponent s0 M) ∧
      ∃ b : Fin S.frame.valueRank → ℕ, (∀ i, 0 < b i) ∧
        Ch.boundaryEquation = u * (∏ i, S.chartMonomialCoord c i ^ b i) * ∏ i, S.scaledParam (S.scaleExponent s0 M) i ^ Ch.boundaryExponent i) ∧
    IsRegularLocalRing (S.veryGoodRing c (S.scaleExponent s0 M)) ∧ _
  refine ⟨?_, hreg', fun i => ⟨hrootS i, hrootNU i⟩, ?_, ?_⟩
  ·
    obtain ⟨-, -, -, v, hv, hv0, hvi, b, hb, hfpi⟩ :=
      chartRingContainsAffineRing_holds S Ch hS hOK h1 hL2 hL4 hD5 h7 h5 Cq hCq c s0 M γT hCM hMB
    obtain ⟨-, hapi0, -, -, -⟩ := hOK.boundaryEquation_eq_unit_mul
    have hω : ∀ i, S.scaledParam (S.scaleExponent s0 M) i ^ Ch.boundaryExponent i ∈ S.veryGoodSubfield c (S.scaleExponent s0 M) := by
      intro i
      by_cases hi : (i : ℕ) < S.numRoots
      · have : S.scaledParam (S.scaleExponent s0 M) i = S.rootsAtCenter c (S.scaleExponent s0 M) (.inr ⟨i, hi⟩) := by rw [rootsAtCenter_inr hS]
        rw [this]; exact pow_mem (rootsAtCenter_mem_veryGoodSubfield c _ _) _
      · rw [hapi0 i (not_lt.1 hi), pow_zero]; exact one_mem _
    have hxK : ∀ i, S.chartMonomialCoord c i ∈ S.veryGoodSubfield c (S.scaleExponent s0 M) := fun i => rootsAtCenter_mem_veryGoodSubfield c _ (.inl i)
    have hden0 : (∏ i, S.chartMonomialCoord c i ^ b i) * ∏ i, S.scaledParam (S.scaleExponent s0 M) i ^ Ch.boundaryExponent i ≠ 0 := by
      intro h
      rw [mul_assoc, h, mul_zero] at hfpi
      have : Ch.boundaryUnit = 0 := by unfold ExpansionChoices.boundaryUnit; rw [hfpi, zero_div]
      exact hOK.boundaryEquation_eq_unit_mul.2.2.2.1 this
    have hvK : v ∈ S.veryGoodSubfield c (S.scaleExponent s0 M) := by
      have : v = Ch.boundaryEquation / ((∏ i, S.chartMonomialCoord c i ^ b i) * ∏ i, S.scaledParam (S.scaleExponent s0 M) i ^ Ch.boundaryExponent i) := by
        rw [hfpi, mul_assoc, mul_div_assoc, div_self hden0, mul_one]
      rw [this]
      exact div_mem (hKK _ (hS.affineRing_le hOK.boundaryEquation_mem))
        (mul_mem (prod_mem fun i _ => zpow_mem (hxK i) _) (prod_mem fun i _ => hω i))
    have hvS : v ∈ S.veryGoodRing c (S.scaleExponent s0 M) := mem_veryGoodRing_iff.2 ⟨mem_chartInterKummer_iff_mem_henselRing_and_kummerExtension.2 ⟨hv, hKp _ hvK⟩, hvK⟩
    have hviS : v⁻¹ ∈ S.veryGoodRing c (S.scaleExponent s0 M) :=
      mem_veryGoodRing_iff.2 ⟨mem_chartInterKummer_iff_mem_henselRing_and_kummerExtension.2 ⟨hvi, hKp _ (inv_mem hvK)⟩, inv_mem hvK⟩
    refine ⟨v, hv0, hvS, hviS, fun i => (b i).toNat, fun i => Int.lt_toNat.2 (by exact_mod_cast hb i), ?_⟩
    rw [hfpi]
    congr 2
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_natCast, Int.toNat_of_nonneg (hb i).le]
  ·
    show ∀ cf : Fin S.frame.valueRank ⊕ Fin S.numRoots → E, (∀ i, cf i ∈ S.veryGoodRing c (S.scaleExponent s0 M)) →
      (∑ i, cf i * S.rootsAtCenter c (S.scaleExponent s0 M) i) ∈ ((↑) : S.veryGoodRing c (S.scaleExponent s0 M) → E) ''
        ((Statement.CompleteModels.maximalIdealOf k (S.veryGoodRing c (S.scaleExponent s0 M)) ^ 2 : Ideal (S.veryGoodRing c (S.scaleExponent s0 M))) :
          Set (S.veryGoodRing c (S.scaleExponent s0 M))) →
      ∀ i, Statement.CompleteModels.IsNonunitIn (S.veryGoodRing c (S.scaleExponent s0 M) : Set E) (cf i)
    have hspan' : Ideal.span (Set.range (stilRegularParams hS h1 h7 hc hMl)) = maximalIdeal (S.chartInterKummer c (S.scaleExponent s0 M)) := by
      rw [← stilRegularParams_range_eq hS h1 h7 hc hMl]; exact hspan
    have hdim' : ringKrullDim (S.chartInterKummer c (S.scaleExponent s0 M)) =
        (Fintype.card (Fin S.frame.valueRank ⊕ S.extendedTower.Index ⊕ Fin S.dim) : WithBot ℕ∞) := by
      rw [hdim, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_assoc]
    let ι : Fin S.numRoots → Fin S.dim := fun j => ⟨j, lt_of_lt_of_le j.2 hS.numRoots_le⟩
    let φ : Fin S.frame.valueRank ⊕ Fin S.numRoots → Fin S.frame.valueRank ⊕ S.extendedTower.Index ⊕ Fin S.dim :=
      Sum.elim Sum.inl (fun j => Sum.inr (Sum.inr (ι j)))
    have hφ : Function.Injective φ := by
      rintro (a | a) (b | b) h <;> simp [φ, ι] at h
      · rw [h]
      · exact congrArg Sum.inr (Fin.ext (by simpa using h))
    have hroot : ∀ a, ((stilRegularParams hS h1 h7 hc hMl (φ a) : S.chartInterKummer c (S.scaleExponent s0 M)) : E) = S.rootsAtCenter c (S.scaleExponent s0 M) a := by
      rintro (a | a)
      · rfl
      · rw [rootsAtCenter_inr hS]; rfl
    exact isNonunitIn_of_sum_mul_mem_sq_of_regularParams (inf_le_left : S.veryGoodRing c (S.scaleExponent s0 M) ≤ S.chartInterKummer c (S.scaleExponent s0 M)) _ hspan' hdim' φ hφ _ hroot
      (fun a ha ha0 hai => mem_veryGoodRing_iff.2 ⟨hai, inv_mem (mem_veryGoodRing_iff.1 ha).2⟩)
  ·
    obtain ⟨hγQ, hγL, -, ⟨hLam, -⟩, b, cc, hcc0, hgeq⟩ := hB3 Cq hCq c s0 M γT hCM hMB hC4
    haveI : CharZero k := hS.charZero
    haveI := ktil_finiteDimensional hS h1 hc
    let ι : Fin S.numRoots → Fin S.dim := fun j => ⟨j, lt_of_lt_of_le j.2 hS.numRoots_le⟩
    have hι : Function.Injective ι := fun a b h => Fin.ext (by simpa [ι] using congrArg Fin.val h)
    let c0 : Fin S.frame.valueRank ⊕ Fin S.numRoots → ℤ := Sum.elim b (fun j => cc (ι j))
    have hprod : ∏ i, S.rootsAtCenter c (S.scaleExponent s0 M) i ^ c0 i = S.normalizingMonomial * S.liftedMonomial (S.goodnessExponent s0 M) := by
      rw [hgeq, Fintype.prod_sum_type]
      congr 1
      have hsub : Finset.univ.map ⟨ι, hι⟩ ⊆ (Finset.univ : Finset (Fin S.dim)) := Finset.subset_univ _
      rw [← Finset.prod_subset hsub (f := fun i => S.scaledParam (S.scaleExponent s0 M) i ^ cc i), Finset.prod_map]
      · exact Finset.prod_congr rfl fun j _ => by rw [rootsAtCenter_inr hS]; rfl
      · intro i _ hi
        have hr : S.numRoots ≤ (i : ℕ) := by
          by_contra h
          push Not at h
          exact hi (Finset.mem_map.2 ⟨⟨i, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        show S.scaledParam (S.scaleExponent s0 M) i ^ cc i = 1
        rw [hcc0 i hr, zpow_zero]
    have hgK : S.normalizingMonomial * S.liftedMonomial (S.goodnessExponent s0 M) ∈ S.veryGoodSubfield c (S.scaleExponent s0 M) := by
      rw [← hprod]; exact prod_mem fun i _ => zpow_mem (rootsAtCenter_mem_veryGoodSubfield c _ i) _
    have hθ : ∀ x, ((S.normalizingMonomial * S.liftedMonomial (S.goodnessExponent s0 M))⁻¹ • S.foliationDerivation) x = (S.normalizingMonomial * S.liftedMonomial (S.goodnessExponent s0 M))⁻¹ * S.foliationDerivation x :=
      fun x => by rw [Derivation.smul_apply, smul_eq_mul]
    have hKtK : S.functionField ≤ (S.kummerExtension c).restrictScalars k := fun x hx => mem_kummerExtension_of_mem_baseField c hx
    have hKpK : S.functionField ≤ (S.veryGoodSubfield c (S.scaleExponent s0 M)).restrictScalars k := fun x hx => hKK x hx
    have hint : ∀ x ∈ S.kummerExtension c, IsIntegral S.functionField x := fun x hx =>
      IntermediateField.isIntegral_iff.1 (Algebra.IsIntegral.isIntegral (R := S.functionField) (⟨x, hx⟩ : S.kummerExtension c))
    have hmapSp : ∀ x ∈ S.veryGoodRing c (S.scaleExponent s0 M), (S.normalizingMonomial * S.liftedMonomial (S.goodnessExponent s0 M))⁻¹ * S.foliationDerivation x ∈ S.veryGoodRing c (S.scaleExponent s0 M) := by
      intro x hx
      obtain ⟨hxS, hxKp⟩ := mem_veryGoodRing_iff.1 hx
      have hxK := (mem_chartInterKummer_iff_mem_henselRing_and_kummerExtension.1 hxS).2
      have hDK : S.foliationDerivation x ∈ S.kummerExtension c :=
        derivation_apply_mem_of_isIntegral S.functionField ((S.kummerExtension c).restrictScalars k) hKtK S.foliationDerivation hS.foliationDerivation_mem hxK (hint x hxK)
      have hDKp : S.foliationDerivation x ∈ S.veryGoodSubfield c (S.scaleExponent s0 M) :=
        derivation_apply_mem_of_isIntegral S.functionField ((S.veryGoodSubfield c (S.scaleExponent s0 M)).restrictScalars k) hKpK S.foliationDerivation hS.foliationDerivation_mem hxKp (hint x hxK)
      refine mem_veryGoodRing_iff.2 ⟨mem_chartInterKummer_iff_mem_henselRing_and_kummerExtension.2 ⟨?_, mul_mem (inv_mem (hKp _ hgK)) hDK⟩, mul_mem (inv_mem hgK) hDKp⟩
      rw [← hθ]; exact hLam.1 x (mem_chartInterKummer_iff_mem_henselRing_and_kummerExtension.1 hxS).1
    refine ⟨c0, fun x hx => by rw [hprod]; exact hmapSp x hx, fun i => ?_, by rw [hprod]; exact hgood⟩
    rw [hprod]
    by_cases h0 : S.rootsAtCenter c (S.scaleExponent s0 M) i = 0
    · refine ⟨0, Subalgebra.zero_mem _, ?_⟩
      rw [h0, map_zero, mul_zero, mul_zero]
    · refine ⟨((S.normalizingMonomial * S.liftedMonomial (S.goodnessExponent s0 M))⁻¹ * S.foliationDerivation (S.rootsAtCenter c (S.scaleExponent s0 M) i)) / S.rootsAtCenter c (S.scaleExponent s0 M) i, ?_, ?_⟩
      · have hm := hmapSp _ (hrootS i)
        obtain ⟨hmS, hmKp⟩ := mem_veryGoodRing_iff.1 hm
        have hbd : S.rootsAtCenter c (S.scaleExponent s0 M) i ∈ S.chartBoundary c (S.scaleExponent s0 M) := by
          rcases i with i | j
          · exact Or.inl ⟨i, rfl⟩
          · rw [rootsAtCenter_inr hS]; exact Or.inr ⟨_, j.2, rfl⟩
        obtain ⟨g, hgR, hg⟩ := hLam.2 _ hbd
        rw [hθ] at hg
        have hge : ((S.normalizingMonomial * S.liftedMonomial (S.goodnessExponent s0 M))⁻¹ * S.foliationDerivation (S.rootsAtCenter c (S.scaleExponent s0 M) i)) /
            S.rootsAtCenter c (S.scaleExponent s0 M) i = g := by rw [hg]; field_simp
        have hrK := mem_veryGoodRing_iff.1 (hrootS i)
        refine mem_veryGoodRing_iff.2 ⟨mem_chartInterKummer_iff_mem_henselRing_and_kummerExtension.2 ⟨by rw [hge]; exact hgR, div_mem (mem_chartInterKummer_iff_mem_henselRing_and_kummerExtension.1 hmS).2 (mem_chartInterKummer_iff_mem_henselRing_and_kummerExtension.1 hrK.1).2⟩,
          div_mem hmKp hrK.2⟩
      · field_simp

end

end Foliation.Curves.LocalToGlobal

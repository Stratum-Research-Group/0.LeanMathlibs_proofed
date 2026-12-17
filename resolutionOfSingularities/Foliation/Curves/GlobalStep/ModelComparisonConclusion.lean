import Foliation.Curves.GlobalStep.ZariskiModelSpaces
import Foliation.Curves.GlobalStep.ResolutionAssemblyStatements

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def nonnegSubalgebraOfAddValuation (μ : AddValuation K (WithTop ℤ)) (hk : ∀ c : k, c ≠ 0 → μ (algebraMap k K c) = 0) :
    Subalgebra k K where
  carrier := {x | 0 ≤ μ x}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [AddValuation.map_mul]; exact add_nonneg ha hb
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    exact le_trans (le_min ha hb) (AddValuation.map_add μ a b)
  algebraMap_mem' c := by
    simp only [Set.mem_ofPred_eq]
    by_cases hc : c = 0
    · subst hc; simp
    · rw [hk c hc]

theorem addValuation_inv_eq_neg (μ : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0) :
    ∃ n : ℤ, μ x = n ∧ μ x⁻¹ = ((-n : ℤ) : WithTop ℤ) := by
  have h1 : μ x ≠ ⊤ := by rw [Ne, AddValuation.top_iff]; exact hx
  have h2 : μ x⁻¹ ≠ ⊤ := by rw [Ne, AddValuation.top_iff]; exact inv_ne_zero hx
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 h1
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 h2
  have h3 : μ (x * x⁻¹) = μ x + μ x⁻¹ := AddValuation.map_mul μ x x⁻¹
  rw [mul_inv_cancel₀ hx, AddValuation.map_one, ← hn, ← ht] at h3
  have h4 : (0 : ℤ) = n + t := by exact_mod_cast h3
  refine ⟨n, hn.symm, ?_⟩
  rw [← ht]; congr 1; omega

theorem mem_or_inv_mem_nonnegSubalgebraOfAddValuation (μ : AddValuation K (WithTop ℤ)) (hk : ∀ c : k, c ≠ 0 → μ (algebraMap k K c) = 0) :
    ∀ x : K, x ∈ nonnegSubalgebraOfAddValuation μ hk ∨ x⁻¹ ∈ nonnegSubalgebraOfAddValuation μ hk := by
  intro x
  show 0 ≤ μ x ∨ 0 ≤ μ x⁻¹
  by_cases hx : x = 0
  · left; subst hx; simp
  · rcases le_total 0 (μ x) with h | h
    · exact Or.inl h
    · right
      obtain ⟨n, hn, hi⟩ := addValuation_inv_eq_neg μ hx
      rw [hi]; rw [hn] at h
      have : n ≤ 0 := by exact_mod_cast h
      exact_mod_cast (by omega : (0 : ℤ) ≤ -n)

theorem nonnegSubalgebraOfAddValuation_dominates (μ : AddValuation K (WithTop ℤ))
    (hk : ∀ c : k, c ≠ 0 → μ (algebraMap k K c) = 0) {R : Subalgebra k K}
    (h : ValuationDominates μ (R : Set K)) : Dominates (nonnegSubalgebraOfAddValuation μ hk) R := by
  refine ⟨fun x hx => (h x hx).1, fun x hx => ?_⟩
  have hxR : x ∈ R := hx.1
  have hpos : 0 < μ x := ((h x hxR).2).2 ((isNonunitIn_iff_mem_nonUnits hxR).2 hx)
  refine ⟨le_of_lt hpos, fun hu => ?_⟩
  have h2 : 0 ≤ μ x⁻¹ := hu.2.2
  obtain ⟨n, hn, hi⟩ := addValuation_inv_eq_neg μ hu.2.1
  rw [hi] at h2; rw [hn] at hpos
  have h5 : 0 < n := by exact_mod_cast hpos
  have h6 : 0 ≤ -n := by exact_mod_cast h2
  omega

theorem spanIn_subset_of_subset {O : Subalgebra k K} {T : Set K} (hT : T ⊆ (O : Set K)) :
    spanIn O T ⊆ (O : Set K) := by
  intro x hx
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hT hy
  | zero => exact O.zero_mem
  | add y z _ _ hy hz => exact O.add_mem hy hz
  | smul a y _ hy =>
    rw [Subalgebra.smul_def]; exact O.mul_mem a.2 hy

end

section
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem isLocalEquationOfDelta_iff_isDeltaLocalEquation (D : Derivation k K K) {sX sW : ℕ} (AX : Fin sX → Subalgebra k K)
    (AW : Fin sW → Subalgebra k K) {W : Model k K} (hAW : ∀ R, IsLocalRingOfModel k AW R ↔ R ∈ W)
    (m : ℕ) (O : Subalgebra k K) (g : K) :
    IsLocalEquationOfDelta k D AW AX m O g ↔ IsDeltaLocalEquation D (spaceOfAffineCharts AX) W m O g := by
  unfold IsLocalEquationOfDelta IsDeltaLocalEquation IsPrimeDivisorOf IsPrimeDivisorPoint
  constructor
  · rintro ⟨hg, h⟩
    exact ⟨hg, fun E hE hOE ν hν OX hOX hd => h E ⟨(hAW E).2 hE.1, hE.2⟩ hOE ν hν OX hOX hd⟩
  · rintro ⟨hg, h⟩
    exact ⟨hg, fun E hE hOE ν hν OX hOX hd => h E ⟨(hAW E).1 hE.1, hE.2⟩ hOE ν hν OX hOX hd⟩

theorem mem_nonLogCanonicalLocusIdeal_iff_mem_nonGoodLocusIdeal (D : Derivation k K K) {sX : ℕ} {AX : Fin sX → Subalgebra k K}
    (hXv : IsNormalVariety (spaceOfAffineCharts AX)) {OX : Subalgebra k K} (hOX : OX ∈ spaceOfAffineCharts AX) (x : OX) :
    x ∈ nonLogCanonicalLocusIdeal k D AX OX ↔ (x : K) ∈ nonGoodLocusIdeal D (spaceOfAffineCharts AX) OX := by
  have := perfectBaseField_of_charZero' k
  constructor
  · intro h
    refine ⟨x.2, fun R' hR' hle hnl => ?_⟩
    obtain ⟨p, hp, hR'eq⟩ := ((ChartProperties.normalVarietyProperties k).gen hXv hOX).2 ⟨hR', hle⟩
    have hxp : x ∈ p := h p hp R' (by rw [localizationSet_eq_localizationAt hp, hR'eq]) ⟨hR', hnl⟩
    have hnu := (Localizations.mem_iff_not_isUnitIn_localizationAt hp x).1 hxp
    rw [← hR'eq] at hnu
    exact ⟨hle x.2, hnu⟩
  · rintro ⟨-, h⟩ P hP R hR ⟨hRX, hnl⟩
    have hReq : R = localizationAt OX P := SetLike.coe_injective (hR.trans (localizationSet_eq_localizationAt hP))
    subst hReq
    exact (Localizations.mem_iff_not_isUnitIn_localizationAt hP x).2 (h _ hRX (le_localizationAt OX P) hnl).2

end

section
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem isCompleteModel_of_modif_spaceOfAffineCharts {sX sW : ℕ} {AX : Fin sX → Subalgebra k K} (hX : IsCompleteModel k AX)
    {W : Model k K} (hWv : IsNormalVariety W) (hMod : IsProperBirational W (spaceOfAffineCharts AX)) {AW : Fin sW → Subalgebra k K}
    (hpos : 0 < sW) (hch : ∀ j, IsAffineChart (AW j)) (hAW : ∀ R, IsLocalRingOfModel k AW R ↔ R ∈ W) :
    IsCompleteModel k AW ∧ IsNormalModel k AW ∧ ModelDominates k AW AX := by
  have := perfectBaseField_of_charZero' k
  refine ⟨⟨⟨hpos, fun j => ⟨(hch j).1, (hch j).2.1⟩⟩, ?_, ?_⟩, ?_, ?_⟩
  · intro V hV R₁ R₂ h₁ h₂ d₁ d₂
    exact hWv.2 R₁ ((hAW R₁).1 h₁) R₂ ((hAW R₂).1 h₂) (subalgebraOfValuationSubring V hV) (mem_or_inv_mem_subalgebraOfValuationSubring V hV)
      ((ringDominates_iff_dominates (S := subalgebraOfValuationSubring V hV)).1 d₁)
      ((ringDominates_iff_dominates (S := subalgebraOfValuationSubring V hV)).1 d₂)
  · intro V hV
    obtain ⟨R, hR, hd⟩ := hX.2.2 V hV
    obtain ⟨R', hR', hd'⟩ := hMod.2 (subalgebraOfValuationSubring V hV) (mem_or_inv_mem_subalgebraOfValuationSubring V hV)
      ⟨R, hR, (ringDominates_iff_dominates (S := subalgebraOfValuationSubring V hV)).1 hd⟩
    exact ⟨R', (hAW R').2 hR', (ringDominates_iff_dominates (S := subalgebraOfValuationSubring V hV)).2 hd'⟩
  · intro R hR
    obtain ⟨A, hA, hRA, -⟩ := (ChartProperties.normalVarietyProperties k).pt hWv ((hAW R).1 hR)
    exact ((ChartProperties.subalgebraSpectrumProperties k).pt ⟨A, hA, hRA⟩).2.2.2.2.2.1
  · intro R hR
    obtain ⟨R', hR', hd⟩ := hMod.1 R ((hAW R).1 hR)
    exact ⟨R', hR', ringDominates_iff_dominates.2 hd⟩

theorem isIsoOverLcLoc_nbl_of_isCosupportedIn_nonGoodLocusIdeal (D : Derivation k K K) {sX sW : ℕ} {AX : Fin sX → Subalgebra k K}
    (hXv : IsNormalVariety (spaceOfAffineCharts AX))
    (hZ3 : ∀ R ∈ spaceOfAffineCharts AX, (¬ InLogCanonicalLocus k D R ↔ (1 : K) ∉ nonGoodLocusIdeal D (spaceOfAffineCharts AX) R))
    {J : IdealSheaf k K} (hJ : IsCoherentIdeal (spaceOfAffineCharts AX) J) (hcos : IsCosupportedIn (spaceOfAffineCharts AX) J (nonGoodLocusIdeal D (spaceOfAffineCharts AX)))
    {AW : Fin sW → Subalgebra k K} (hAW : ∀ R, IsLocalRingOfModel k AW R ↔ R ∈ normalizedBlowup (spaceOfAffineCharts AX) J) :
    IsIsoOverLogCanonicalLocus k D AW AX := by
  have := perfectBaseField_of_charZero' k
  have hWv := ((ChartProperties.normalizedBlowupChartDescription k).var hXv hJ).1
  have hopen : IsOpenSubspace (spaceOfAffineCharts AX) (spaceOfAffineCharts AX) := ⟨subset_rfl, fun R hR => (ChartProperties.normalVarietyProperties k).pt hXv hR⟩
  have hU : ∀ O : Subalgebra k K, O ∈ spaceOfAffineCharts AX → InLogCanonicalLocus k D O → O ∈ normalizedBlowup (spaceOfAffineCharts AX) J := by
    intro O hO hlc
    have h1 : (1 : K) ∈ nonGoodLocusIdeal D (spaceOfAffineCharts AX) O := by
      by_contra h; exact ((hZ3 O hO).2 h) hlc
    obtain ⟨-, n, hn⟩ := hcos O hO h1
    rw [one_pow] at hn
    obtain ⟨hJO, hsp, -⟩ := (ChartProperties.idealSheafAxioms k).at_pt hopen hJ hO
    have h1J : (1 : K) ∈ J O := by rw [← hsp]; exact hn
    refine ((ChartProperties.normalizedBlowupChartDescription k).of_princ hXv hJ hO).2 ⟨1, Set.Subset.antisymm (fun x hx => ?_) ?_⟩
    · have hxO : x ∈ O := hJO hx
      exact Submodule.mem_span_singleton.2 ⟨⟨x, hxO⟩, by simp [Subalgebra.smul_def]⟩
    · rw [← hsp]; exact Submodule.span_mono (Set.singleton_subset_iff.2 h1J)
  refine ⟨fun O hO hlc => (hAW O).2 (hU O hO hlc), fun O' O hO' hO hlc hd => ?_⟩
  have hOW := hU O hO hlc
  have hO'W := (hAW O').1 hO'
  obtain ⟨A, hA, hRA, -⟩ := (ChartProperties.normalVarietyProperties k).pt hWv hO'W
  have hloc : IsLocalSubalgebra O' := ((ChartProperties.subalgebraSpectrumProperties k).pt ⟨A, hA, hRA⟩).1
  obtain ⟨V, hV, hVd⟩ := (ChartProperties.subalgebraSpectrumProperties k).val_ex hloc
  exact hWv.2 O' hO'W O hOW V hV hVd (Localizations.dominates_trans hVd (ringDominates_iff_dominates.1 hd))

theorem isValuativelyLogCanonical_of_orderOfDerivationLE_divisorial (D : Derivation k K K) {sX sW : ℕ} {AX : Fin sX → Subalgebra k K}
    (hXv : IsNormalVariety (spaceOfAffineCharts AX)) {W : Model k K} (hOver : LiesOver W (spaceOfAffineCharts AX))
    {AW : Fin sW → Subalgebra k K} (hAW : ∀ R, IsLocalRingOfModel k AW R ↔ R ∈ W) {m : ℕ}
    (hL : ∀ μ : AddValuation K (WithTop ℤ), IsDivisorial k μ →
      ∀ R ∈ W, ValuationDominates μ (R : Set K) → R ∈ preimageNonGoodLocus D (spaceOfAffineCharts AX) W →
        ∀ OX ∈ spaceOfAffineCharts AX, ValuationDominates μ (OX : Set K) →
          ∀ l : K, IsLocalGeneratorAt k D OX l →
            ∀ g : K, IsDeltaLocalEquation D (spaceOfAffineCharts AX) W m R g → OrderOfDerivationLE μ (fun a => l * D a) m (μ g)) :
    IsValuativelyLogCanonical k D AW AX m := by
  intro μ hμ OX hOX hμOX hnl l hl O hO hμO g hg
  have hOW := (hAW O).1 hO
  obtain ⟨R₀, hR₀, hd⟩ := hOver O hOW
  have hk := hμ.1
  have d₁ : Dominates (nonnegSubalgebraOfAddValuation μ hk) R₀ :=
    Localizations.dominates_trans (nonnegSubalgebraOfAddValuation_dominates μ hk hμO) hd
  have d₂ : Dominates (nonnegSubalgebraOfAddValuation μ hk) OX := nonnegSubalgebraOfAddValuation_dominates μ hk hμOX
  have heq : R₀ = OX := hXv.2 R₀ hR₀ OX hOX (nonnegSubalgebraOfAddValuation μ hk) (mem_or_inv_mem_nonnegSubalgebraOfAddValuation μ hk) d₁ d₂
  subst heq
  exact hL μ hμ O hOW hμO ⟨hOW, R₀, hR₀, hd, hnl⟩ R₀ hOX hμOX l hl g
    ((isLocalEquationOfDelta_iff_isDeltaLocalEquation D AX AW hAW m O g).1 hg)

theorem nonLogCanonicalLocusIdealInvertible_of_pull_nonGoodLocusIdeal_principal (D : Derivation k K K) {sX sW : ℕ} {AX : Fin sX → Subalgebra k K}
    (hXv : IsNormalVariety (spaceOfAffineCharts AX)) {W : Model k K} (hWv : IsNormalVariety W)
    {AW : Fin sW → Subalgebra k K} (hAW : ∀ R, IsLocalRingOfModel k AW R ↔ R ∈ W)
    (hpr : ∀ R ∈ W, ∃ g : K, g ≠ 0 ∧ pullback (spaceOfAffineCharts AX) (nonGoodLocusIdeal D (spaceOfAffineCharts AX)) R = spanIn R {g}) :
    NonLogCanonicalLocusIdealInvertible k D AW AX := by
  have := perfectBaseField_of_charZero' k
  intro O hO OX hOX hd
  have hOW := (hAW O).1 hO
  obtain ⟨g, hg0, hpg⟩ := hpr O hOW
  have hD : Dominates O OX := ringDominates_iff_dominates.1 hd
  obtain ⟨A, hA, hRA, -⟩ := (ChartProperties.normalVarietyProperties k).pt hWv hOW
  have hloc : IsLocalSubalgebra O := ((ChartProperties.subalgebraSpectrumProperties k).pt ⟨A, hA, hRA⟩).1
  have hpa := (ChartProperties.idealSheafAxioms k).pull_at (J := nonGoodLocusIdeal D (spaceOfAffineCharts AX)) hXv hOX hloc hD
  have hsp : spanIn O (nonGoodLocusIdeal D (spaceOfAffineCharts AX) OX) = spanIn O {g} := hpa.symm.trans hpg
  have hpiO : nonGoodLocusIdeal D (spaceOfAffineCharts AX) OX ⊆ (O : Set K) := fun f hf => hD.1 hf.1
  have hgO : g ∈ O := spanIn_subset_of_subset hpiO (by rw [hsp]; exact Submodule.subset_span rfl)
  refine ⟨⟨g, hgO⟩, fun h => hg0 (congrArg Subtype.val h), ?_⟩
  let f : O →ₗ[O] K := Algebra.linearMap O K
  have hinj : Function.Injective f := Subtype.val_injective
  apply Submodule.map_injective_of_injective hinj
  rw [Ideal.span, Ideal.span, Submodule.map_span, Submodule.map_span, Set.image_singleton]
  have himg : f '' {y : O | ∃ x ∈ nonLogCanonicalLocusIdeal k D AX OX, (x : K) = (y : K)} = nonGoodLocusIdeal D (spaceOfAffineCharts AX) OX := by
    ext z
    constructor
    · rintro ⟨y, ⟨x, hx, hxy⟩, rfl⟩
      show (y : K) ∈ _
      rw [← hxy]; exact (mem_nonLogCanonicalLocusIdeal_iff_mem_nonGoodLocusIdeal D hXv hOX x).1 hx
    · intro hz
      refine ⟨⟨z, hpiO hz⟩, ⟨⟨z, hz.1⟩, (mem_nonLogCanonicalLocusIdeal_iff_mem_nonGoodLocusIdeal D hXv hOX ⟨z, hz.1⟩).2 hz, rfl⟩, rfl⟩
  rw [himg]
  exact SetLike.coe_injective hsp

theorem wholePreGoodModelResolves_of_singularLocusClosedByIdeal (hZ : SingularLocusClosedByIdeal.{u}) : WholePreGoodModelResolves.{u} := by
  intro k K _ _ _ _ D hD sX AX hX hs W hW hpg
  have := perfectBaseField_of_charZero' k
  have hXv := isVariety_spaceOfAffineCharts hX hs
  obtain ⟨-, -, hZ3, -⟩ := hZ k K D hD sX AX hX hs
  obtain ⟨J, hJ, hcos, rfl, hpr⟩ := hW
  obtain ⟨hWv, hMod, -, -⟩ := (ChartProperties.normalizedBlowupChartDescription k).var hXv hJ
  obtain ⟨sW, AW, hpos, hch, hAW⟩ := exists_chart_cover_of_isVariety hWv
  obtain ⟨-, m, hm, hQ, hL⟩ := hpg
  obtain ⟨hc, hn, hdom⟩ := isCompleteModel_of_modif_spaceOfAffineCharts hX hWv hMod hpos hch hAW
  refine ⟨sW, AW, ⟨hc, hn, hdom, isIsoOverLcLoc_nbl_of_isCosupportedIn_nonGoodLocusIdeal D hXv hZ3 hJ hcos hAW, m, ⟨hm, fun O hO => ?_⟩,
    isValuativelyLogCanonical_of_orderOfDerivationLE_divisorial D hXv hMod.1 hAW hL⟩, nonLogCanonicalLocusIdealInvertible_of_pull_nonGoodLocusIdeal_principal D hXv hWv hAW hpr⟩
  obtain ⟨g, hg⟩ := hQ O ((hAW O).1 hO)
  exact ⟨g, (isLocalEquationOfDelta_iff_isDeltaLocalEquation D AX AW hAW m O g).2 hg⟩

end

end Foliation.Curves.GlobalStep

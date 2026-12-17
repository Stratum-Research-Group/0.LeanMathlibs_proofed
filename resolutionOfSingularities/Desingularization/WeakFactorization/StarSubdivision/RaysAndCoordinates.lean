import Desingularization.WeakFactorization.StarSubdivision.AdmissibleModels
import Desingularization.SemistableReduction.SncBlowups.SncLogCoordinatesOfNormal
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators

namespace Desingularization.WeakFactorization.StarSubdivision
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators Desingularization.WeakFactorization Desingularization.WeakFactorization

universe u

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]
  {X : _root_.Desingularization.LogRegularModels.Model k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {m : ℕ} {ξ : Fin m → Subalgebra k K}

theorem ChartWitness.mem_toricModel {Δ : RegularFan m} {R₀ : Subalgebra k K} {σ : Finset (Fin m → ℤ)} {R' : Subalgebra k K}
    (w : ChartWitness X D ξ Δ R₀ σ R') : R' ∈ _root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ := by
  exact mem_toricModel_iff.2 ⟨R₀, σ, w⟩

private theorem radical_mono_of_le {A B : Subalgebra k K} (hAB : A ≤ B) {a y : K}
    (hy : y ∈ _root_.Desingularization.LogRegularModels.radical A {a}) : y ∈ _root_.Desingularization.LogRegularModels.radical B {a} := by
  unfold _root_.Desingularization.LogRegularModels.radical _root_.Desingularization.LogRegularModels.spanIn at hy ⊢
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe] at hy ⊢
  obtain ⟨hyA, n, hn⟩ := hy
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hn
  exact ⟨hAB hyA, n, Submodule.mem_span_singleton.2 ⟨⟨c, hAB c.2⟩, hc⟩⟩

private theorem spanIn_subset_radical_singleton {ζ : Subalgebra k K} {a : K} (ha : a ∈ ζ) {S : Set K}
    (hS : S ⊆ _root_.Desingularization.LogRegularModels.radical ζ {a}) : _root_.Desingularization.LogRegularModels.spanIn ζ S ⊆ _root_.Desingularization.LogRegularModels.radical ζ {a} := by
  have key : ∀ y (hy : y ∈ ζ), y ∈ _root_.Desingularization.LogRegularModels.radical ζ {a} ↔
      (⟨y, hy⟩ : ζ) ∈ (Ideal.span {(⟨a, ha⟩ : ζ)}).radical := by
    intro y hy
    unfold _root_.Desingularization.LogRegularModels.radical _root_.Desingularization.LogRegularModels.spanIn
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
    constructor
    · rintro ⟨-, n, hn⟩
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hn
      refine ⟨n, Ideal.mem_span_singleton'.2 ⟨c, Subtype.ext ?_⟩⟩
      simpa [Subalgebra.smul_def] using hc
    · rintro ⟨n, hn⟩
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hn
      refine ⟨hy, n, Submodule.mem_span_singleton.2 ⟨c, ?_⟩⟩
      have := congrArg Subtype.val hc
      simpa [Subalgebra.smul_def] using this
  have memζ : ∀ y, y ∈ _root_.Desingularization.LogRegularModels.radical ζ {a} → y ∈ ζ := by
    intro y hy
    unfold _root_.Desingularization.LogRegularModels.radical at hy
    exact hy.1
  let M : Submodule ζ K :=
    { carrier := _root_.Desingularization.LogRegularModels.radical ζ {a}
      add_mem' := fun {x y} hx hy =>
        (key _ (ζ.add_mem (memζ x hx) (memζ y hy))).2
          (Ideal.add_mem _ ((key x (memζ x hx)).1 hx) ((key y (memζ y hy)).1 hy))
      zero_mem' := (key 0 ζ.zero_mem).2 (Ideal.zero_mem _)
      smul_mem' := fun c x hx =>
        (key _ (ζ.mul_mem c.2 (memζ x hx))).2 (Ideal.mul_mem_left _ c ((key x (memζ x hx)).1 hx)) }
  have : Submodule.span ζ S ≤ M := Submodule.span_le.2 hS
  intro y hy
  exact this hy

private theorem mem_spec_of_le_of_mem {V : _root_.Desingularization.LogRegularModels.Model k K}
    (hsep : ∀ R ∈ V, ∀ R' ∈ V, ∀ (O : Subalgebra k K), (∀ (x : K), x ∈ O ∨ x⁻¹ ∈ O) →
      _root_.Desingularization.LogRegularModels.Dominates O R → _root_.Desingularization.LogRegularModels.Dominates O R' → R = R')
    {A : Subalgebra k K} (hAV : _root_.Desingularization.LogRegularModels.spec A ⊆ V) {R ζ : Subalgebra k K} (hR : R ∈ _root_.Desingularization.LogRegularModels.spec A)
    (hζV : ζ ∈ V) (hloc : IsLocalSubalgebra ζ) (hRζ : R ≤ ζ) : ζ ∈ _root_.Desingularization.LogRegularModels.spec A := by
  have hAζ : A ≤ ζ := (le_of_mem_spec hR).trans hRζ
  have unit_iff : ∀ x (hx : x ∈ ζ), IsUnit (⟨x, hx⟩ : ζ) ↔ _root_.Desingularization.LogRegularModels.IsUnitIn ζ x := by
    intro x hx
    unfold _root_.Desingularization.LogRegularModels.IsUnitIn
    constructor
    · rintro ⟨u, hu⟩
      have h1 : x * ((u⁻¹ : ζˣ) : ζ) = 1 := by
        have := congrArg Subtype.val u.mul_inv
        rw [hu] at this
        simpa using this
      have hx0 : x ≠ 0 := by
        rintro rfl
        simp at h1
      refine ⟨hx, hx0, ?_⟩
      rw [← eq_inv_of_mul_eq_one_right h1]
      exact ((u⁻¹ : ζˣ) : ζ).2
    · rintro ⟨-, hx0, hxi⟩
      exact ⟨⟨⟨x, hx⟩, ⟨x⁻¹, hxi⟩, Subtype.ext (mul_inv_cancel₀ hx0), Subtype.ext (inv_mul_cancel₀ hx0)⟩, rfl⟩
  haveI : IsLocalRing ζ := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun y => by
    rcases hloc y y.2 with h | h
    · exact Or.inl ((unit_iff y y.2).2 h)
    · exact Or.inr ((unit_iff (1 - y) (ζ.sub_mem ζ.one_mem y.2)).2 h)
  set p : Ideal A := (IsLocalRing.maximalIdeal ζ).comap (Subalgebra.inclusion hAζ) with hp
  haveI hpP : p.IsPrime := Ideal.comap_isPrime _ _
  have mem_p : ∀ b : A, b ∈ p ↔ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn ζ (b : K) := by
    intro b
    rw [hp, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact not_congr (unit_iff (b : K) (hAζ b.2))
  have one_nmem : (1 : A) ∉ p := (Ideal.ne_top_iff_one p).1 hpP.ne_top
  have ne0 : ∀ b : A, b ∉ p → (b : K) ≠ 0 := by
    intro b hb h
    exact hb (by rw [show b = 0 from Subtype.ext h]; exact p.zero_mem)
  set L := _root_.Desingularization.LogRegularModels.localizationAt A p with hL
  have hLspec : L ∈ _root_.Desingularization.LogRegularModels.spec A := ⟨p, hpP, rfl⟩
  have hLζ : L ≤ ζ := by
    rw [hL]
    unfold _root_.Desingularization.LogRegularModels.localizationAt
    refine Algebra.adjoin_le fun x hx => ?_
    rcases hx with h | ⟨b, hb, rfl⟩
    · exact hAζ h
    · rw [mem_p, not_not] at hb
      unfold _root_.Desingularization.LogRegularModels.IsUnitIn at hb
      exact hb.2.2
  have hgen : ∀ b : A, b ∉ p → ((b : K))⁻¹ ∈ L := by
    intro b hb
    rw [hL]
    unfold _root_.Desingularization.LogRegularModels.localizationAt
    exact Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
  have hAL : ∀ x ∈ A, x ∈ L := by
    intro x hx
    rw [hL]
    unfold _root_.Desingularization.LogRegularModels.localizationAt
    exact Algebra.subset_adjoin (Or.inl hx)
  have hrep : ∀ x ∈ L, ∃ a ∈ A, ∃ b : A, b ∉ p ∧ x = a * (b : K)⁻¹ := by
    intro x hx
    rw [hL] at hx
    unfold _root_.Desingularization.LogRegularModels.localizationAt at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with h | ⟨b, hb, rfl⟩
      · exact ⟨x, h, 1, one_nmem, by simp⟩
      · exact ⟨1, A.one_mem, b, hb, by simp⟩
    | algebraMap r => exact ⟨_, A.algebraMap_mem r, 1, one_nmem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      obtain ⟨a', ha', b', hb', rfl⟩ := hy
      refine ⟨a * b' + a' * b, A.add_mem (A.mul_mem ha b'.2) (A.mul_mem ha' b.2), b * b',
        fun h => (hpP.mem_or_mem h).elim hb hb', ?_⟩
      have h0 := ne0 b hb
      have h0' := ne0 b' hb'
      push_cast
      field_simp
    | mul x y _ _ hx hy =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      obtain ⟨a', ha', b', hb', rfl⟩ := hy
      refine ⟨a * a', A.mul_mem ha ha', b * b', fun h => (hpP.mem_or_mem h).elim hb hb', ?_⟩
      have h0 := ne0 b hb
      have h0' := ne0 b' hb'
      push_cast
      field_simp
  have hnonL : _root_.Desingularization.LogRegularModels.nonUnits L ⊆ _root_.Desingularization.LogRegularModels.nonUnits ζ := by
    intro x hx
    unfold _root_.Desingularization.LogRegularModels.nonUnits at hx ⊢
    obtain ⟨hxL, hxn⟩ := hx
    refine ⟨hLζ hxL, fun hu => hxn ?_⟩
    obtain ⟨a, haA, b, hb, rfl⟩ := hrep x hxL
    have hb0 := ne0 b hb
    unfold _root_.Desingularization.LogRegularModels.IsUnitIn at hu ⊢
    obtain ⟨-, hne, hinv⟩ := hu
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at hne
    have hbinv : (b : K)⁻¹ ∈ ζ := by
      have := (mem_p b).not.1 hb
      rw [not_not] at this
      exact this.2.2
    have hainv : a⁻¹ ∈ ζ := by
      have e : a⁻¹ = (b : K)⁻¹ * (a * (b : K)⁻¹)⁻¹ := by
        field_simp
      rw [e]
      exact ζ.mul_mem hbinv hinv
    have hap : (⟨a, haA⟩ : A) ∉ p := by
      rw [mem_p, not_not]
      exact ⟨hAζ haA, ha0, hainv⟩
    refine ⟨hxL, hne, ?_⟩
    have e : (a * (b : K)⁻¹)⁻¹ = (b : K) * a⁻¹ := by
      rw [mul_inv, inv_inv, mul_comm]
    rw [e]
    exact L.mul_mem (hAL _ b.2) (hgen ⟨a, haA⟩ hap)
  let Z : LocalSubring K := @LocalSubring.mk K _ ζ.toSubring (inferInstanceAs (IsLocalRing ζ))
  obtain ⟨B, hle, hlh⟩ := Z.exists_le_valuationSubring
  let O : Subalgebra k K :=
    { B.toSubring.toSubsemiring with algebraMap_mem' := fun r => hle (ζ.algebraMap_mem r) }
  have hOval : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O := fun x => B.mem_or_inv_mem x
  have domζ : _root_.Desingularization.LogRegularModels.Dominates O ζ := by
    unfold _root_.Desingularization.LogRegularModels.Dominates
    refine ⟨fun x hx => hle hx, ?_⟩
    intro x hx
    unfold _root_.Desingularization.LogRegularModels.nonUnits at hx ⊢
    obtain ⟨hxζ, hxn⟩ := hx
    refine ⟨hle hxζ, fun hu => hxn ?_⟩
    unfold _root_.Desingularization.LogRegularModels.IsUnitIn at hu
    obtain ⟨-, hx0, hxi⟩ := hu
    have hu : IsUnit (Subring.inclusion hle ⟨x, hxζ⟩) :=
      ⟨⟨_, ⟨x⁻¹, hxi⟩, Subtype.ext (mul_inv_cancel₀ hx0), Subtype.ext (inv_mul_cancel₀ hx0)⟩, rfl⟩
    exact (unit_iff x hxζ).1 (hlh.map_nonunit _ hu)
  have domL : _root_.Desingularization.LogRegularModels.Dominates O L := by
    unfold _root_.Desingularization.LogRegularModels.Dominates
    refine ⟨fun x hx => hle (hLζ hx), fun x hx => ?_⟩
    have := domζ
    unfold _root_.Desingularization.LogRegularModels.Dominates at this
    exact this.2 (hnonL hx)
  have hLeq : L = ζ := hsep L (hAV hLspec) ζ hζV O hOval domL domζ
  rw [← hLeq]
  exact hLspec

theorem order_component_of_laurent_monomial (hS : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {Δ : RegularFan m} (hV : AdmissibleModel X D (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ)) {R₀ : Subalgebra k K}
    {σ : Finset (Fin m → ℤ)} {R' : Subalgebra k K} (w : ChartWitness X D ξ Δ R₀ σ R') {ζ : Subalgebra k K}
    (hζ : ζ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ) (_root_.Desingularization.LogRegularModels.pullback X D) R') {a : K} (ha : a ∈ _root_.Desingularization.LogRegularModels.monomials D R₀) : a ∈ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X D) ζ := by
  have hR'V : R' ∈ _root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ := w.mem_toricModel
  have ha' := mem_pullback_monomials_of_dominates hS w.mem w.isLocal w.dominates ha
  obtain ⟨hζV, hRζ, -⟩ := hζ
  have hvar := hV.isVariety
  unfold _root_.Desingularization.LogRegularModels.IsNormalVariety at hvar
  obtain ⟨⟨s, -, -, hs, hVs⟩, hsep⟩ := hvar
  have hR'V' := hR'V
  rw [hVs] at hR'V'
  simp only [Set.mem_iUnion] at hR'V'
  obtain ⟨A, hAs, hR'A⟩ := hR'V'
  have hAV : _root_.Desingularization.LogRegularModels.spec A ⊆ _root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ := by
    rw [hVs]
    exact Set.subset_biUnion_of_mem (u := fun A => _root_.Desingularization.LogRegularModels.spec A) hAs
  have hζloc : IsLocalSubalgebra ζ := by
    obtain ⟨R₁, σ₁, w₁⟩ := mem_toricModel_iff.1 hζV
    exact w₁.isLocal
  have hζA : ζ ∈ _root_.Desingularization.LogRegularModels.spec A := mem_spec_of_le_of_mem hsep hAV hR'A hζV hζloc hRζ
  obtain ⟨S, -, -, -, hSeq⟩ := hV.isIdeal_pullback A (hs A hAs) hAV
  unfold _root_.Desingularization.LogRegularModels.monomials at ha' ⊢
  obtain ⟨haR', ha0, hPR'⟩ := ha'
  refine ⟨hRζ haR', ha0, ?_⟩
  rw [hSeq ζ hζA]
  refine spanIn_subset_radical_singleton (hRζ haR') fun y hy => ?_
  have hyP : y ∈ _root_.Desingularization.LogRegularModels.pullback X D R' := by
    rw [hSeq R' hR'A]
    exact Submodule.subset_span hy
  exact radical_mono_of_le hRζ (hPR' hyP)

private theorem sum_ord_laurent_eq_pairing (hS : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {R₀ : Subalgebra k K} (hR₀ : R₀ ∈ X)
    {x : Fin m → Kˣ} (hx : DivisorCoordinates X D ξ R₀ x) {σ : Finset (Fin m → ℤ)}
    (hσ : rationalCone σ ⊆ rationalCone (_root_.Desingularization.WeakFactorization.ToroidalFans.coneAt ξ R₀)) {g : Fin m → ℤ} (hg : g ∈ σ) (χ : Fin m → ℤ) :
    ∑ i, g i * Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x χ) = pairing χ g := by
  unfold pairing
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : R₀ ≤ ξ i
  · rw [order_laurent_monomial hS hR₀ hx hi χ, mul_comm]
  · rw [(generator_coord_of_cone_subset_localCone hσ hg i).2 hi]
    simp

private theorem ord_component_laurent_eq_pairing (hS : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {Δ : RegularFan m}
    (hV : AdmissibleModel X D (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ)) {R₀ : Subalgebra k K}
    {σ : Finset (Fin m → ℤ)} {R' : Subalgebra k K} (w : ChartWitness X D ξ Δ R₀ σ R') {x : Fin m → Kˣ}
    (hx : DivisorCoordinates X D ξ R₀ x) {ζ : Subalgebra k K}
    (hζ : ζ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ) (_root_.Desingularization.LogRegularModels.pullback X D) R')
    {g : Fin m → ℤ} (hg : g ∈ σ)
    (hgζ : ∀ a ∈ _root_.Desingularization.LogRegularModels.monomials D R₀, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X D) ζ a = ∑ i, g i * Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) a)
    (χ : Fin m → ℤ) : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X D) ζ (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x χ) = pairing χ g := by
  have hζ' := hζ
  obtain ⟨hζV, -, hbd⟩ := hζ'
  have hpt : IsPoint ζ := by
    have hvar := hV.isVariety
    unfold _root_.Desingularization.LogRegularModels.IsNormalVariety at hvar
    obtain ⟨⟨s, -, -, hs, hVs⟩, -⟩ := hvar
    rw [hVs] at hζV
    simp only [Set.mem_iUnion] at hζV
    obtain ⟨A, hA, hζA⟩ := hζV
    exact ⟨A, hs A hA, hζA⟩
  set χp : Fin m → ℤ := fun i => max (χ i) 0 with hχp
  set χn : Fin m → ℤ := fun i => max (-χ i) 0 with hχn
  have hsplit : χ = χp - χn := by
    funext i
    simp only [hχp, hχn, Pi.sub_apply, max_sub_max_neg]
  have hp : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x χp ∈ _root_.Desingularization.LogRegularModels.monomials D R₀ :=
    laurent_monomial_mem_monomials hS w.mem hx fun i => le_max_right _ _
  have hn : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x χn ∈ _root_.Desingularization.LogRegularModels.monomials D R₀ :=
    laurent_monomial_mem_monomials hS w.mem hx fun i => le_max_right _ _
  have hp' := order_component_of_laurent_monomial hS hV w hζ hp
  have hn' := order_component_of_laurent_monomial hS hV w hζ hn
  have hprop := ((Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord_properties_of_isBoundaryComponent k K (_root_.Desingularization.LogRegularModels.pullback X D) ζ hpt hbd).1 _ hp' _ hn').2.1
  rw [hsplit, laurent_monomial_sub, hprop, hgζ _ hp, hgζ _ hn,
    sum_ord_laurent_eq_pairing hS w.mem hx w.cone_subset hg,
    sum_ord_laurent_eq_pairing hS w.mem hx w.cone_subset hg, pairing_sub_left]

theorem exists_ray (hD : RayComponentDictionary k) (hS : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {Δ₀ Δ : RegularFan m} (hF : _root_.Desingularization.WeakFactorization.ToroidalFans.IsFanOf X ξ Δ₀)
    (hr : Δ.IsRefinement Δ₀) (hp : Δ.IsProjectiveOver Δ₀) (hV : AdmissibleModel X D (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ)) {R₀ : Subalgebra k K}
    {σ : Finset (Fin m → ℤ)} {R' : Subalgebra k K} (w : ChartWitness X D ξ Δ R₀ σ R') {x : Fin m → Kˣ}
    (hx : DivisorCoordinates X D ξ R₀ x) {ζ : Subalgebra k K} (hζ : ζ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ) (_root_.Desingularization.LogRegularModels.pullback X D) R') :
    ∃ g ∈ σ, (∀ a ∈ _root_.Desingularization.LogRegularModels.monomials D R₀, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X D) ζ a = ∑ i, g i * Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) a) ∧
      ∀ χ, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X D) ζ (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x χ) = pairing χ g := by
  obtain ⟨hdict, -⟩ := hD K X D m ξ Δ₀ Δ hS hF hr hp R₀ w.mem σ w.cone_mem w.cone_subset R' w.mem_spec_adjoin w.dominates
  obtain ⟨g, hg, hgζ⟩ := hdict ζ hζ
  exact ⟨g, hg, hgζ, ord_component_laurent_eq_pairing hS hV w hx hζ hg hgζ⟩

theorem ray_injective (hD : RayComponentDictionary k) (hS : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {Δ₀ Δ : RegularFan m} (hF : _root_.Desingularization.WeakFactorization.ToroidalFans.IsFanOf X ξ Δ₀)
    (hr : Δ.IsRefinement Δ₀) (hp : Δ.IsProjectiveOver Δ₀) {R₀ : Subalgebra k K}
    {σ : Finset (Fin m → ℤ)} {R' : Subalgebra k K} (w : ChartWitness X D ξ Δ R₀ σ R') {ζ₁ ζ₂ : Subalgebra k K}
    (h₁ : ζ₁ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ) (_root_.Desingularization.LogRegularModels.pullback X D) R') (h₂ : ζ₂ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ) (_root_.Desingularization.LogRegularModels.pullback X D) R')
    {g : Fin m → ℤ} (hg : g ∈ σ) (hg₁ : ∀ a ∈ _root_.Desingularization.LogRegularModels.monomials D R₀, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X D) ζ₁ a = ∑ i, g i * Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) a)
    (hg₂ : ∀ a ∈ _root_.Desingularization.LogRegularModels.monomials D R₀, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X D) ζ₂ a = ∑ i, g i * Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) a) : ζ₁ = ζ₂ := by
  exact (hD K X D m ξ Δ₀ Δ hS hF hr hp R₀ w.mem σ w.cone_mem w.cone_subset R' w.mem_spec_adjoin w.dominates).2
    ζ₁ h₁ ζ₂ h₂ g hg hg₁ hg₂

theorem coordinate_mem_pullback_monomials (hS : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {Δ : RegularFan m} {R₀ : Subalgebra k K} {σ : Finset (Fin m → ℤ)}
    {R' : Subalgebra k K} (w : ChartWitness X D ξ Δ R₀ σ R') {x : Fin m → Kˣ} (hx : DivisorCoordinates X D ξ R₀ x)
    {b : Module.Basis (Fin m) ℤ (Fin m → ℤ)} (hb : (σ : Set (Fin m → ℤ)) ⊆ Set.range b) {g : Fin m → ℤ}
    (hg : g ∈ σ) : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x (dualVectorOf b g) ∈ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X D) R' := by
  have hgb : g ∈ Set.range b := hb (Finset.mem_coe.2 hg)
  have hg0 : g ≠ 0 := by
    obtain ⟨j, rfl⟩ := hgb
    exact b.ne_zero j
  refine laurent_monomial_mem_pullback_monomials hS w.mem w.isLocal w.dominates hx ?_ ?_
  · refine ChartWitness.laurent_monomial_mem hS w hx _ fun v hv => ?_
    rw [pairing_dualVectorOf b hgb (hb (Finset.mem_coe.2 hv))]
    split_ifs <;> norm_num
  · refine ChartWitness.laurent_monomial_mem hS w hx _ fun v hv => ?_
    rw [pairing_sub_left, pairing_dualVectorOf b hgb (hb (Finset.mem_coe.2 hv))]
    split_ifs with hvg
    · subst hvg
      have := one_le_pairing_supportIndicator w.cone_subset hv hg0
      omega
    · have hnn : 0 ≤ pairing (supportIndicator ξ R₀) v := by
        unfold pairing
        refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ (generator_coord_of_cone_subset_localCone w.cone_subset hv i).1
        unfold supportIndicator
        split_ifs <;> norm_num
      omega

open Classical in
theorem order_coordinate (hD : RayComponentDictionary k) (hS : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {Δ₀ Δ : RegularFan m} (hF : _root_.Desingularization.WeakFactorization.ToroidalFans.IsFanOf X ξ Δ₀)
    (hr : Δ.IsRefinement Δ₀) (hp : Δ.IsProjectiveOver Δ₀) (hV : AdmissibleModel X D (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ)) {R₀ : Subalgebra k K}
    {σ : Finset (Fin m → ℤ)} {R' : Subalgebra k K} (w : ChartWitness X D ξ Δ R₀ σ R') {x : Fin m → Kˣ}
    (hx : DivisorCoordinates X D ξ R₀ x) {b : Module.Basis (Fin m) ℤ (Fin m → ℤ)} (hb : (σ : Set (Fin m → ℤ)) ⊆ Set.range b)
    {ζ₀ : Subalgebra k K} (h₀ : ζ₀ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ) (_root_.Desingularization.LogRegularModels.pullback X D) R') {g : Fin m → ℤ} (hg : g ∈ σ)
    (hg₀ : ∀ a ∈ _root_.Desingularization.LogRegularModels.monomials D R₀, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X D) ζ₀ a = ∑ i, g i * Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) a)
    {ζ : Subalgebra k K} (hζ : ζ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ) (_root_.Desingularization.LogRegularModels.pullback X D) R') :
    Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X D) ζ (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x (dualVectorOf b g)) = if ζ = ζ₀ then 1 else 0 := by
  have hgb : g ∈ Set.range b := hb (Finset.mem_coe.2 hg)
  by_cases hz : ζ = ζ₀
  · subst hz
    rw [if_pos rfl, ord_component_laurent_eq_pairing hS hV w hx hζ hg hg₀, pairing_dualVectorOf b hgb hgb, if_pos rfl]
  · rw [if_neg hz]
    obtain ⟨g', hg', hζg', hχ⟩ := exists_ray hD hS hF hr hp hV w hx hζ
    rw [hχ, pairing_dualVectorOf b hgb (hb (Finset.mem_coe.2 hg')), if_neg]
    intro hgg
    subst hgg
    exact hz (ray_injective hD hS hF hr hp w hζ h₀ hg' hζg' hg₀)

end
end Desingularization.WeakFactorization.StarSubdivision

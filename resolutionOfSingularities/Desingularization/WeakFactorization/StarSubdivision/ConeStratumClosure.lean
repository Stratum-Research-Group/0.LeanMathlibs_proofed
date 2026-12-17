import Desingularization.WeakFactorization.StarSubdivision.ConeStrata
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
open IsLocalRing Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {n : ℕ} {z : Fin n → R}

theorem isRegularLocalRing_quotient_span_image (hspan : Ideal.span (Set.range z) = maximalIdeal R) (hdim : ringKrullDim R = n)
    (S : Finset (Fin n)) : IsRegularLocalRing (R ⧸ Ideal.span (z '' (S : Set (Fin n)))) := by
  classical
  set I := Ideal.span (z '' (S : Set (Fin n))) with hI
  have hzm : ∀ i, z i ∈ maximalIdeal R := fun i => hspan ▸ Ideal.subset_span ⟨i, rfl⟩
  have hIm : I ≤ maximalIdeal R := Ideal.span_le.mpr (by rintro _ ⟨i, -, rfl⟩; exact hzm i)
  have hItop : I ≠ ⊤ := fun h => (maximalIdeal.isMaximal R).ne_top (top_le_iff.mp (h ▸ hIm))
  haveI : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hItop
  haveI : IsLocalRing (R ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  have hmQ : maximalIdeal (R ⧸ I) =
      Ideal.span ((Ideal.Quotient.mk I ∘ z) '' ((Sᶜ : Finset (Fin n)) : Set (Fin n))) := by
    rw [← IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective,
      ← hspan, Ideal.map_span]
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      by_cases hi : i ∈ S
      · have : Ideal.Quotient.mk I (z i) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, hi, rfl⟩)
        rw [this]
        exact Ideal.zero_mem _
      · exact Ideal.subset_span ⟨i, by simpa using hi, rfl⟩
    · apply Ideal.span_mono
      rintro _ ⟨i, -, rfl⟩
      exact ⟨z i, ⟨i, rfl⟩, rfl⟩
  have h1 : (maximalIdeal (R ⧸ I)).spanFinrank ≤ n - S.card := by
    rw [hmQ]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)).trans ?_
    refine (Set.ncard_image_le (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset, Finset.card_compl, Fintype.card_fin]
  have h2 := ringKrullDim_le_ringKrullDim_quotient_add_card (S.image z) (by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact hzm i)
  rw [Finset.coe_image, ← hI, hdim] at h2
  have h3 : (S.image z).card ≤ S.card := Finset.card_image_le
  have h4 := ringKrullDim_le_spanFinrank_maximalIdeal (R ⧸ I)
  have h5 := ringKrullDim_nonneg_of_nontrivial (R := R ⧸ I)
  generalize ringKrullDim (R ⧸ I) = d at *
  generalize (maximalIdeal (R ⧸ I)).spanFinrank = s at *
  induction d using WithBot.recBotCoe with
  | bot => exact absurd h5 (by simp)
  | coe d =>
    induction d using ENat.recTopCoe with
    | top =>
      exfalso
      have h4' : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ ((s : ℕ∞) : WithBot ℕ∞) := by exact_mod_cast h4
      exact ENat.natCast_ne_top _ (top_le_iff.mp (WithBot.coe_le_coe.mp h4'))
    | coe d =>
      norm_cast at h2 h4 ⊢
      omega

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem span_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : _root_.Desingularization.LogRegularModels.spanIn R S ⊆ R := by
  intro x hx
  change x ∈ (Submodule.span R S : Set K) at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact h hy
  | zero => exact R.zero_mem
  | add a b _ _ ha hb => exact R.add_mem ha hb
  | smul r a _ ha =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact R.mul_mem r.2 ha

theorem mul_mem_span {R : Subalgebra k K} {T : Set K} {t a : K} (ht : t ∈ T) (ha : a ∈ R) :
    a * t ∈ _root_.Desingularization.LogRegularModels.spanIn R T := by
  change a * t ∈ (Submodule.span R T : Set K)
  have e : a * t = (⟨a, ha⟩ : R) • t := by rw [Subalgebra.smul_def, smul_eq_mul]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ht)

theorem span_subset_of_subset_span {R : Subalgebra k K} {S T : Set K} (h : S ⊆ _root_.Desingularization.LogRegularModels.spanIn R T) : _root_.Desingularization.LogRegularModels.spanIn R S ⊆ _root_.Desingularization.LogRegularModels.spanIn R T := by
  intro x hx
  exact (Submodule.span_le.mpr h) hx

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]
  {X : _root_.Desingularization.LogRegularModels.Model k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {m : ℕ} {ξ : Fin m → Subalgebra k K}

theorem exists_component_order_pos {V : _root_.Desingularization.LogRegularModels.Model k K} (hV : AdmissibleModel X D V) {R : Subalgebra k K} (hR : R ∈ V) {μ : K}
    (hμ : μ ∈ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X D) R) (hnu : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R μ) :
    ∃ ζ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X D) R, 0 < Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X D) ζ μ := by
  by_contra hne
  push Not at hne
  have h1 := one_mem_monomials_of_subset (pullback_subset hV hR)
  have hdiv := ((local_toric_charts k).div K X D V hV.goodSet R hR μ hμ 1 h1).mpr (fun ζ hζ => by
    have hc : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsBoundaryComponent
        (_root_.Desingularization.LogRegularModels.pullback X D) ζ := hζ.2.2
    rw [order_one hc]
    exact hne ζ hζ)
  apply hnu
  refine ⟨hμ.1, hμ.2.1, ?_⟩
  simpa [one_div] using hdiv

theorem order_nonneg {V : _root_.Desingularization.LogRegularModels.Model k K} (hV : AdmissibleModel X D V) {R : Subalgebra k K} (hR : R ∈ V) {μ : K}
    (hμ : μ ∈ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X D) R) {ζ : Subalgebra k K} (hζ : ζ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X D) R) :
    0 ≤ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X D) ζ μ := by
  have h1 := one_mem_monomials_of_subset (pullback_subset hV hR)
  have hdiv := ((local_toric_charts k).div K X D V hV.goodSet R hR 1 h1 μ hμ).mp (by simpa using hμ.1)
  have hc : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsBoundaryComponent
      (_root_.Desingularization.LogRegularModels.pullback X D) ζ := hζ.2.2
  have := hdiv ζ hζ
  rwa [order_one hc] at this

private theorem spanIn_mono_of_le' {R S : Subalgebra k K} (h : R ≤ S) {T : Set K} :
    _root_.Desingularization.LogRegularModels.spanIn R T ⊆ _root_.Desingularization.LogRegularModels.spanIn S T := by
  intro y hy
  change y ∈ (Submodule.span R T : Set K) at hy
  change y ∈ (Submodule.span S T : Set K)
  induction hy using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span hz
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul r a _ ha =>
    have hr : r • a = (⟨r, h r.2⟩ : S) • a := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def]
    rw [hr]
    exact Submodule.smul_mem _ _ ha

private theorem mul_mem_spanIn' {R : Subalgebra k K} {T : Set K} {r y : K} (hr : r ∈ R)
    (hy : y ∈ _root_.Desingularization.LogRegularModels.spanIn R T) :
    r * y ∈ _root_.Desingularization.LogRegularModels.spanIn R T := by
  change y ∈ (Submodule.span R T : Set K) at hy
  change r * y ∈ (Submodule.span R T : Set K)
  have e : r * y = (⟨r, hr⟩ : R) • y := by rw [Subalgebra.smul_def, smul_eq_mul]
  rw [e]
  exact Submodule.smul_mem _ _ hy

theorem coneStratum_closure (hX : ExistsDivisorCoordinates k) (hD : RayComponentDictionary k) (hS : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {Δ₀ Δ : RegularFan m}
    (hF : _root_.Desingularization.WeakFactorization.ToroidalFans.IsFanOf X ξ Δ₀) (hr : Δ.IsRefinement Δ₀) (hp : Δ.IsProjectiveOver Δ₀) (hV : AdmissibleModel X D (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ))
    {R₀ : Subalgebra k K} {σ : Finset (Fin m → ℤ)} {R' : Subalgebra k K} (w : ChartWitness X D ξ Δ R₀ σ R')
    {x : Fin m → Kˣ} (hx : DivisorCoordinates X D ξ R₀ x) {b : Module.Basis (Fin m) ℤ (Fin m → ℤ)}
    (hb : (σ : Set (Fin m → ℤ)) ⊆ Set.range b) {τ : Finset (Fin m → ℤ)} {η : Subalgebra k K}
    (hη : IsConeStratum X D ξ (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ) τ η) (hle : R' ≤ η) :
    Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η R' = _root_.Desingularization.LogRegularModels.spanIn R' ((fun ρ => Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x (dualVectorOf b ρ)) '' (τ : Set (Fin m → ℤ))) ∧
      (idealAt R' (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η)).IsPrime ∧ IsRegularLocalRing (R' ⧸ idealAt R' (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η)) := by
  classical
  set V := _root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ with hVdef
  set π := _root_.Desingularization.LogRegularModels.pullback X D with hπdef
  have hB := ChartProperties.subalgebraSpectrumProperties k
  have hLT := local_toric_charts k
  have hVar : _root_.Desingularization.LogRegularModels.IsNormalVariety V := hV.isVariety
  have pointV : ∀ R ∈ V, ∃ A, _root_.Desingularization.LogRegularModels.IsAffineChart A ∧
      R ∈ _root_.Desingularization.LogRegularModels.spec A ∧ _root_.Desingularization.LogRegularModels.spec A ⊆ V := by
    intro R hR
    obtain ⟨⟨s, -, -, hsA, hVs⟩, -⟩ := hVar
    have hR' := hR
    rw [hVs] at hR'
    simp only [Set.mem_iUnion] at hR'
    obtain ⟨A, hAs, hRA⟩ := hR'
    refine ⟨A, hsA A hAs, hRA, ?_⟩
    intro S hS
    rw [hVs]
    simp only [Set.mem_iUnion]
    exact ⟨A, hAs, hS⟩
  have hR'V : R' ∈ V := w.mem_toricModel
  have hηV : η ∈ V := hη.1
  have hR'loc : IsLocalSubalgebra R' := w.isLocal
  have hηloc : IsLocalSubalgebra η := NormalVarietyProperties.isLocalSubalgebra_of_mem_variety hB hVar hηV
  have hηspec : η ∈ _root_.Desingularization.LogRegularModels.spec R' := by
    obtain ⟨A, -, hR'A, hAV⟩ := pointV R' hR'V
    obtain ⟨R'', ⟨hR''s, hdom⟩, -⟩ := Localizations.existsUnique_mem_spec_dominates hηloc hle
    have hR''V : R'' ∈ V := hAV (hB.trans hR'A hR''s)
    have := NormalVarietyProperties.eq_of_dominates_of_mem_variety hB hVar hR''V hηV hηloc hdom
      (NormalVarietyProperties.dominates_refl η)
    rwa [this] at hR''s
  obtain ⟨p, hpP, hpmem, hηeq, -⟩ := hB.atPrime hle hηspec
  have hgood := hV.goodSet
  have ptV : ∀ R ∈ V, IsPoint R := fun R hR => by
    obtain ⟨A, hA, hRA, -⟩ := pointV R hR
    exact ⟨A, hA, hRA⟩
  
  set e : (Fin m → ℤ) → K := fun ρ => Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x (dualVectorOf b ρ) with he
  
  have rayFacts : ∀ ζ ∈ components V π η, ∀ ρ, HasOrderVector X D ξ ζ ρ →
      ζ ∈ components V π R' ∧ ρ ∈ σ ∧
      (∀ a ∈ _root_.Desingularization.LogRegularModels.monomials D R₀, ord π ζ a = ∑ i, ρ i * ord D (ξ i) a) ∧
      (∀ ζ' ∈ components V π R', ord π ζ' (e ρ) = if ζ' = ζ then 1 else 0) := by
    intro ζ hζ ρ hρ
    have hζR' : ζ ∈ components V π R' := mem_components_of_le hle hζ
    obtain ⟨g, hgσ, hgf, -⟩ := exists_ray hD hS hF hr hp hV w hx hζR'
    have hρg : ρ = g := order_vector_eq_ray hX hS w hx hζR' hgσ hgf hρ
    subst hρg
    exact ⟨hζR', hgσ, hgf, fun ζ' hζ' => order_coordinate hD hS hF hr hp hV w hx hb hζR' hgσ hgf hζ'⟩
  have eMono : ∀ ρ ∈ σ, e ρ ∈ _root_.Desingularization.LogRegularModels.monomials π R' :=
    fun ρ hρ => coordinate_mem_pullback_monomials hS w hx hb hρ
  
  have eNonunit : ∀ ρ ∈ τ, e ρ ∈ _root_.Desingularization.LogRegularModels.nonUnits η := by
    intro ρ hρτ
    obtain ⟨ζ, hζ, hρ⟩ := hη.2.2.2 ρ hρτ
    obtain ⟨hζR', hρσ, -, hord⟩ := rayFacts ζ hζ ρ hρ
    refine ⟨hle (eMono ρ hρσ).1, fun hu => ?_⟩
    have huζ : _root_.Desingularization.LogRegularModels.IsUnitIn ζ (e ρ) :=
      ⟨hζ.2.1 hu.1, hu.2.1, hζ.2.1 hu.2.2⟩
    have h1 := ((hLT.ordF K π ζ (ptV ζ hζ.1) hζ.2.2).2 (e ρ) huζ 1)
    rw [mul_one, order_one hζ.2.2, hord ζ hζR', if_pos rfl] at h1
    exact one_ne_zero h1
  have hτσ : τ ⊆ σ := (le_coneStratum hX hD hS hF hr hp hV w hx hη hle).1
  have eNe : ∀ ρ ∈ σ, e ρ ≠ 0 := fun ρ h => (eMono ρ h).2.1
  
  have genSpan : ∀ m' ∈ _root_.Desingularization.LogRegularModels.nonUnits η ∩
      _root_.Desingularization.LogRegularModels.monomials π η,
      m' ∈ _root_.Desingularization.LogRegularModels.spanIn η (e '' (τ : Set (Fin m → ℤ))) := by
    rintro m' ⟨hm'nu, hm'⟩
    obtain ⟨m0, hm0, hu⟩ := (hLT.gen K X D V hgood R' hR'V η hηV hle).2 m' hm'
    obtain ⟨ζ, hζ, hpos⟩ := exists_component_order_pos hV hηV hm' hm'nu.2
    obtain ⟨ρ, hρτ, hρ⟩ := hη.2.2.1 ζ hζ
    obtain ⟨hζR', hρσ, -, hord⟩ := rayFacts ζ hζ ρ hρ
    have hm0ne : m0 ≠ 0 := hm0.2.1
    have heρ : e ρ ≠ 0 := eNe ρ hρσ
    have hsplit : m' = m' / m0 * m0 := by field_simp
    have huζ : _root_.Desingularization.LogRegularModels.IsUnitIn ζ (m' / m0) :=
      ⟨hζ.2.1 hu.1, hu.2.1, hζ.2.1 hu.2.2⟩
    have hordeq : ord π ζ m' = ord π ζ m0 := by
      conv_lhs => rw [hsplit]
      exact (hLT.ordF K π ζ (ptV ζ hζ.1) hζ.2.2).2 _ huζ m0
    have hdiv : m0 / e ρ ∈ R' := (hLT.div K X D V hgood R' hR'V (e ρ) (eMono ρ hρσ) m0 hm0).mpr (by
      intro ζ' hζ'
      rw [hord ζ' hζ']
      split_ifs with h
      · subst h
        have h2 : 0 < ord π ζ' m0 := hordeq ▸ hpos
        show 1 ≤ ord π ζ' m0
        omega
      · exact order_nonneg hV hR'V hm0 hζ')
    have heq : m' = (m' / m0 * (m0 / e ρ)) * e ρ := by field_simp
    rw [heq]
    exact mul_mem_span ⟨ρ, hρτ, rfl⟩ (η.mul_mem hu.1 (hle hdiv))
  
  have supset : _root_.Desingularization.LogRegularModels.spanIn R' (e '' (τ : Set (Fin m → ℤ))) ⊆
      Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η R' := by
    intro f hf
    refine ⟨span_subset (by rintro _ ⟨ρ, hρτ, rfl⟩; exact (eMono ρ (hτσ hρτ)).1) hf, fun _ => ?_⟩
    rw [← hB.nonU_add hηloc]
    exact Submodule.span_mono (by rintro _ ⟨ρ, hρτ, rfl⟩; exact eNonunit ρ hρτ) (spanIn_mono_of_le' hle hf)
  
  obtain ⟨C, hC⟩ := snc_at_chart hD hS hF hr hp hV w hx
  have hCs : Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord C := hC
  have hj : ∀ ρ ∈ τ, ∃ j, _root_.Desingularization.LogRegularModels.IsUnitIn R' (e ρ / C.e j) := by
    intro ρ hρτ
    obtain ⟨ζ, hζ, hρ⟩ := hη.2.2.2 ρ hρτ
    obtain ⟨hζR', hρσ, hf, -⟩ := rayFacts ζ hζ ρ hρ
    exact coordinate_order_eq hD hS hF hr hp hV w hx hb hζR' hρσ hf C hCs
  choose J hJ using hj
  set A : Finset (Fin C.r) := τ.attach.image (fun ρ => J ρ.1 ρ.2) with hAdef
  set Cset : Set K := (fun i => (C.e i : K)) '' (A : Set (Fin C.r)) with hCset
  have spanEq : _root_.Desingularization.LogRegularModels.spanIn R' (e '' (τ : Set (Fin m → ℤ))) =
      _root_.Desingularization.LogRegularModels.spanIn R' Cset := by
    apply Set.Subset.antisymm
    · apply span_subset_of_subset_span
      rintro _ ⟨ρ, hρτ, rfl⟩
      have hu := hJ ρ hρτ
      have hne : (C.e (J ρ hρτ) : K) ≠ 0 := by
        intro h0; apply hu.2.1; rw [h0, div_zero]
      have heq : e ρ = (e ρ / C.e (J ρ hρτ)) * C.e (J ρ hρτ) := by field_simp
      rw [heq]
      exact mul_mem_span ⟨J ρ hρτ, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨ρ, hρτ⟩, Finset.mem_attach _ _, rfl⟩), rfl⟩ hu.1
    · apply span_subset_of_subset_span
      rintro _ ⟨i, hiA, rfl⟩
      obtain ⟨⟨ρ, hρτ⟩, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hiA)
      have hu := hJ ρ hρτ
      have heρ : e ρ ≠ 0 := eNe ρ (hτσ hρτ)
      have hne : (C.e (J ρ hρτ) : K) ≠ 0 := by
        intro h0; apply hu.2.1; rw [h0, div_zero]
      have heq : (C.e (J ρ hρτ) : K) = (e ρ / C.e (J ρ hρτ))⁻¹ * e ρ := by field_simp
      beta_reduce
      rw [heq]
      exact mul_mem_span ⟨ρ, hρτ, rfl⟩ hu.2.2
  
  haveI : IsLocalRing R' := hB.loc_iff.mp hR'loc
  have hR'pt := ptV R' hR'V
  haveI : IsNoetherianRing R' := (ValuativeCriterion.isLocalRing_isNoetherianRing_of_isPoint hR'pt).2.1
  set z := Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.parameterCoords C hCs with hz
  have hspan : Ideal.span (Set.range z) = IsLocalRing.maximalIdeal R' :=
    Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.span_range_parameterCoords_eq_maximalIdeal C hCs
  have hdim : ringKrullDim R' = ((C.r + C.c : ℕ) : WithBot ℕ∞) :=
    Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.ringKrullDim_eq_latticeRank_add_numFreeParams
      (LogCharts.LogChartProperties.dimensionFormulaAtPoint k) C hR'pt
  set Fc := Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.faceIndices A (∅ : Finset (Fin C.c)) with hFc
  set Qp : Ideal R' := Ideal.span (z '' (Fc : Set (Fin (C.r + C.c)))) with hQp
  have hQprime : Qp.IsPrime := Desingularization.NormalCrossings.CoordinateIdeals.isPrime_span_image hspan hdim Fc
  have hQreg : IsRegularLocalRing (R' ⧸ Qp) := isRegularLocalRing_quotient_span_image hspan hdim Fc
  have memQ : ∀ r : R', (r : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R' Cset ↔ r ∈ Qp := by
    have himg := Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.image_parameterCoords_faceIndices C hCs A ∅
    simp only [Finset.coe_empty, Set.image_empty, Set.union_empty] at himg
    intro r
    rw [hCset, ← himg]
    change (r : K) ∈ (Submodule.span R' (((↑) : R' → K) '' (z '' (Fc : Set (Fin (C.r + C.c))))) : Set K) ↔
      r ∈ Submodule.span R' (z '' (Fc : Set (Fin (C.r + C.c))))
    have hlin : (((↑) : R' → K) '' (z '' (Fc : Set (Fin (C.r + C.c))))) =
        (Algebra.linearMap R' K) '' (z '' (Fc : Set (Fin (C.r + C.c)))) := rfl
    rw [hlin, Submodule.span_image, SetLike.mem_coe, Submodule.mem_map]
    constructor
    · rintro ⟨y, hy, hyr⟩
      have : y = r := Subtype.ext hyr
      rwa [← this]
    · intro hr
      exact ⟨r, hr, rfl⟩
  have hone : (1 : R') ∉ p := fun h => hpP.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  have QleP : Qp ≤ p := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    have h1 : ((z i : R') : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R' Cset :=
      (memQ _).mpr (Ideal.subset_span ⟨i, hi, rfl⟩)
    rw [← spanEq] at h1
    exact (hpmem _).mpr ((supset h1).2 hle).2
  
  have locη : ∀ a ∈ η, ∃ s : R', s ∉ p ∧ (s : K) * a ∈ R' := by
    intro a ha
    rw [hηeq] at ha
    unfold _root_.Desingularization.LogRegularModels.localizationAt at ha
    induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with hy | ⟨c, hc, rfl⟩
      · exact ⟨1, hone, by simpa using hy⟩
      · have hcu : _root_.Desingularization.LogRegularModels.IsUnitIn η (c : K) := by
          by_contra hn
          exact hc ((hpmem c).mpr hn)
        refine ⟨c, hc, ?_⟩
        rw [mul_inv_cancel₀ hcu.2.1]
        exact R'.one_mem
    | algebraMap r => exact ⟨1, hone, by simpa using R'.algebraMap_mem r⟩
    | add y₁ y₂ _ _ h₁ h₂ =>
      obtain ⟨s₁, hs₁, hy₁⟩ := h₁
      obtain ⟨s₂, hs₂, hy₂⟩ := h₂
      refine ⟨s₁ * s₂, fun h => (hpP.mem_or_mem h).elim hs₁ hs₂, ?_⟩
      have : ((s₁ * s₂ : R') : K) * (y₁ + y₂) = (s₂ : K) * ((s₁ : K) * y₁) + (s₁ : K) * ((s₂ : K) * y₂) := by
        push_cast; ring
      rw [this]
      exact R'.add_mem (R'.mul_mem s₂.2 hy₁) (R'.mul_mem s₁.2 hy₂)
    | mul y₁ y₂ _ _ h₁ h₂ =>
      obtain ⟨s₁, hs₁, hy₁⟩ := h₁
      obtain ⟨s₂, hs₂, hy₂⟩ := h₂
      refine ⟨s₁ * s₂, fun h => (hpP.mem_or_mem h).elim hs₁ hs₂, ?_⟩
      have : ((s₁ * s₂ : R') : K) * (y₁ * y₂) = ((s₁ : K) * y₁) * ((s₂ : K) * y₂) := by
        push_cast; ring
      rw [this]
      exact R'.mul_mem hy₁ hy₂
  
  have contr : ∀ v ∈ _root_.Desingularization.LogRegularModels.spanIn η (e '' (τ : Set (Fin m → ℤ))),
      ∃ s : R', s ∉ p ∧ (s : K) * v ∈ _root_.Desingularization.LogRegularModels.spanIn R' (e '' (τ : Set (Fin m → ℤ))) := by
    intro v hv
    change v ∈ (Submodule.span η (e '' (τ : Set (Fin m → ℤ))) : Set K) at hv
    induction hv using Submodule.span_induction with
    | mem y hy =>
      refine ⟨1, hone, ?_⟩
      rw [OneMemClass.coe_one, one_mul]
      exact (Submodule.subset_span hy : y ∈ Submodule.span R' _)
    | zero =>
      refine ⟨1, hone, ?_⟩
      rw [mul_zero]
      exact (Submodule.zero_mem _ : (0 : K) ∈ Submodule.span R' _)
    | add y₁ y₂ _ _ h₁ h₂ =>
      obtain ⟨s₁, hs₁, hy₁⟩ := h₁
      obtain ⟨s₂, hs₂, hy₂⟩ := h₂
      refine ⟨s₁ * s₂, fun h => (hpP.mem_or_mem h).elim hs₁ hs₂, ?_⟩
      have : ((s₁ * s₂ : R') : K) * (y₁ + y₂) = (s₂ : K) * ((s₁ : K) * y₁) + (s₁ : K) * ((s₂ : K) * y₂) := by
        push_cast; ring
      rw [this]
      exact Submodule.add_mem (Submodule.span R' _) (mul_mem_spanIn' s₂.2 hy₁) (mul_mem_spanIn' s₁.2 hy₂)
    | smul c y _ h =>
      obtain ⟨s₁, hs₁, hc⟩ := locη c c.2
      obtain ⟨s₂, hs₂, hy⟩ := h
      refine ⟨s₁ * s₂, fun h => (hpP.mem_or_mem h).elim hs₁ hs₂, ?_⟩
      have : ((s₁ * s₂ : R') : K) * (c • y) = ((s₁ : K) * c) * ((s₂ : K) * y) := by
        rw [Subalgebra.smul_def, smul_eq_mul]; push_cast; ring
      rw [this]
      exact mul_mem_spanIn' hc hy
  have subset : Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η R' ⊆
      _root_.Desingularization.LogRegularModels.spanIn R' (e '' (τ : Set (Fin m → ℤ))) := by
    intro f hf
    obtain ⟨hfR', hfη⟩ := hf
    obtain ⟨-, n, hn⟩ := hη.2.1.2 (hfη hle)
    obtain ⟨s, hs, hsf⟩ := contr _ (span_subset_of_subset_span genSpan hn)
    rw [spanEq] at hsf
    have hmem : (s * ⟨f, hfR'⟩ ^ n : R') ∈ Qp := (memQ _).mp (by push_cast; exact hsf)
    rcases hQprime.mem_or_mem hmem with h | h
    · exact absurd (QleP h) hs
    · rw [spanEq]
      exact (memQ ⟨f, hfR'⟩).mpr (hQprime.mem_of_pow_mem n h)
  have mainEq : Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η R' =
      _root_.Desingularization.LogRegularModels.spanIn R' (e '' (τ : Set (Fin m → ℤ))) :=
    Set.Subset.antisymm subset supset
  have idealEq : idealAt R' (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η) = Qp := by
    show Ideal.span {y : R' | (y : K) ∈ Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η R'} = Qp
    rw [mainEq, spanEq]
    simp_rw [memQ]
    exact Ideal.span_eq Qp
  refine ⟨mainEq, ?_, ?_⟩
  · rw [idealEq]
    exact hQprime
  · rw [idealEq]
    exact hQreg

end
end Desingularization.WeakFactorization.StarSubdivision

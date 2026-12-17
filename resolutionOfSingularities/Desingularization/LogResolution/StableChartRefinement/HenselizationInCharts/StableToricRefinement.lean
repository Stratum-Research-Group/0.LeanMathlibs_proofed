import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.ToricMonomialization
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ProductCharts
import Desingularization.LogResolution.ThickLocalUniformization.TwistTaylorSeries
open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts Desingularization.LogResolution.ThickLocalUniformization.henselValues Desingularization.LogResolution.FFiniteRings.SharpClosureProperties
open Desingularization.LogResolution.PushedBall (normValuation adjoinTuple IsGaussTuple)

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {p : ℕ} [Fact p.Prime] [CharP Ω p] {κ : Subfield Ω} {K : IntermediateField k Ω}

theorem isBoundedAlgebraOverGround_centerRing_sup_adjoin (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (p : ℕ) [Fact p.Prime] [CharP Ω p] {C : ValuationChart (normValuation Ω) K}
    (hC : C.IsCenterOfFiniteType κ) {N : ℕ} {a : Fin N → Ω} (hG : Desingularization.LogResolution.PushedBall.IsGaussTuple (normValuation Ω) K.val a 1) :
    IsBoundedAlgebraOverGround p κ (C.R ⊔ Algebra.adjoin k (Set.range a)) :=
  (isBoundedAlgebraOverGround_centerRing hC).sup_adjoin_of_norm_le_one (valuation_algebraMap_eq_one p hk) fun i => le_of_eq (normValuation_eq_one_iff.1 (hG.1 i))

theorem isThick_adjoinTuple (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (p : ℕ) [Fact p.Prime] [CharP Ω p] {C : ValuationChart (normValuation Ω) K}
    (hC : C.IsCenterOfFiniteType κ) (hT : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.IsThick (normValuation Ω) K) {N : ℕ} {a : Fin N → Ω} (hG : Desingularization.LogResolution.PushedBall.IsGaussTuple (normValuation Ω) K.val a 1) : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.IsThick (normValuation Ω) (adjoinTuple K a) := by
  obtain ⟨A, hA, -⟩ := hC
  refine (isThick_iff_isThick_adjoin_of_isGaussTuple p hk ⟨A, hA⟩ ⟨fun i h => ?_, fun P d => ?_⟩).1 hT
  · have := hG.1 i; rw [h, map_zero] at this; exact zero_ne_one this
  · have := hG.2 P d
    simp only [hG.1]; exact this

variable [CompleteSpace Ω] [IsAlgClosed Ω]

theorem exists_finset_map_mem_of_isUniformlyNearIdOn (p : ℕ) [Fact p.Prime] [CharP Ω p] {C : ValuationChart (normValuation Ω) K} (hC : C.IsCenterOfFiniteType κ) :
    ∃ T : Finset Ω, (∀ f ∈ T, f ∈ C.R) ∧ ∀ (B : Subalgebra k Ω) (H : IsBoundedAlgebraOverGround p κ B) (h : Ω ≃ₐ[k] Ω), (∀ z, ‖h z‖ = ‖z‖) →
      IsUniformlyNearIdOn κ h → (∀ f ∈ T, h f ∈ H.henselizationSubalgebra) → ∀ f ∈ C.R, h f ∈ H.henselizationSubalgebra := by
  classical
  have H0 : IsBoundedAlgebraOverGround p κ C.R := isBoundedAlgebraOverGround_centerRing hC
  obtain ⟨e, ⟨t⟩⟩ := exists_taylorDatum_of_frobenius_finite p κ H0.ff
  obtain ⟨A, hA, hR⟩ := hC
  obtain ⟨S, hS⟩ := hA.exists_finset_eq_adjoin_union
  have hAR : ∀ f ∈ A, f ∈ C.R := fun f hf => by
    have : f ∈ (C.R : Set Ω) := by rw [hR]; exact le_centerSubalgebra A hf
    exact this
  refine ⟨S ∪ Finset.univ.image fun b => (t.s b : Ω), fun f hf => ?_, fun B H h hi hl hT f hf => ?_⟩
  · rcases Finset.mem_union.1 hf with hf | hf
    · exact hAR f (hS ▸ Algebra.subset_adjoin (Or.inr hf))
    · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hf; exact H0.gr _ (t.s b).2
  · have hκ : ∀ c : κ, h c ∈ H.henselizationSubalgebra := H.apply_mem_of_pBasis_mem t (((h : Ω ≃+* Ω) : Ω →+* Ω).comp κ.subtype)
      (hl.imp fun ρ hρ => ⟨hρ.1, fun c => hρ.2 c c.2⟩)
      fun b => hT _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ b)))
    have hA' : A ≤ H.henselizationSubalgebra.comap (h : Ω →ₐ[k] Ω) := by
      rw [hS]; refine Algebra.adjoin_le ?_
      rintro z (hz | hz)
      exacts [hκ ⟨z, hz⟩, hT z (Finset.mem_union_left _ hz)]
    have : f ∈ centerLocalization (normValuation Ω) A := by rw [← hR]; exact hf
    obtain ⟨u, hu, d, hd, h1, rfl⟩ := this
    rw [map_div₀]; exact H.div_mem (hA' hu) (hA' hd) (by rw [hi]; exact normValuation_eq_one_iff.1 h1)

def algEquivOrSymm {n : ℕ} (g : Fin n → Ω ≃ₐ[k] Ω) (t : Fin n) : Bool → Ω ≃ₐ[k] Ω
  | true => g t
  | false => (g t).symm

theorem isStableOnHenselization_of_isToricRefinement (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (hD : ChartGroundedOfDenOverOrLE k Ω (normValuation Ω)) {C C' : ValuationChart (normValuation Ω) K} (hC : C.IsCenterOfFiniteType κ) (hR : IsToricRefinement C C') {N : ℕ} {a : Fin N → Ω}
    (hG : Desingularization.LogResolution.PushedBall.IsGaussTuple (normValuation Ω) K.val a 1) (g : Ω ≃ₐ[k] Ω) (hi : ∀ z, ‖g z‖ = ‖z‖) (ha : ∀ i, g (a i) = a i) (hl : IsUniformlyNearIdOn κ g)
    (h1 : ∀ h ∈ ({g, g.symm} : Set (Ω ≃ₐ[k] Ω)), (∀ f ∈ C.R, h f ∈ localHenselization κ (C'.R ⊔ Algebra.adjoin k (Set.range a))) ∧
      ∀ i, h (C.x i) / C.x i ∈ localHenselization κ (C'.R ⊔ Algebra.adjoin k (Set.range a)))
    (C'' : ValuationChart (normValuation Ω) K) (h'' : C'' = C' ∨ IsToricRefinement C' C'') : IsStableOnHenselization κ C'' a g := by
  have hC' : C'.IsCenterOfFiniteType κ := (hD κ K C').2 C hC hR.1
  have H' := isBoundedAlgebraOverGround_centerRing_sup_adjoin hk p hC' hG
  obtain ⟨hA, hA'⟩ := map_mem_of_isToricRefinement hR H' g hi (fun f hf => H'.mem_henselizationSubalgebra_iff.2 ((h1 g (Or.inl rfl)).1 f hf))
    fun i => H'.mem_henselizationSubalgebra_iff.2 ((h1 g (Or.inl rfl)).2 i)
  obtain ⟨hB, hB'⟩ := map_mem_of_isToricRefinement hR H' g.symm (norm_symm_apply_of_isometry hi) (fun f hf => H'.mem_henselizationSubalgebra_iff.2 ((h1 _ (Or.inr rfl)).1 f hf))
    fun i => H'.mem_henselizationSubalgebra_iff.2 ((h1 _ (Or.inr rfl)).2 i)
  rcases h'' with rfl | hT
  · exact isStableOnHenselization_of_maps_mem _ H' g hi ha hl hA hB hA'
  · have H := isBoundedAlgebraOverGround_centerRing_sup_adjoin hk p ((hD κ K C'').2 C' hC' hT.1) hG
    have hsub : ∀ z ∈ H'.henselizationSubalgebra, z ∈ H.henselizationSubalgebra := fun z hz => H.mem_henselizationSubalgebra_iff.2 (localHenselization_mono κ (sup_le_sup_right hT.1.centerRing_le _) (H'.mem_henselizationSubalgebra_iff.1 hz))
    obtain ⟨h2, h2'⟩ := map_mem_of_isToricRefinement hT H g hi (fun f hf => hsub _ (hA f hf)) fun i => hsub _ (hA' i)
    obtain ⟨h3, -⟩ := map_mem_of_isToricRefinement hT H g.symm (norm_symm_apply_of_isometry hi) (fun f hf => hsub _ (hB f hf)) fun i => hsub _ (hB' i)
    exact isStableOnHenselization_of_maps_mem _ H g hi ha hl h2 h3 h2'

theorem existsToricRefinementStableAt (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (ho : IsNormSurjective Ω)
    (hT : ExistsToricRefinement k Ω (normValuation Ω)) (hD : ChartGroundedOfDenOverOrLE k Ω (normValuation Ω)) : ExistsToricRefinementStableAt k Ω := by
  classical
  intro κ K C hC hnt N a n g hc0 hG hg
  have H0 : IsBoundedAlgebraOverGround p κ C.R := isBoundedAlgebraOverGround_centerRing hC
  have hκK : ∀ c ∈ κ, c ∈ K := fun c hc => C.mem_of_mem_centerRing (H0.gr c hc)
  have hκ1 : ∀ c ∈ κ, ‖c‖ ≤ 1 := fun c hc => H0.le c (H0.gr c hc)
  have hiso : ∀ t β z, ‖algEquivOrSymm g t β z‖ = ‖z‖ := by
    intro t β z; cases β
    exacts [norm_symm_apply_of_isometry (hg t).1 z, (hg t).1 z]
  have hlk : ∀ t β, IsUniformlyNearIdOn κ (algEquivOrSymm g t β) := by
    intro t β; cases β
    exacts [isUniformlyNearIdOn_symm (hg t).1 (hg t).2.2.1, (hg t).2.2.1]
  have hsel : ∀ t β, ∀ z ∈ henselizationOver κ (normValuation Ω) (adjoinTuple K a), algEquivOrSymm g t β z ∈ henselizationOver κ (normValuation Ω) (adjoinTuple K a) := by
    intro t β z hz; cases β
    · rw [← (hg t).2.2.2] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      simpa [algEquivOrSymm] using hy
    · rw [← (hg t).2.2.2]; exact ⟨z, hz, rfl⟩
  obtain ⟨e, ⟨t₀⟩⟩ := exists_taylorDatum_of_frobenius_finite p κ H0.ff
  have e1 : κ ⊓ (adjoinTuple K a).toSubfield = κ := inf_eq_left.2 fun c hc => (le_sup_left : K ≤ adjoinTuple K a) (hκK c hc)
  obtain ⟨⟨E, hE⟩, hLE, -⟩ := NondegenerateZeros.sharpClosureProperties κ t₀ (adjoinTuple K a).toSubfield (fun c hc => (le_sup_left : K ≤ adjoinTuple K a) (hκK c hc))
    fun c hc => le_antisymm (hκ1 _ c.2) (by
      have := hκ1 _ (c⁻¹).2
      rwa [Subfield.coe_inv, norm_inv, inv_le_one₀ (norm_pos_iff.2 (by exact_mod_cast hc))] at this)
  have hE' : henselizationOver κ (normValuation Ω) (adjoinTuple K a) = E := by rw [henselizationOver, e1, hE]
  have hKF : ∀ f ∈ K, f ∈ henselizationOver κ (normValuation Ω) (adjoinTuple K a) := fun f hf => by
    rw [henselizationOver, e1]; exact hLE ((le_sup_left : K ≤ adjoinTuple K a) hf)
  obtain ⟨T, hTR, hT'⟩ := exists_finset_map_mem_of_isUniformlyNearIdOn p hC
  let z : (Fin n × Bool × T) ⊕ (Fin n × Bool × Fin C.r) → Ω := fun ι => match ι with
    | .inl q => algEquivOrSymm g q.1 q.2.1 q.2.2
    | .inr q => algEquivOrSymm g q.1 q.2.1 (C.x q.2.2) / C.x q.2.2
  have hz : ∀ ι, z ι ∈ henselizationOver κ (normValuation Ω) (adjoinTuple K a) ∧ ‖z ι‖ ≤ 1 := by
    rintro (⟨t, β, f⟩ | ⟨t, β, i⟩)
    · exact ⟨hsel t β _ (hKF _ (C.mem_of_mem_centerRing (hTR _ f.2))), by simp only [z]; rw [hiso]; exact H0.le _ (hTR _ f.2)⟩
    · have h2 := hKF _ (C.mem_of_mem_centerRing (C.x_mem i).1)
      have h1 := hsel t β _ h2
      rw [hE'] at h1 h2 ⊢
      exact ⟨div_mem h1 h2, by simp only [z]; rw [norm_div, hiso, div_self (norm_ne_zero_iff.2 (C.monomialCoords_ne_zero i))]⟩
  choose S hS hcap using fun ι => exists_finset_mem_localHenselization_adjoin hk hκK hκ1 hnt hG (hz ι).1 (hz ι).2
  choose Cs hCs hmem using fun q : Σ ι, S ι => exists_monomial_refinement_mem_of_numParamCoords_eq_zero hk p ho hT C hc0 (hS q.1 _ q.2.2).1 (hS q.1 _ q.2.2).2
  obtain ⟨C', hR, hle⟩ := exists_common_monomial_refinement hT C Cs hCs
  have H := isBoundedAlgebraOverGround_centerRing_sup_adjoin hk p ((hD κ K C').2 C hC hR.1) hG
  have hc : ∀ ι, z ι ∈ H.henselizationSubalgebra := fun ι => H.mem_henselizationSubalgebra_iff.2 (hcap ι C'.R (fun x hx => hle ⟨ι, x, hx⟩ (hmem ⟨ι, x, hx⟩))
    (fun x hx => normValuation_le_one_iff.1 (C'.valuation_le_one hx)) fun c hc => hR.1.centerRing_le (H0.gr c hc))
  have key : ∀ t β, (∀ f ∈ C.R, algEquivOrSymm g t β f ∈ localHenselization κ (C'.R ⊔ Algebra.adjoin k (Set.range a))) ∧
      ∀ i, algEquivOrSymm g t β (C.x i) / C.x i ∈ localHenselization κ (C'.R ⊔ Algebra.adjoin k (Set.range a)) := fun t β =>
    ⟨fun f hf => H.mem_henselizationSubalgebra_iff.1 (hT' _ H _ (hiso t β) (hlk t β) (fun f hf => hc (.inl (t, β, ⟨f, hf⟩))) f hf),
      fun i => H.mem_henselizationSubalgebra_iff.1 (hc (.inr (t, β, i)))⟩
  refine ⟨C', hR, fun t => isStableOnHenselization_of_isToricRefinement hk p hD hC hR hG (g t) (hg t).1 (hg t).2.1 (hg t).2.2.1 ?_ C' (Or.inl rfl)⟩
  rintro h (rfl | rfl)
  exacts [key t true, key t false]

theorem exists_chart_adjoinTuple (hP : ExistsChartAdjoinGaussUnits k Ω (normValuation Ω)) (C : ValuationChart (normValuation Ω) K) {N : ℕ} {a : Fin N → Ω} (hG : Desingularization.LogResolution.PushedBall.IsGaussTuple (normValuation Ω) K.val a 1) :
    ∃ D : ValuationChart (normValuation Ω) (adjoinTuple K a), D.R = centerRingAdjoin C a ∧ D.HasParams C.x C.y ∧ ∀ κ, C.IsCenterOfFiniteType κ → D.IsCenterOfFiniteType κ := by
  obtain ⟨D, h1, h2, h3, -⟩ := hP K C N a hG.1 fun P d => by simpa using hG.2 P d
  exact ⟨D, h1, h2, h3⟩

theorem exists_monomial_hull_localHenselization (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (p : ℕ) [Fact p.Prime] [CharP Ω p] (ho : IsNormSurjective Ω)
    (hP : ExistsChartAdjoinGaussUnits k Ω (normValuation Ω)) (hD : ChartGroundedOfDenOverOrLE k Ω (normValuation Ω)) {C : ValuationChart (normValuation Ω) K} (hC : C.IsCenterOfFiniteType κ) (hT : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.IsThick (normValuation Ω) K) {N : ℕ} {a : Fin N → Ω}
    (hG : Desingularization.LogResolution.PushedBall.IsGaussTuple (normValuation Ω) K.val a 1) (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization κ (C.R ⊔ Algebra.adjoin k (Set.range a)))
    (z : S) : ∃ E : Finset (Fin C.r → ℕ),
      (∀ b : ℝ, (∀ π, IsInUnitBall S C.x π → ‖π z‖ ≤ b) → ∀ α ∈ E, ‖∏ i, C.x i ^ α i‖ ≤ b) ∧
      ∀ μ ∈ K, ∀ C' : ValuationChart (normValuation Ω) K, C.IsDominatedBy C' → (∀ α ∈ E, (∏ i, C.x i ^ α i) / μ ∈ C'.R) →
        (z : Ω) / μ ∈ localHenselization κ (C'.R ⊔ Algebra.adjoin k (Set.range a)) := by
  classical
  obtain ⟨D, hDR, ⟨hr, -, hx, -⟩, -⟩ := exists_chart_adjoinTuple hP C hG
  have hTa := isThick_adjoinTuple hk p hC hT hG
  have hd := isNoetherianLocalClosure_centerRing hk p D hTa
  have hSD : (S : Set Ω) = localHenselization κ D.R := by rw [hS, hDR, localHenselization_centerSubalgebra]
  obtain ⟨E, -, h1, h2⟩ := exists_monomial_hull_of_subring (p := p) hk D (centerRingClosure D) hd.noeth hd.loc (toCenterRingClosure D) (fun _ => rfl)
    (adaptedCoordinatePoint_of_isPBasis ho D _ hd.loc (toCenterRingClosure D) (fun _ => rfl) hd.pb hd.max) S
    (fun x hx => mem_centerRingClosure_of_mem_localHenselization (κ := κ) D (isNoetherianRing_centerRing_and_small_mem_pow hk p D hTa).1 (hSD ▸ hx)) z
  have hm : ∀ α : Fin D.r → ℕ, ∏ i, D.x i ^ α i = ∏ i, C.x i ^ α (Fin.cast hr.symm i) := fun α =>
    Fintype.prod_equiv (finCongr hr) _ _ fun i => by rw [hx]; rfl
  refine ⟨E.image fun α i => α (Fin.cast hr.symm i), fun b hb β hβ => ?_, fun μ hμ C' hle hE => ?_⟩
  · obtain ⟨α, hα, rfl⟩ := Finset.mem_image.1 hβ
    rw [← hm]
    refine h1 b (fun π hπ => hb π ⟨hπ.1, fun i f hf => ?_⟩) α hα
    have e : D.x (Fin.cast hr.symm i) = C.x i := hx _
    rw [← e]; exact hπ.2 _ f (hf.trans e.symm)
  · obtain ⟨D', hD'R, -, hG'⟩ := exists_chart_adjoinTuple hP C' hG
    have hle' : D.R ≤ D'.R := by rw [hDR, hD'R]; exact centerSubalgebra_mono (sup_le_sup_right hle.centerRing_le _)
    rw [← localHenselization_centerSubalgebra]
    change _ ∈ localHenselization κ (centerRingAdjoin C' a)
    rw [← hD'R]
    refine div_mem_localHenselization_of_denominator_mem hk p (hG' κ ((hD κ K C').2 C hC hle)) hTa (localHenselization_mono κ hle' (hSD ▸ z.2))
      ((le_sup_left : K ≤ adjoinTuple K a) hμ) (h2 μ (centerRingClosure D') (Subring.topologicalClosure_mono hle') fun α hα => ?_)
    refine D'.R.toSubring.le_topologicalClosure ?_
    rw [hm]
    change _ ∈ D'.R
    rw [hD'R]
    exact le_centerSubalgebra _ ((le_sup_left : C'.R ≤ _) (hE _ (Finset.mem_image_of_mem _ hα)))

theorem existsStableToricRefinementOfBounds (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (ho : IsNormSurjective Ω)
    (hT : ExistsToricRefinement k Ω (normValuation Ω)) (hD : ChartGroundedOfDenOverOrLE k Ω (normValuation Ω)) (hP : ExistsChartAdjoinGaussUnits k Ω (normValuation Ω)) : ExistsStableToricRefinementOfBounds k Ω := by
  classical
  intro κ K C hC hTk A N a S n g hG hA hS hg hb
  have hmem : ∀ t β, algEquivOrSymm g t β ∈ ({g t, (g t).symm} : Set (Ω ≃ₐ[k] Ω)) := by
    intro t β; cases β
    exacts [Or.inr rfl, Or.inl rfl]
  have hiso : ∀ t β z, ‖algEquivOrSymm g t β z‖ = ‖z‖ := by
    intro t β z; cases β
    exacts [norm_symm_apply_of_isometry (hg t).1 z, (hg t).1 z]
  have hlk : ∀ t β, IsUniformlyNearIdOn κ (algEquivOrSymm g t β) := by
    intro t β; cases β
    exacts [isUniformlyNearIdOn_symm (hg t).1 (hg t).2.2, (hg t).2.2]
  obtain ⟨T, hTR, hT'⟩ := exists_finset_map_mem_of_isUniformlyNearIdOn p hC
  let f : T ⊕ Fin C.r → Ω := Sum.elim (fun x => x) C.x
  have hf : ∀ j, f j ∈ C.R := by rintro (x | i); exacts [hTR _ x.2, (C.x_mem i).1]
  choose d hdA hdm hfd using fun j => hA.2 _ (hf j)
  let m : (T ⊕ Fin C.r) ⊕ (T ⊕ Fin C.r) ⊕ Fin C.r → Ω :=
    Sum.elim (fun j => f j * d j) (Sum.elim d fun i => f (.inr i) * d (.inr i))
  let μ : (T ⊕ Fin C.r) ⊕ (T ⊕ Fin C.r) ⊕ Fin C.r → Ω := Sum.elim d (Sum.elim d fun i => f (.inr i) * d (.inr i))
  have hm : ∀ q, m q ∈ A := by rintro (j | j | i); exacts [hfd j, hdA j, hfd _]
  have hμ : ∀ q, μ q ∈ A ∧ C.IsMonomial (μ q) := by
    rintro (j | j | i); exacts [⟨hdA j, hdm j⟩, ⟨hdA j, hdm j⟩, ⟨hfd _, (C.isMonomial_monomialCoords i).mul (hdm _)⟩]
  have hq : ∀ q, m q / μ q ∈ C.R := by
    rintro (j | j | i)
    · change f j * d j / d j ∈ _; rw [mul_div_cancel_right₀ _ (hdm j).ne_zero]; exact hf j
    · change d j / d j ∈ _; rw [div_self (hdm j).ne_zero]; exact one_mem _
    · change μ (.inr (.inr i)) / μ (.inr (.inr i)) ∈ _; rw [div_self (hμ (.inr (.inr i))).2.ne_zero]; exact one_mem _
  choose E hE1 hE2 using fun (x : Fin n × Bool × ((T ⊕ Fin C.r) ⊕ (T ⊕ Fin C.r) ⊕ Fin C.r)) =>
    exists_monomial_hull_localHenselization hk p ho hP hD hC hTk hG S hS ⟨algEquivOrSymm g x.1 x.2.1 (m x.2.2), (hb _ _ (hmem _ _)).1 _ (hm _)⟩
  obtain ⟨C', hR, -, hdiv⟩ := exists_monomial_refinement_div_mem hT C E (fun x => μ x.2.2) (fun x => (hμ _).2) fun x =>
    hE1 x _ fun π hπ => ((hb _ _ (hmem x.1 x.2.1)).2 π hπ _ (hm x.2.2) _ (hμ x.2.2).1 (hμ _).2 (hq _) _
      ⟨_, (hb _ _ (hmem x.1 x.2.1)).1 _ (hμ x.2.2).1⟩ rfl rfl).2
  have H := isBoundedAlgebraOverGround_centerRing_sup_adjoin hk p ((hD κ K C').2 C hC hR.1) hG
  have hc : ∀ t β q, algEquivOrSymm g t β (m q) / μ q ∈ H.henselizationSubalgebra := fun t β q =>
    H.mem_henselizationSubalgebra_iff.2 (hE2 (t, β, q) _ (hμ q).2.mem C' hR.1 (hdiv (t, β, q)))
  have hu : ∀ t β j, ‖algEquivOrSymm g t β (d j) / d j‖ = 1 := fun t β j => by
    rw [norm_div, hiso, div_self (norm_ne_zero_iff.2 (hdm j).ne_zero)]
  have key : ∀ t β, (∀ f ∈ C.R, algEquivOrSymm g t β f ∈ localHenselization κ (C'.R ⊔ Algebra.adjoin k (Set.range a))) ∧
      ∀ i, algEquivOrSymm g t β (C.x i) / C.x i ∈ localHenselization κ (C'.R ⊔ Algebra.adjoin k (Set.range a)) := by
    intro t β
    have h0 : ∀ j, algEquivOrSymm g t β (d j) ≠ 0 := fun j => (map_ne_zero _).2 (hdm j).ne_zero
    refine ⟨fun y hy => H.mem_henselizationSubalgebra_iff.1 (hT' _ H _ (hiso t β) (hlk t β) (fun x hx => ?_) y hy), fun i => H.mem_henselizationSubalgebra_iff.1 ?_⟩
    · have := H.div_mem (hc t β (.inl (.inl ⟨x, hx⟩))) (hc t β (.inr (.inl (.inl ⟨x, hx⟩)))) (hu t β _)
      have d0 := (hdm (.inl ⟨x, hx⟩)).ne_zero
      have h0' := h0 (.inl ⟨x, hx⟩)
      convert this using 1
      simp only [m, μ, f, Sum.elim_inl, Sum.elim_inr, map_mul]; field_simp
    · have := H.div_mem (hc t β (.inr (.inr i))) (hc t β (.inr (.inl (.inr i)))) (hu t β _)
      have d0 := (hdm (.inr i)).ne_zero
      have h0' := h0 (.inr i)
      have x0 := C.monomialCoords_ne_zero i
      convert this using 1
      simp only [m, μ, f, Sum.elim_inl, Sum.elim_inr, map_mul]; field_simp
  refine ⟨C', hR, fun C'' h'' t => isStableOnHenselization_of_isToricRefinement hk p hD hC hR hG (g t) (hg t).1 (hg t).2.1 (hg t).2.2 ?_ C'' h''⟩
  rintro h (rfl | rfl)
  exacts [key t true, key t false]

end Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization

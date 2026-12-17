import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.ToricRefinementPredicates
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ChartRingPBasis
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts Desingularization.LogResolution.ThickLocalUniformization.henselValues Desingularization.LogResolution.FFiniteRings.SharpClosureProperties
open Desingularization.LogResolution.PushedBall (normValuation adjoinTuple IsGaussTuple)

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem coe_normValuation_eq_norm (x : Ω) : ((normValuation Ω x : ℝ≥0) : ℝ) = ‖x‖ := rfl
theorem normValuation_lt_one_iff {z : Ω} : normValuation Ω z < 1 ↔ ‖z‖ < 1 := by rw [← coe_normValuation_eq_norm]; exact_mod_cast Iff.rfl
theorem normValuation_le_one_iff {z : Ω} : normValuation Ω z ≤ 1 ↔ ‖z‖ ≤ 1 := by rw [← coe_normValuation_eq_norm]; exact_mod_cast Iff.rfl
theorem normValuation_eq_one_iff {z : Ω} : normValuation Ω z = 1 ↔ ‖z‖ = 1 := by rw [← coe_normValuation_eq_norm]; exact_mod_cast Iff.rfl
theorem normValuation_le_iff {y z : Ω} : normValuation Ω y ≤ normValuation Ω z ↔ ‖y‖ ≤ ‖z‖ := by rw [← coe_normValuation_eq_norm, ← coe_normValuation_eq_norm]; exact_mod_cast Iff.rfl

theorem centerSubring_eq_centerSubalgebra_toSubring (B : Subalgebra k Ω) : centerSubring (normValuation Ω) B = (centerSubalgebra (normValuation Ω) B).toSubring := by
  ext x; exact mem_centerSubring_iff (normValuation Ω) B x
theorem localHenselization_eq_henselValues (κ : Subfield Ω) (B : Subalgebra k Ω) : localHenselization κ B = henselValues κ (centerSubalgebra (normValuation Ω) B).toSubring := by
  rw [localHenselization, localHenselizationOver_eq, centerSubring_eq_centerSubalgebra_toSubring]
theorem localHenselization_centerSubalgebra (κ : Subfield Ω) (B : Subalgebra k Ω) : localHenselization κ (centerSubalgebra (normValuation Ω) B) = localHenselization κ B := by
  rw [localHenselization_eq_henselValues, localHenselization_eq_henselValues, centerSubalgebra_centerSubalgebra]
theorem localHenselization_centerRing_eq_henselValues (κ : Subfield Ω) {K : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K) :
    localHenselization κ C.R = henselValues κ C.R.toSubring := by
  rw [localHenselization_eq_henselValues, C.centerSubalgebra_centerRing]
theorem localHenselization_mono (κ : Subfield Ω) {B B' : Subalgebra k Ω} (h : B ≤ B') : localHenselization κ B ⊆ localHenselization κ B' := by
  rw [localHenselization_eq_henselValues, localHenselization_eq_henselValues]; exact henselValues_mono (fun x hx => centerSubalgebra_mono h hx)

theorem exists_taylorDatum_of_frobenius_finite (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (h : (frobenius κ p).Finite) :
    ∃ e, Nonempty (TaylorDatum κ p e) := by
  classical
  obtain ⟨⟨e, s, hs⟩, -⟩ := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.hasUniquePDegreeOfFrobeniusFinite (p := p) κ h
  obtain ⟨T, ⟨h1, h2⟩, -⟩ := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.existsUniqueTaylorMap (p := p) κ s hs
  refine ⟨e, ⟨⟨s, fun c => (hs c).exists, T, fun c => h2 c, fun b n => ?_⟩⟩⟩
  rw [h1]
  change MvPowerSeries.coeff n (MvPowerSeries.C (s b) + MvPowerSeries.X b) = _
  rw [map_add, MvPowerSeries.coeff_C, MvPowerSeries.coeff_X]
  by_cases h0 : n = 0
  · subst h0
    have : (0 : Fin e →₀ ℕ) ≠ Finsupp.single b 1 := fun h => by simpa using congrArg (fun d => d b) h
    simp [this]
  · simp [h0]

structure IsBoundedAlgebraOverGround (p : ℕ) [Fact p.Prime] [CharP Ω p] (κ : Subfield Ω) (B : Subalgebra k Ω) : Prop where
  le : ∀ f ∈ B, ‖f‖ ≤ 1
  gr : ∀ c ∈ κ, c ∈ B
  ff : (frobenius κ p).Finite

variable {p : ℕ} [Fact p.Prime] [CharP Ω p] {κ : Subfield Ω} {B : Subalgebra k Ω}

theorem IsBoundedAlgebraOverGround.isValuationLocal_centerSubalgebra (h : IsBoundedAlgebraOverGround p κ B) : IsValuationLocal (centerSubalgebra (normValuation Ω) B).toSubring :=
  centerSubring_eq_centerSubalgebra_toSubring B ▸ isValuationLocal_centerSubring (normValuation Ω) coe_normValuation_eq_norm B h.le
theorem IsBoundedAlgebraOverGround.ground_le_centerSubalgebra (h : IsBoundedAlgebraOverGround p κ B) : κ.toSubring ≤ (centerSubalgebra (normValuation Ω) B).toSubring :=
  fun c hc => le_centerSubalgebra B (h.gr c hc)

theorem isBoundedAlgebraOverGround_centerRing {K : IntermediateField k Ω} {C : ValuationChart (normValuation Ω) K} (hG : C.IsCenterOfFiniteType κ) : IsBoundedAlgebraOverGround p κ C.R := by
  obtain ⟨A, hA, hR⟩ := hG
  refine ⟨fun f hf => normValuation_le_one_iff.1 (C.valuation_le_one hf), fun c hc => ?_, frobenius_finite_of_isAffineModel hA⟩
  have : c ∈ (C.R : Set Ω) := by rw [hR]; exact le_centerSubalgebra A (hA.1.1 c hc)
  exact this

theorem IsBoundedAlgebraOverGround.sup_adjoin_of_norm_le_one (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) (h : IsBoundedAlgebraOverGround p κ B) {N : ℕ} {a : Fin N → Ω}
    (ha : ∀ i, ‖a i‖ ≤ 1) : IsBoundedAlgebraOverGround p κ (B ⊔ Algebra.adjoin k (Set.range a)) :=
  ⟨fun f hf => normValuation_le_one_iff.1 (sup_adjoin_le_one hw (fun f hf => normValuation_le_one_iff.2 (h.le f hf))
    (by rintro _ ⟨i, rfl⟩; exact normValuation_le_one_iff.2 (ha i)) f hf),
    fun c hc => (le_sup_left : B ≤ _) (h.gr c hc), h.ff⟩

variable [CompleteSpace Ω] [IsAlgClosed Ω]

noncomputable def IsBoundedAlgebraOverGround.henselizationSubalgebra (h : IsBoundedAlgebraOverGround p κ B) : Subalgebra k Ω :=
  { subring κ (centerSubalgebra (normValuation Ω) B).toSubring h.ground_le_centerSubalgebra with
    algebraMap_mem' := fun c => le_subring h.ground_le_centerSubalgebra ((centerSubalgebra (normValuation Ω) B).algebraMap_mem c) }

theorem IsBoundedAlgebraOverGround.mem_henselizationSubalgebra_iff (h : IsBoundedAlgebraOverGround p κ B) {f : Ω} : f ∈ h.henselizationSubalgebra ↔ f ∈ localHenselization κ B := by rw [localHenselization_eq_henselValues]; rfl
theorem IsBoundedAlgebraOverGround.mem_henselizationSubalgebra_iff_mem_henselValues (h : IsBoundedAlgebraOverGround p κ B) {f : Ω} : f ∈ h.henselizationSubalgebra ↔ f ∈ henselValues κ (centerSubalgebra (normValuation Ω) B).toSubring := Iff.rfl
theorem IsBoundedAlgebraOverGround.centerSubalgebra_le (h : IsBoundedAlgebraOverGround p κ B) : centerSubalgebra (normValuation Ω) B ≤ h.henselizationSubalgebra := fun _ hf => le_subring h.ground_le_centerSubalgebra hf
theorem IsBoundedAlgebraOverGround.le_henselizationSubalgebra (h : IsBoundedAlgebraOverGround p κ B) : B ≤ h.henselizationSubalgebra := (le_centerSubalgebra B).trans h.centerSubalgebra_le
theorem IsBoundedAlgebraOverGround.norm_le_one_of_mem (h : IsBoundedAlgebraOverGround p κ B) {f : Ω} (hf : f ∈ h.henselizationSubalgebra) : ‖f‖ ≤ 1 := (isValuationLocal_subring h.isValuationLocal_centerSubalgebra h.ground_le_centerSubalgebra).le f hf
theorem IsBoundedAlgebraOverGround.inv_mem (h : IsBoundedAlgebraOverGround p κ B) {f : Ω} (hf : f ∈ h.henselizationSubalgebra) (h1 : ‖f‖ = 1) : f⁻¹ ∈ h.henselizationSubalgebra :=
  (isValuationLocal_subring h.isValuationLocal_centerSubalgebra h.ground_le_centerSubalgebra).inv f hf h1
theorem IsBoundedAlgebraOverGround.div_mem (h : IsBoundedAlgebraOverGround p κ B) {f g : Ω} (hf : f ∈ h.henselizationSubalgebra) (hg : g ∈ h.henselizationSubalgebra) (h1 : ‖g‖ = 1) : f / g ∈ h.henselizationSubalgebra := by
  rw [div_eq_mul_inv]; exact mul_mem hf (h.inv_mem hg h1)
theorem IsBoundedAlgebraOverGround.zpow_mem_henselizationSubalgebra (h : IsBoundedAlgebraOverGround p κ B) {u : Ω} (hu : u ∈ h.henselizationSubalgebra) (h1 : ‖u‖ = 1) (n : ℤ) : u ^ n ∈ h.henselizationSubalgebra := by
  rcases n with n | n
  · simp only [Int.ofNat_eq_natCast, zpow_natCast]; exact pow_mem hu n
  · rw [zpow_negSucc]; exact h.inv_mem (pow_mem hu _) (by rw [norm_pow, h1, one_pow])
theorem IsBoundedAlgebraOverGround.centerSubalgebra_le_of_le (h : IsBoundedAlgebraOverGround p κ B) {B' : Subalgebra k Ω} (hB : B' ≤ h.henselizationSubalgebra) : centerSubalgebra (normValuation Ω) B' ≤ h.henselizationSubalgebra := by
  rintro _ ⟨g, hg, d, hd, h1, rfl⟩; exact h.div_mem (hB hg) (hB hd) (normValuation_eq_one_iff.1 h1)

theorem IsBoundedAlgebraOverGround.isSmallTwistWithin (h : IsBoundedAlgebraOverGround p κ B) {e : ℕ} (t : TaylorDatum κ p e) (lam : κ →+* Ω)
    (hl : ∃ ρ : ℝ, ρ < 1 ∧ ∀ c : κ, ‖lam c - c‖ ≤ ρ)
    (hs : ∀ b, lam (t.s b) ∈ h.henselizationSubalgebra) : IsSmallTwistWithin t (henselValues κ (centerSubalgebra (normValuation Ω) B).toSubring) lam := by
  obtain ⟨ρ, hρ, hc⟩ := hl
  exact ⟨fun b => lam (t.s b) - t.s b,
    fun b => ⟨sub_mem (hs b) (h.le_henselizationSubalgebra (h.gr _ (t.s b).2)), (hc _).trans_lt hρ⟩,
    fun b => by simp, ρ, hρ, hc⟩

theorem IsBoundedAlgebraOverGround.apply_mem_of_pBasis_mem (h : IsBoundedAlgebraOverGround p κ B) {e : ℕ} (t : TaylorDatum κ p e) (lam : κ →+* Ω)
    (hl : ∃ ρ : ℝ, ρ < 1 ∧ ∀ c : κ, ‖lam c - c‖ ≤ ρ)
    (hs : ∀ b, lam (t.s b) ∈ h.henselizationSubalgebra) (c : κ) : lam c ∈ h.henselizationSubalgebra := by
  obtain ⟨σ, hσ, htw⟩ := h.isSmallTwistWithin t lam hl hs
  have h1 : ∀ c : κ, ‖κ.subtype c‖ ≤ 1 := fun c => h.le _ (h.gr _ c.2)
  rw [henselValues.apply_eq_tsum_taylorMap_of_isTwist t κ.subtype h1 σ (fun b => (hσ b).2) lam htw c]
  exact tsum_mvPowerSeries_mem t h.isValuationLocal_centerSubalgebra.le h.ground_le_centerSubalgebra κ.subtype (fun c => h.le_henselizationSubalgebra (h.gr _ c.2)) (isSmallTwistWithin_subtype t (h.henselizationSubalgebra.zero_mem)) σ
    (fun b => (hσ b).1) (fun b => (hσ b).2) (t.T c)

theorem IsBoundedAlgebraOverGround.localHenselization_subset_of_le (h : IsBoundedAlgebraOverGround p κ B) {B' : Subalgebra k Ω} (hB : B' ≤ h.henselizationSubalgebra) : localHenselization κ B' ⊆ localHenselization κ B := by
  obtain ⟨e, ⟨t⟩⟩ := exists_taylorDatum_of_frobenius_finite p κ h.ff
  rw [localHenselization_eq_henselValues, localHenselization_eq_henselValues]; exact henselValues_subset_of_subset t h.isValuationLocal_centerSubalgebra.le h.ground_le_centerSubalgebra (fun x hx => h.centerSubalgebra_le_of_le hB hx)

theorem IsBoundedAlgebraOverGround.localHenselization_fieldRange_subset (h : IsBoundedAlgebraOverGround p κ B) (lam : κ →+* Ω) (hl : ∃ ρ : ℝ, ρ < 1 ∧ ∀ c : κ, ‖lam c - c‖ ≤ ρ)
    (hs : ∀ c, lam c ∈ h.henselizationSubalgebra)
    {B' : Subalgebra k Ω} (hB : B' ≤ h.henselizationSubalgebra) : localHenselization lam.fieldRange B' ⊆ localHenselization κ B := by
  obtain ⟨e, ⟨t⟩⟩ := exists_taylorDatum_of_frobenius_finite p κ h.ff
  rw [localHenselization_eq_henselValues, localHenselization_eq_henselValues]
  refine henselValues_subset_of_isSmallTwistWithin t h.isValuationLocal_centerSubalgebra.le h.ground_le_centerSubalgebra (lam.rangeRestrictFieldEquiv) ?_ (fun x hx => h.centerSubalgebra_le_of_le hB hx)
  exact h.isSmallTwistWithin t lam hl (fun b => hs _)

theorem IsBoundedAlgebraOverGround.map_mem_localHenselization (h : IsBoundedAlgebraOverGround p κ B) (g : Ω ≃ₐ[k] Ω) (hg : ∀ z, ‖g z‖ = ‖z‖) (hl : IsUniformlyNearIdOn κ g)
    (hB : ∀ f ∈ B, g f ∈ h.henselizationSubalgebra)
    {f : Ω} (hf : f ∈ localHenselization κ B) : g f ∈ localHenselization κ B := by
  let gr : Ω →+* Ω := (g : Ω ≃+* Ω)
  let lam : κ →+* Ω := gr.comp κ.subtype
  have hc : ∀ z ∈ centerSubalgebra (normValuation Ω) B, g z ∈ h.henselizationSubalgebra := by
    rintro _ ⟨a, ha, d, hd, h1, rfl⟩
    rw [map_div₀]; exact h.div_mem (hB a ha) (hB d hd) (by rw [hg]; exact normValuation_eq_one_iff.1 h1)
  have hlam : ∀ c, lam c ∈ h.henselizationSubalgebra := fun c => hB _ (h.gr _ c.2)
  refine h.localHenselization_fieldRange_subset lam (hl.imp fun ρ hρ => ⟨hρ.1, fun c => hρ.2 c c.2⟩) hlam (B' := h.henselizationSubalgebra) le_rfl ?_
  rw [localHenselization_eq_henselValues] at hf ⊢
  refine image_henselValues_subset h.isValuationLocal_centerSubalgebra.le gr hg (κ' := lam.fieldRange) (fun c hc => ⟨⟨c, hc⟩, rfl⟩)
    (fun x hx => le_centerSubalgebra _ (hc x hx)) (fun x hx => ?_) ⟨f, hf, rfl⟩
  obtain ⟨c, rfl⟩ := hx
  exact le_centerSubalgebra _ (hlam c)

theorem henselizationClosureProperties (p : ℕ) [Fact p.Prime] [CharP Ω p] : HenselizationClosureProperties k Ω := by
  intro κ K C hG
  have h : IsBoundedAlgebraOverGround p κ C.R := isBoundedAlgebraOverGround_centerRing hG
  exact ⟨⟨h.henselizationSubalgebra, Set.ext fun _ => h.mem_henselizationSubalgebra_iff, h.le_henselizationSubalgebra, fun _ hf => h.norm_le_one_of_mem hf, fun _ hf h1 => h.inv_mem hf h1⟩,
    fun B hB => h.localHenselization_subset_of_le (fun x hx => h.mem_henselizationSubalgebra_iff.2 (hB hx)),
    fun lam hl hs B hB => h.localHenselization_fieldRange_subset lam hl (fun c => h.mem_henselizationSubalgebra_iff.2 (hs c)) (fun x hx => h.mem_henselizationSubalgebra_iff.2 (hB hx))⟩

theorem presentedFunctionMemHenselization (p : ℕ) [Fact p.Prime] [CharP Ω p] : PresentedFunctionMemHenselization k Ω := by
  intro κ K C hG A _ _ I F a₀ π hF hπ hI hl
  have h : IsBoundedAlgebraOverGround p κ C.R := isBoundedAlgebraOverGround_centerRing hG
  obtain ⟨e, ⟨t⟩⟩ := exists_taylorDatum_of_frobenius_finite p κ h.ff
  have hL := h.isSmallTwistWithin t (π.comp (algebraMap κ A)) hl (fun b => h.mem_henselizationSubalgebra_iff.2 (hπ _))
  rw [localHenselization_eq_henselValues] at hπ ⊢
  exact ⟨apply_mem_of_isPresentedFunctionWithResidue t h.isValuationLocal_centerSubalgebra.le h.ground_le_centerSubalgebra hF π hπ hI hL, fun μ _ hμ => sub_div_mem_of_isPresentedFunctionWithResidue t h.isValuationLocal_centerSubalgebra h.ground_le_centerSubalgebra hF π hπ hI hL μ hμ⟩

omit [CompleteSpace Ω] [IsAlgClosed Ω] [IsUltrametricDist Ω] in
theorem norm_symm_apply_of_isometry {g : Ω ≃ₐ[k] Ω} (hg : ∀ z, ‖g z‖ = ‖z‖) (z) : ‖g.symm z‖ = ‖z‖ := by
  conv_rhs => rw [← g.apply_symm_apply z]
  rw [hg]
omit [CompleteSpace Ω] [IsAlgClosed Ω] [IsUltrametricDist Ω] in
theorem isUniformlyNearIdOn_symm {g : Ω ≃ₐ[k] Ω} (hg : ∀ z, ‖g z‖ = ‖z‖) (hl : IsUniformlyNearIdOn κ g) : IsUniformlyNearIdOn κ g.symm :=
  hl.imp fun ρ hρ => ⟨hρ.1, fun c hc => by
    rw [← hg, map_sub, g.apply_symm_apply, norm_sub_rev]; exact hρ.2 c hc⟩
omit [CompleteSpace Ω] [IsAlgClosed Ω] [IsUltrametricDist Ω] in
theorem map_laurentMonomial_div (g : Ω ≃ₐ[k] Ω) {r : ℕ} (x : Fin r → Ω) (b : Fin r → ℤ) :
    g (laurentMonomial x b) / laurentMonomial x b = ∏ i, (g (x i) / x i) ^ b i := by
  simp only [laurentMonomial, map_prod, map_zpow₀, div_zpow, Finset.prod_div_distrib]

variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

theorem isStableOnHenselization_of_maps_mem (C : ValuationChart (normValuation Ω) K) (H : IsBoundedAlgebraOverGround p κ (C.R ⊔ Algebra.adjoin k (Set.range a)))
    (g : Ω ≃ₐ[k] Ω) (hg : ∀ z, ‖g z‖ = ‖z‖) (hga : ∀ i, g (a i) = a i) (hl : IsUniformlyNearIdOn κ g)
    (h1 : ∀ f ∈ C.R, g f ∈ H.henselizationSubalgebra) (h2 : ∀ f ∈ C.R, g.symm f ∈ H.henselizationSubalgebra)
    (h3 : ∀ i, g (C.x i) / C.x i ∈ H.henselizationSubalgebra) : IsStableOnHenselization κ C a g := by
  have hBg : ∀ (h : Ω ≃ₐ[k] Ω), (∀ i, h (a i) = a i) → (∀ f ∈ C.R, h f ∈ H.henselizationSubalgebra) →
      ∀ f ∈ C.R ⊔ Algebra.adjoin k (Set.range a), h f ∈ H.henselizationSubalgebra := by
    intro h ha hR f hf
    have : C.R ⊔ Algebra.adjoin k (Set.range a) ≤ H.henselizationSubalgebra.comap (h : Ω →ₐ[k] Ω) := by
      refine sup_le (fun z hz => hR z hz) (Algebra.adjoin_le ?_)
      rintro _ ⟨i, rfl⟩
      change h (a i) ∈ H.henselizationSubalgebra; rw [ha]
      exact H.le_henselizationSubalgebra ((le_sup_right : Algebra.adjoin k (Set.range a) ≤ _) (Algebra.subset_adjoin ⟨i, rfl⟩))
    exact this hf
  have hsa : ∀ i, g.symm (a i) = a i := fun i => by
    conv_lhs => rw [← hga i]
    exact g.symm_apply_apply _
  refine ⟨Set.Subset.antisymm ?_ ?_, fun i => H.mem_henselizationSubalgebra_iff.1 (h3 i)⟩
  · rintro _ ⟨f, hf, rfl⟩; exact H.map_mem_localHenselization g hg hl (hBg g hga h1) hf
  · intro f hf
    exact ⟨g.symm f, H.map_mem_localHenselization g.symm (norm_symm_apply_of_isometry hg) (isUniformlyNearIdOn_symm hg hl) (hBg g.symm hsa h2) hf,
      g.apply_symm_apply f⟩

theorem map_mem_of_isToricRefinement {C C'' : ValuationChart (normValuation Ω) K} (hT : IsToricRefinement C C'')
    (H : IsBoundedAlgebraOverGround p κ (C''.R ⊔ Algebra.adjoin k (Set.range a)))
    (g : Ω ≃ₐ[k] Ω) (hg : ∀ z, ‖g z‖ = ‖z‖) (h1 : ∀ f ∈ C.R, g f ∈ H.henselizationSubalgebra)
    (h3 : ∀ i, g (C.x i) / C.x i ∈ H.henselizationSubalgebra) :
    (∀ f ∈ C''.R, g f ∈ H.henselizationSubalgebra) ∧ ∀ j, g (C''.x j) / C''.x j ∈ H.henselizationSubalgebra := by
  have hR'' : ∀ f ∈ C''.R, f ∈ H.henselizationSubalgebra := fun f hf => H.le_henselizationSubalgebra ((le_sup_left : C''.R ≤ _) hf)
  have hrat : ∀ j, g (C''.x j) / C''.x j ∈ H.henselizationSubalgebra := by
    intro j
    obtain ⟨b, hb⟩ := hT.2.1 j
    rw [hb, map_laurentMonomial_div]
    refine prod_mem fun i _ => H.zpow_mem_henselizationSubalgebra (h3 i) ?_ _
    rw [norm_div, hg, div_self (norm_ne_zero_iff.2 (C.monomialCoords_ne_zero i))]
  refine ⟨fun f hf => ?_, hrat⟩
  rw [hT.2.2.2.2] at hf
  have : C.R ⊔ Algebra.adjoin k (Set.range C''.x) ≤ H.henselizationSubalgebra.comap (g : Ω →ₐ[k] Ω) := by
    refine sup_le (fun z hz => h1 z hz) (Algebra.adjoin_le ?_)
    rintro _ ⟨j, rfl⟩
    change g (C''.x j) ∈ H.henselizationSubalgebra
    have hx : C''.x j ≠ 0 := C''.monomialCoords_ne_zero j
    rw [show g (C''.x j) = g (C''.x j) / C''.x j * C''.x j by field_simp]
    exact mul_mem (hrat j) (hR'' _ (C''.x_mem j).1)
  obtain ⟨u, hu, d, hd, h1, rfl⟩ := hf
  rw [map_div₀]; exact H.div_mem (this hu) (this hd) (by rw [hg]; exact normValuation_eq_one_iff.1 h1)

end Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization

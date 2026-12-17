import Foliation.Curves.Local.Uniformization.JoinModelNormalisation
import Foliation.Curves.Local.Uniformization.LocalUniformizationInputs

universe u

namespace Foliation.Curves.Local.Uniformization

section Helpers

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

theorem DominatedBySubring.inv_mem {V : Subring F} {R : Set F} (hD : DominatedBySubring V R) {x : F} (hx : x ∈ R)
    (h0 : x ≠ 0) (hxi : x⁻¹ ∈ V) : x⁻¹ ∈ R := by
  by_contra h
  rcases (hD x hx).2.1 (Or.inr h) with h' | h'
  · exact h0 h'
  · exact h' hxi

theorem exists_integral_multiple_of_coeff_mem_locAtUnits {A : Subalgebra k F} {p : Polynomial F} (hp : p.Monic)
    {x : F} (hx : Polynomial.aeval x p = 0) (hc : ∀ i, p.coeff i ∈ locAtUnits A ⊤) :
    ∃ d ∈ A, d ≠ 0 ∧ IsIntegral A (d * x) := by
  classical
  obtain ⟨b, hb, hbV, hbs⟩ := exists_common_denom_locAtUnits (A := A) (V := ⊤)
    ((Finset.range p.natDegree).image p.coeff) (by
      intro z hz
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      exact hc i)
  refine ⟨b, hb, hbV.1, isIntegral_mul_of_coeff hp hx (fun i hi => ?_)⟩
  have h1 : b * p.coeff i ∈ A := hbs _ (Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩)
  have : b ^ (p.natDegree - i) * p.coeff i = b ^ (p.natDegree - i - 1) * (b * p.coeff i) := by
    rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.sub_pos_of_lt hi)]
  rw [this]
  exact A.mul_mem (A.pow_mem hb _) h1

theorem mem_locAtUnits_of_isIntegral {A : Subalgebra k F} (hA : ∀ x : F, IsIntegral A x → x ∈ A)
    {V : Subring F} {x : F} (hx : IsIntegral (locAtUnits A V) x) : x ∈ locAtUnits A V := by
  classical
  obtain ⟨p, hpm, hpx, hc⟩ := exists_monic_coeff_mem_of_isIntegral hx
  obtain ⟨b, hb, hbV, hbs⟩ := exists_common_denom_locAtUnits (A := A) (V := V)
    ((Finset.range p.natDegree).image p.coeff) (by
      intro z hz
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      exact hc i)
  have hint : IsIntegral A (b * x) := by
    refine isIntegral_mul_of_coeff hpm hpx (fun i hi => ?_)
    have h1 : b * p.coeff i ∈ A := hbs _ (Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩)
    have : b ^ (p.natDegree - i) * p.coeff i = b ^ (p.natDegree - i - 1) * (b * p.coeff i) := by
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.sub_pos_of_lt hi)]
    rw [this]
    exact A.mul_mem (A.pow_mem hb _) h1
  exact ⟨b * x, hA _ hint, b, hb, hbV, by rw [mul_div_cancel_left₀ _ hbV.1]⟩

end Helpers

end Foliation.Curves.Local.Uniformization

namespace Foliation.Curves.Local.Uniformization

open Derivations Uniformization Statement.RankOne IsLocalRing

section Defs

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

def chartParamSet (c : TowerChart F T) : Set (chartGaloisField c) :=
  {z | (z : Ω) ∈ Set.range F.residueCoord ∪ Set.range c.monomial ∪ Set.range c.normalizedCoord}

def ChartGaloisRingLeIntegralClosureLocalization (c : TowerChart F T) : Prop :=
  ∀ s : chartGaloisField c, s ∈ chartGaloisRing c → ∃ a b : chartGaloisField c, b ≠ 0 ∧ ‖(b : Ω)‖ = 1 ∧ s = a / b ∧
    IsIntegral (Algebra.adjoin k (chartParamSet c)) a ∧ IsIntegral (Algebra.adjoin k (chartParamSet c)) b

end Defs

def ForallChartGaloisRingLeIntegralClosureLocalization : Prop :=
  ∀ {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}
    {K₀ : Type u} [Field K₀] [Algebra k K₀] (ι : K₀ →ₐ[k] Ω) (D₀ : Derivation k K₀ K₀)
    (ν₀ : AddValuation K₀ (WithTop ℝ)) (c : TowerChart F T) (G : Finset Ω)
    (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) (γ : ℝ) (Φ₀ : Finset K₀),
    DescentStandingData ι D₀ ν₀ c G D γ Φ₀ → ChartEssEtaleInterHypotheses c → ChartGaloisRingRegularFlat c → ChartGaloisRingLeIntegralClosureLocalization c

section Work

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

def valuationSubringChartGaloisField (c : TowerChart F T) : ValuationSubring (chartGaloisField c) where
  carrier := {a : chartGaloisField c | ‖(a : Ω)‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, IntermediateField.coe_mul, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, IntermediateField.coe_add] at *
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha
  mem_or_inv_mem' a := by
    by_cases h : ‖(a : Ω)‖ ≤ 1
    · exact Or.inl h
    · right
      push Not at h
      show ‖((a⁻¹ : chartGaloisField c) : Ω)‖ ≤ 1
      rw [IntermediateField.coe_inv, norm_inv]
      exact inv_le_one_of_one_le₀ h.le

theorem mem_valuationSubringChartGaloisField {c : TowerChart F T} {z : chartGaloisField c} : z ∈ (valuationSubringChartGaloisField c).toSubring ↔ ‖(z : Ω)‖ ≤ 1 := Iff.rfl

theorem isNonunitIn_valuationSubringChartGaloisField_iff {c : TowerChart F T} {z : chartGaloisField c} (hz : z ≠ 0) :
    IsNonunitIn ((valuationSubringChartGaloisField c).toSubring : Set (chartGaloisField c)) z ↔ ‖(z : Ω)‖ < 1 := by
  have hz' : (z : Ω) ≠ 0 := fun h => hz (Subtype.ext h)
  unfold IsNonunitIn
  simp only [hz, false_or]
  show ¬ ‖((z⁻¹ : chartGaloisField c) : Ω)‖ ≤ 1 ↔ _
  rw [IntermediateField.coe_inv, norm_inv, not_le, one_lt_inv₀ (norm_pos_iff.2 hz')]

theorem chartGaloisRing_dominatedBySubring (c : TowerChart F T) (hH : IsDominatedLocalSubring (c.stageRing T.numBlocks)) :
    DominatedBySubring (valuationSubringChartGaloisField c).toSubring (chartGaloisRing c : Set (chartGaloisField c)) := by
  intro x hx
  have hxR : (x : Ω) ∈ c.stageRing T.numBlocks := hx
  refine ⟨hH.1 _ hxR, ?_⟩
  by_cases h0 : x = 0
  · simp [IsNonunitIn, h0]
  rw [isNonunitIn_valuationSubringChartGaloisField_iff h0]
  unfold IsNonunitIn
  simp only [h0, false_or]
  have hx1 := hH.1 _ hxR
  have hx' : (x : Ω) ≠ 0 := fun h => h0 (Subtype.ext h)
  constructor
  · intro hinv
    refine lt_of_le_of_ne hx1 (fun heq => hinv ?_)
    show ((x⁻¹ : chartGaloisField c) : Ω) ∈ c.stageRing T.numBlocks
    rw [IntermediateField.coe_inv]
    exact hH.2 _ hxR heq
  · intro hlt hinv
    have : ‖((x⁻¹ : chartGaloisField c) : Ω)‖ ≤ 1 := hH.1 _ hinv
    rw [IntermediateField.coe_inv, norm_inv] at this
    exact absurd this (not_le.2 ((one_lt_inv₀ (norm_pos_iff.2 hx')).2 hlt))

theorem mem_chartGaloisRing_of_isIntegral (c : TowerChart F T) (hIC : IsIntegrallyClosed (c.stageRing T.numBlocks))
    (hfr : (chartGaloisField c).restrictScalars k ≤ IntermediateField.adjoin k (c.stageRing T.numBlocks : Set Ω))
    {A : Subalgebra k (chartGaloisField c)} (hA : A ≤ chartGaloisRing c) {x : chartGaloisField c} (hx : IsIntegral A x) :
    x ∈ chartGaloisRing c := by
  obtain ⟨p, hpm, hpx, hcoef⟩ := exists_monic_coeff_mem_of_isIntegral hx
  have hq : IsIntegral (c.stageRing T.numBlocks) (x : Ω) := by
    refine isIntegral_of_coeff_mem (p := p.map (algebraMap (chartGaloisField c) Ω)) (hpm.map _) ?_ (fun i => ?_)
    · rw [Polynomial.aeval_map_algebraMap]
      have e : (x : Ω) = algebraMap (chartGaloisField c) Ω x := rfl
      rw [e, Polynomial.aeval_algebraMap_apply, hpx, map_zero]
    · rw [Polynomial.coeff_map]; exact hA (hcoef i)
  have hxadj : (x : Ω) ∈ IntermediateField.adjoin k (c.stageRing T.numBlocks : Set Ω) :=
    hfr ((IntermediateField.mem_restrictScalars k).2 x.2)
  obtain ⟨r, hr, s, hs, e⟩ := IntermediateField.mem_adjoin_iff_div.1 hxadj
  rw [Algebra.adjoin_eq] at hr hs
  show (x : Ω) ∈ c.stageRing T.numBlocks
  by_cases hs0 : s = 0
  · rw [e, hs0, div_zero]; exact (c.stageRing T.numBlocks).zero_mem
  exact mem_of_isIntegral_of_mul_eq (c.stageRing T.numBlocks) hr hs hs0 (by rw [e, div_mul_cancel₀ _ hs0]) hq

theorem galois_chartParam_mem_or_inv_mem (c : TowerChart F T) {G : Finset Ω} (hstd : IsStandardFramedSetup K F) (hC1 : ValueGroupAndRankBounds K F)
    (hC7 : ChartRingsRegularHenselisation K F) (h : DescentConditions c G) (σ : chartGaloisField c ≃ₐ[K] chartGaloisField c) {b : chartGaloisField c}
    (hb : b ∈ chartParamSet c) : σ b ∈ chartGaloisRing c ∨ (σ b)⁻¹ ∈ chartGaloisRing c := by
  obtain ⟨ht, ζ, hζ, hxp, -, hu⟩ := chartGaloisAct_on_params hstd hC1 hC7 h σ
  have hact : chartGaloisAct σ (b : Ω) = ((σ b : chartGaloisField c) : Ω) := chartGaloisAct_coe σ b
  rcases hb with (⟨j, hj⟩ | ⟨i, hi⟩) | ⟨p, hp⟩
  · left
    show ((σ b : chartGaloisField c) : Ω) ∈ c.stageRing T.numBlocks
    rw [← hact, ← hj, (ht j).2]
    apply mem_ring_of_mem_kap
    obtain ⟨S, hS⟩ := h.isChart.isBaseChart.residueField_fg
    rw [hS]
    exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨j, rfl⟩)
  · left
    show ((σ b : chartGaloisField c) : Ω) ∈ c.stageRing T.numBlocks
    rw [← hact, ← hi, (hxp i).2]
    exact (c.stageRing T.numBlocks).mul_mem (mem_ring_of_mem_kap c (h.hasCoordIndexRootsOfUnity _ (hζ i))) (chartParam_mem_ring c i T.numBlocks)
  · obtain ⟨-, -, -, m, -, -, -, -, h1, h2⟩ := hu p
    by_cases hnu : 0 ≤ addVal (F.valuePow (-c.radius p) * (c.center p - chartGaloisAct σ (c.center p)))
    · left
      have := (h1 hnu).1
      rw [hp, hact] at this
      exact this
    · right
      have := (h2 (not_le.1 hnu)).2.1
      rw [hp, hact] at this
      show (((σ b)⁻¹ : chartGaloisField c) : Ω) ∈ c.stageRing T.numBlocks
      rw [IntermediateField.coe_inv]
      exact this

theorem chartParam_mem_chartGaloisRing (c : TowerChart F T) {G : Finset Ω} (hstd : IsStandardFramedSetup K F) (hC1 : ValueGroupAndRankBounds K F)
    (hC7 : ChartRingsRegularHenselisation K F) (h : DescentConditions c G) {b : chartGaloisField c} (hb : b ∈ chartParamSet c) : b ∈ chartGaloisRing c := by
  show (b : Ω) ∈ c.stageRing T.numBlocks
  rcases hb with (⟨j, hj⟩ | ⟨i, hi⟩) | ⟨p, hp⟩
  · rw [← hj]
    apply mem_ring_of_mem_kap
    obtain ⟨S, hS⟩ := h.isChart.isBaseChart.residueField_fg
    rw [hS]
    exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨j, rfl⟩)
  · rw [← hi]; exact chartParam_mem_ring c i T.numBlocks
  · obtain ⟨-, ζ, -, -, -, hu⟩ := chartGaloisAct_on_params hstd hC1 hC7 h (AlgEquiv.refl : chartGaloisField c ≃ₐ[K] chartGaloisField c)
    obtain ⟨huK, haK, -, m, -, -, -, -, h1, -⟩ := hu p
    have hact : ∀ w : chartGaloisField c, chartGaloisAct (AlgEquiv.refl : chartGaloisField c ≃ₐ[K] chartGaloisField c) (w : Ω) = w := fun w => by
      rw [chartGaloisAct_coe]; rfl
    have ha : chartGaloisAct (AlgEquiv.refl : chartGaloisField c ≃ₐ[K] chartGaloisField c) (c.center p) = c.center p := hact ⟨_, haK⟩
    have hnu : 0 ≤ addVal (F.valuePow (-c.radius p) *
        (c.center p - chartGaloisAct (AlgEquiv.refl : chartGaloisField c ≃ₐ[K] chartGaloisField c) (c.center p))) := by
      rw [ha, sub_self, mul_zero]; simp [addVal]
    have := (h1 hnu).1
    rw [hp, hact] at this
    exact this

end Work

section Work2

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

theorem dominatedBySubring_of_isDominatedBy (c : TowerChart F T) {ν' : AddValuation (chartGaloisField c) (WithTop ℝ)}
    (hν : ∀ z : chartGaloisField c, z ≠ 0 → ν' z = ((addValReal (z : Ω) : ℝ) : WithTop ℝ)) {R : Set (chartGaloisField c)}
    (hR : IsDominatedBy ν' R) : DominatedBySubring (valuationSubringChartGaloisField c).toSubring R := by
  intro x hx
  obtain ⟨h0le, hiff⟩ := hR x hx
  by_cases h0 : x = 0
  · subst h0
    exact ⟨(valuationSubringChartGaloisField c).zero_mem, by simp [IsNonunitIn]⟩
  have hx' : (x : Ω) ≠ 0 := fun h => h0 (Subtype.ext h)
  have hpos : 0 < ‖(x : Ω)‖ := norm_pos_iff.2 hx'
  rw [hν x h0, WithTop.coe_nonneg] at h0le
  rw [hν x h0, WithTop.coe_pos] at hiff
  unfold addValReal at h0le hiff
  have hle : ‖(x : Ω)‖ ≤ 1 := by
    by_contra h
    have := Real.log_pos (not_le.1 h)
    linarith
  refine ⟨hle, ?_⟩
  rw [isNonunitIn_valuationSubringChartGaloisField_iff h0, ← hiff]
  constructor
  · intro h
    by_contra h'
    have := Real.log_nonneg (not_lt.1 h')
    linarith
  · intro h
    have := Real.log_neg hpos h
    linarith

end Work2

set_option maxHeartbeats 1200000 in
theorem forallGaloisStableNormalModel_of_integralClosureLocalization (hnn : ForallChartGaloisRingLeIntegralClosureLocalization.{u}) : ForallGaloisStableNormalModel.{u} := by
  intro k Ω _ _ _ _ K F T K₀ _ _ ι D₀ ν₀ c G D γ Φ₀ h5 hL2 hL3 mX yX hX hd2
  classical
  let _ := chartGaloisFieldAlgebra ι h5.embedding_mem c
  have hstd := h5.isStandardFramedSetup
  have : CharZero k := hstd.1.1
  have hC1 := h5.valueGroupAndRankBounds
  have hC7 := h5.chartRingsRegularHenselisation
  have hdesc := h5.descentConditions
  obtain ⟨hfinK, -, hfr⟩ := finiteDimensional_isGalois_chartGaloisField hstd hC1 hdesc
  have h7 := (hC7 T hdesc.isTower c hdesc.isChart).2 T.numBlocks le_rfl
  have hH : IsDominatedLocalSubring (c.stageRing T.numBlocks) := h7.2.1.1
  have hIC : IsIntegrallyClosed (c.stageRing T.numBlocks) := h7.2.2.2.2.2.2.1
  have hNN := hnn ι D₀ ν₀ c G D γ Φ₀ h5 hL2 hL3
  have hDS := chartGaloisRing_dominatedBySubring c hH

  have hcompat : ∀ a : k, algebraMap K₀ (chartGaloisField c) (algebraMap k K₀ a) = algebraMap k (chartGaloisField c) a :=
    fun a => Subtype.ext (by rw [coe_algebraMap_chartGaloisFieldAlgebra]; exact ι.commutes a)
  have hK0K : ∀ z : K, ∃ a : K₀, algebraMap K₀ (chartGaloisField c) a = algebraMap K (chartGaloisField c) z := fun z => by
    obtain ⟨a, ha⟩ := h5.embedding_surj z z.2
    exact ⟨a, Subtype.ext (by rw [coe_algebraMap_chartGaloisFieldAlgebra, ha]; rfl)⟩
  have hinjK0 : Function.Injective (algebraMap K₀ (chartGaloisField c)) := (algebraMap K₀ (chartGaloisField c)).injective

  let toKAlg : (chartGaloisField c ≃ₐ[K₀] chartGaloisField c) → (chartGaloisField c ≃ₐ[k] chartGaloisField c) := fun σ =>
    AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun a => by rw [← hcompat]; exact σ.commutes _)
  let toKK : (chartGaloisField c ≃ₐ[K₀] chartGaloisField c) → (chartGaloisField c ≃ₐ[K] chartGaloisField c) := fun σ =>
    AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun z => by
      obtain ⟨a, ha⟩ := hK0K z; rw [← ha]; exact σ.commutes a)
  have hfinGal : Finite (chartGaloisField c ≃ₐ[K₀] chartGaloisField c) :=
    Finite.of_injective toKK (fun σ τ h => AlgEquiv.ext fun x => by
      have := congrArg (fun f : chartGaloisField c ≃ₐ[K] chartGaloisField c => f x) h
      exact this)
  letI := Fintype.ofFinite (chartGaloisField c ≃ₐ[K₀] chartGaloisField c)
  let Γfin : Finset (chartGaloisField c ≃ₐ[k] chartGaloisField c) := (Set.finite_range toKAlg).toFinset
  have hΓ : ∀ τ, τ ∈ Γfin ↔ ∃ σ, toKAlg σ = τ := fun τ => by simp [Γfin]
  have h1Γ : (1 : chartGaloisField c ≃ₐ[k] chartGaloisField c) ∈ Γfin := (hΓ 1).2 ⟨1, AlgEquiv.ext fun x => rfl⟩
  have hmulΓ : ∀ σ ∈ Γfin, ∀ τ ∈ Γfin, σ * τ ∈ Γfin := by
    intro σ hσ τ hτ
    obtain ⟨σ', rfl⟩ := (hΓ _).1 hσ
    obtain ⟨τ', rfl⟩ := (hΓ _).1 hτ
    exact (hΓ _).2 ⟨σ' * τ', AlgEquiv.ext fun x => rfl⟩

  have hBfin : (chartParamSet c).Finite := by
    show (Subtype.val ⁻¹' (Set.range F.residueCoord ∪ Set.range c.monomial ∪ Set.range c.normalizedCoord)).Finite
    exact (((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).preimage
      Subtype.val_injective.injOn
  let Gf : Finset (chartGaloisField c) :=
    ((Γfin ×ˢ hBfin.toFinset).image (fun p => p.1 p.2)).filter (· ≠ 0)
  have memG : ∀ g, g ∈ Gf ↔ g ≠ 0 ∧ ∃ σ : chartGaloisField c ≃ₐ[K₀] chartGaloisField c, ∃ b ∈ chartParamSet c, g = σ b := by
    intro g
    simp only [Gf, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Set.Finite.mem_toFinset,
      Prod.exists]
    constructor
    · rintro ⟨⟨τ, b, ⟨hτ, hb⟩, rfl⟩, h0⟩
      obtain ⟨σ, rfl⟩ := (hΓ _).1 hτ
      exact ⟨h0, σ, b, hb, rfl⟩
    · rintro ⟨h0, σ, b, hb, rfl⟩
      exact ⟨⟨toKAlg σ, b, ⟨(hΓ _).2 ⟨σ, rfl⟩, hb⟩, rfl⟩, h0⟩
  have hG0 : ∀ g ∈ Gf, g ≠ 0 := fun g hg => ((memG g).1 hg).1
  have hGσ : ∀ τ ∈ Γfin, ∀ g ∈ Gf, τ g ∈ Gf := by
    intro τ hτ g hg
    obtain ⟨τ', rfl⟩ := (hΓ _).1 hτ
    obtain ⟨h0, σ, b, hb, rfl⟩ := (memG g).1 hg
    exact (memG _).2 ⟨(map_ne_zero _).2 h0, τ' * σ, b, hb, rfl⟩
  have hGmem : ∀ g ∈ Gf, g ∈ chartGaloisRing c ∨ g⁻¹ ∈ chartGaloisRing c := by
    intro g hg
    obtain ⟨-, σ, b, hb, rfl⟩ := (memG g).1 hg
    exact galois_chartParam_mem_or_inv_mem c hstd hC1 hC7 hdesc (toKK σ) hb

  let Xc : Finset (chartGaloisField c) := Finset.univ.image (fun j => algebraMap K₀ (chartGaloisField c) (yX j))
  have hXfix : ∀ τ ∈ Γfin, ∀ x ∈ Xc, τ x = x := by
    intro τ hτ x hx
    obtain ⟨σ, rfl⟩ := (hΓ _).1 hτ
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    exact σ.commutes _

  let Y₀ : Finset (chartGaloisField c) := segreCoords Xc Gf
  have hstab : ∀ τ ∈ Γfin, ∀ y ∈ Y₀, τ y ∈ Y₀ := fun τ hτ y hy =>
    segreCoords_map_mem τ (hXfix τ hτ) (hGσ τ hτ) hy
  obtain ⟨i, hi0, hiG⟩ := hd2
  have hxi0 : algebraMap K₀ (chartGaloisField c) (yX i) ≠ 0 := (map_ne_zero _).2 hi0
  have hxiX : algebraMap K₀ (chartGaloisField c) (yX i) ∈ Xc := Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
  have hne : ∃ y ∈ Y₀, y ≠ 0 := ⟨_, mem_segreCoords.2 ⟨_, hxiX, ∅, Finset.empty_subset _,
    by rw [Finset.prod_empty, mul_one]⟩, hxi0⟩

  have hK0loc : ∀ i0, yX i0 ≠ 0 → ∀ a : K₀,
      algebraMap K₀ (chartGaloisField c) a ∈ locAtUnits (affinePieceOfSet k (Xc : Set (chartGaloisField c))
        (algebraMap K₀ (chartGaloisField c) (yX i0))) ⊤ := by
    intro i0 h0 a
    set P := affinePieceOfSet k (Xc : Set (chartGaloisField c)) (algebraMap K₀ (chartGaloisField c) (yX i0))
    have hmap : ∀ r ∈ Algebra.adjoin k (Set.range fun j => yX j / yX i0),
        algebraMap K₀ (chartGaloisField c) r ∈ P := by
      intro r hr
      induction hr using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        rw [map_div₀]
        exact div_mem_affinePieceOfSet (Finset.mem_coe.2 (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩))
      | algebraMap a => rw [hcompat]; exact P.algebraMap_mem a
      | add x y _ _ hx hy => rw [map_add]; exact P.add_mem hx hy
      | mul x y _ _ hx hy => rw [map_mul]; exact P.mul_mem hx hy
    have ha : a ∈ IntermediateField.adjoin k (Set.range fun j => yX j / yX i0) := by
      rw [hX.2 i0 h0]; trivial
    obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 ha
    by_cases hs0 : s = 0
    · rw [hs0, div_zero, map_zero]; exact (locAtUnits P ⊤).zero_mem
    refine ⟨_, hmap r hr, _, hmap s hs, ⟨(map_ne_zero _).2 hs0, Subring.mem_top _,
      Subring.mem_top _⟩, by rw [map_div₀]⟩

  have hXfrac : ∀ i0, yX i0 ≠ 0 → ∀ f : chartGaloisField c,
      ∃ d ∈ affinePieceOfSet k (Xc : Set (chartGaloisField c)) (algebraMap K₀ (chartGaloisField c) (yX i0)), d ≠ 0 ∧
        IsIntegral (affinePieceOfSet k (Xc : Set (chartGaloisField c)) (algebraMap K₀ (chartGaloisField c) (yX i0))) (d * f) := by
    intro i0 h0 f
    have hfi : IsIntegral K f := Algebra.IsIntegral.isIntegral f
    obtain ⟨p, hpm, hpx⟩ := hfi
    refine exists_integral_multiple_of_coeff_mem_locAtUnits (p := p.map (algebraMap K (chartGaloisField c))) (hpm.map _) ?_
      (fun j => ?_)
    · rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_def]; exact hpx
    · rw [Polynomial.coeff_map]
      obtain ⟨a, ha⟩ := hK0K (p.coeff j)
      rw [← ha]; exact hK0loc i0 h0 a
  have hfrac : ∀ y0 ∈ Y₀, y0 ≠ 0 → ∀ f : chartGaloisField c, ∃ d ∈ affinePieceOfSet k (Y₀ : Set (chartGaloisField c)) y0, d ≠ 0 ∧
      IsIntegral (affinePieceOfSet k (Y₀ : Set (chartGaloisField c)) y0) (d * f) := by
    intro y0 hy0 h0 f
    obtain ⟨x1, hx1, A, hA, rfl⟩ := mem_segreCoords.1 hy0
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx1
    have hx10 : algebraMap K₀ (chartGaloisField c) (yX j) ≠ 0 := fun h => h0 (by rw [h, zero_mul])
    have hj0 : yX j ≠ 0 := fun h => hx10 (by rw [h, map_zero])
    have hle := affinePieceOfSet_le_segreCoords (k := k) hG0 hx1 hx10 hA
    obtain ⟨d, hd, hd0, hdf⟩ := hXfrac j hj0 f
    exact ⟨d, hle hd, hd0, isIntegral_of_le_subalgebra hle hdf⟩

  have hfg : ∃ T' : Finset (chartGaloisField c), IntermediateField.adjoin k (T' : Set (chartGaloisField c)) = ⊤ := by
    have : Module.Free K (chartGaloisField c) := Module.Free.of_divisionRing K (chartGaloisField c)
    let Bs := Module.finBasis K (chartGaloisField c)
    set xi := algebraMap K₀ (chartGaloisField c) (yX i)
    refine ⟨Xc.image (· / xi) ∪ Finset.univ.image (fun j => Bs j), ?_⟩
    rw [eq_top_iff]
    intro f _
    set E := IntermediateField.adjoin k ((Xc.image (· / xi) ∪ Finset.univ.image
      (fun j => Bs j) : Finset (chartGaloisField c)) : Set (chartGaloisField c))
    have hPE : affinePieceOfSet k (Xc : Set (chartGaloisField c)) xi ≤ E.toSubalgebra := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨x, hx, rfl⟩
      exact IntermediateField.subset_adjoin _ _ (by
        rw [Finset.coe_union]
        exact Or.inl (Finset.mem_coe.2 (Finset.mem_image.2 ⟨x, Finset.mem_coe.1 hx, rfl⟩)))
    have hKE : ∀ z : K, algebraMap K (chartGaloisField c) z ∈ E := by
      intro z
      obtain ⟨a, ha⟩ := hK0K z
      rw [← ha]
      obtain ⟨r, hr, s, hs, -, e⟩ := hK0loc i hi0 a
      rw [e]
      exact E.div_mem (hPE hr) (hPE hs)
    rw [← Bs.sum_repr f]
    refine E.sum_mem fun j _ => ?_
    rw [Algebra.smul_def]
    exact E.mul_mem (hKE _) (IntermediateField.subset_adjoin _ _ (by
      rw [Finset.coe_union]
      exact Or.inr (Finset.mem_coe.2 (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩))))

  obtain ⟨Y, hproj, hnorm, hYΓ, hcentre⟩ :=
    exists_normal_galoisStable_model Y₀ Γfin h1Γ hmulΓ hstab hne hfg hfrac

  have hd2S : ∀ j, algebraMap K₀ (chartGaloisField c) (yX j) / algebraMap K₀ (chartGaloisField c) (yX i) ∈ chartGaloisRing c := by
    intro j
    show ((algebraMap K₀ (chartGaloisField c) (yX j) / algebraMap K₀ (chartGaloisField c) (yX i) : chartGaloisField c) : Ω) ∈ c.stageRing T.numBlocks
    rw [IntermediateField.coe_div, coe_algebraMap_chartGaloisFieldAlgebra, coe_algebraMap_chartGaloisFieldAlgebra, ← map_div₀]
    exact hdesc.generators_mem_adjoin.1 (hiG j)

  let V := valuationSubringChartGaloisField c
  have hkV : ∀ a : k, algebraMap k (chartGaloisField c) a ∈ V :=
    fun a => (hDS _ ((chartGaloisRing c).algebraMap_mem a)).1
  obtain ⟨y0, hy0, hy00, hmin0⟩ := exists_centre_coord V hne
  obtain ⟨y, hy, hy0', hminY, hpc⟩ := hcentre V hkV y0 hy0 hy00 hmin0
  obtain ⟨x1, hx1, A, hA, rfl⟩ := mem_segreCoords.1 hy0
  have hx10 : x1 ≠ 0 := fun h => hy00 (by rw [h, zero_mul])
  have hminX := segreCoords_centre_restrict (k := k) hG0 hx1 hx10 hA hmin0
  have hXS : ∀ x ∈ Xc, x / x1 ∈ chartGaloisRing c := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j1, -, rfl⟩ := Finset.mem_image.1 hx1
    set xi := algebraMap K₀ (chartGaloisField c) (yX i)
    have h1 : algebraMap K₀ (chartGaloisField c) (yX j1) / xi ∈ chartGaloisRing c := hd2S j1
    have h1ne : algebraMap K₀ (chartGaloisField c) (yX j1) / xi ≠ 0 := div_ne_zero hx10 hxi0
    have h1inv : (algebraMap K₀ (chartGaloisField c) (yX j1) / xi)⁻¹ ∈ V := by
      rw [inv_div]; exact (hminX xi hxiX).1
    have := hDS.inv_mem h1 h1ne h1inv
    have e : algebraMap K₀ (chartGaloisField c) (yX j) / algebraMap K₀ (chartGaloisField c) (yX j1) =
        (algebraMap K₀ (chartGaloisField c) (yX j) / xi) * (algebraMap K₀ (chartGaloisField c) (yX j1) / xi)⁻¹ := by
      field_simp
    rw [e]
    exact (chartGaloisRing c).mul_mem (hd2S j) this
  have hin : ∀ g ∈ Gf, g ∈ V.toSubring → g ∈ chartGaloisRing c := by
    intro g hg hgV
    rcases hGmem g hg with h | h
    · exact h
    · have := hDS.inv_mem h (inv_ne_zero (hG0 g hg)) (by rwa [inv_inv])
      rwa [inv_inv] at this
  have hinv : ∀ g ∈ Gf, g⁻¹ ∈ V.toSubring → g⁻¹ ∈ chartGaloisRing c := by
    intro g hg hgV
    rcases hGmem g hg with h | h
    · exact hDS.inv_mem h (hG0 g hg) hgV
    · exact h
  have hpieceS := affinePieceOfSet_segreCoords_le (k := k) hG0 hx1 hx10 hA hmin0 hXS hin hinv
  have hAbarS : ∀ z, z ∈ affinePieceOfSet k (Y : Set (chartGaloisField c)) y → z ∈ chartGaloisRing c := fun z hz =>
    mem_chartGaloisRing_of_isIntegral c hIC hfr hpieceS ((hpc z).1 hz)
  have hAcl : ∀ x, IsIntegral (affinePieceOfSet k (Y : Set (chartGaloisField c)) y) x →
      x ∈ affinePieceOfSet k (Y : Set (chartGaloisField c)) y := fun x hx =>
    (hpc x).2 (isIntegral_trans_subalgebra (fun b hb => (hpc b).1 hb) hx)
  have hPV : ∀ a ∈ affinePieceOfSet k (Y : Set (chartGaloisField c)) y, a ∈ V.toSubring := fun a ha =>
    mem_of_mem_adjoin_of_subset hkV (by rintro _ ⟨z, hz, rfl⟩; exact hminY z (Finset.mem_coe.1 hz)) ha
  have hP0P : affinePieceOfSet k (Y₀ : Set (chartGaloisField c)) (x1 * ∏ g ∈ A, g) ≤ affinePieceOfSet k (Y : Set (chartGaloisField c)) y :=
    fun a ha => (hpc a).2 (isIntegral_algebraMap (x := (⟨a, ha⟩ :
      affinePieceOfSet k (Y₀ : Set (chartGaloisField c)) (x1 * ∏ g ∈ A, g))))
  have hSeq : chartGaloisRing c = locAtUnits (affinePieceOfSet k (Y : Set (chartGaloisField c)) y) V.toSubring := by
    apply le_antisymm
    · intro s hs
      obtain ⟨a, b, hb0, hbn, rfl, ha, hb⟩ := hNN s hs
      have hadj : Algebra.adjoin k (chartParamSet c) ≤ locAtUnits (affinePieceOfSet k (Y : Set (chartGaloisField c)) y) V.toSubring := by
        refine Algebra.adjoin_le ?_
        intro z hz
        by_cases hz0 : z = 0
        · rw [hz0]; exact Subalgebra.zero_mem _
        have hzG : z ∈ Gf := (memG z).2 ⟨hz0, 1, z, hz, rfl⟩
        have hzV : z ∈ V.toSubring := (hDS z (chartParam_mem_chartGaloisRing c hstd hC1 hC7 hdesc hz)).1
        exact locAtUnits_le_locAtUnits ((hP0P).trans (le_locAtUnits _ _))
          ((segreCoords_centre_mem (k := k) hG0 hx1 hx10 hA hmin0 hzG).1 hzV)
      have haL := mem_locAtUnits_of_isIntegral hAcl (isIntegral_of_le_subalgebra hadj ha)
      have hbL := mem_locAtUnits_of_isIntegral hAcl (isIntegral_of_le_subalgebra hadj hb)
      have hbinv : b⁻¹ ∈ V.toSubring := by
        show ‖((b⁻¹ : chartGaloisField c) : Ω)‖ ≤ 1
        rw [IntermediateField.coe_inv, norm_inv, hbn, inv_one]
      have := (locAtUnits_dominatedBySubring hPV).inv_mem hbL hb0 hbinv
      rw [div_eq_mul_inv]
      exact Subalgebra.mul_mem _ haL this
    · rintro _ ⟨a, ha, b, hb, hbV, rfl⟩
      rw [div_eq_mul_inv]
      exact (chartGaloisRing c).mul_mem (hAbarS a ha) (hDS.inv_mem (hAbarS b hb) hbV.1 hbV.2.2)
  refine ⟨Y.card, coordsWithZero Y, hproj, hnorm, ?_, ?_, ?_, ?_⟩
  ·
    exact isGaloisStableModel_coordsWithZero (K := K₀) toKAlg (fun _ _ => rfl)
      (fun σ y hy => hYΓ (toKAlg σ) ((hΓ _).2 ⟨σ, rfl⟩) y hy)
  ·
    intro R hR
    obtain ⟨W, hkW, hDW⟩ := exists_valuationSubring_dominatedBySubring hR
    obtain ⟨z0, hz0, hz00, hminz⟩ := exists_centre_coord W hne
    obtain ⟨w, hw, hw0, hminw, hpcw⟩ := hcentre W hkW z0 hz0 hz00 hminz
    have hRe := eq_locAtUnits_of_dominatedBySubring hR hDW hw hw0 hminw
    obtain ⟨x2, hx2, B, hB, rfl⟩ := mem_segreCoords.1 hz0
    have hx20 : x2 ≠ 0 := fun h => hz00 (by rw [h, zero_mul])
    have hminX2 := segreCoords_centre_restrict (k := k) hG0 hx2 hx20 hB hminz
    obtain ⟨i1, -, rfl⟩ := Finset.mem_image.1 hx2
    let W0 : ValuationSubring K₀ := W.comap (algebraMap K₀ (chartGaloisField c))
    have hkW0 : ∀ a : k, algebraMap k K₀ a ∈ W0 := fun a => by
      show algebraMap K₀ (chartGaloisField c) (algebraMap k K₀ a) ∈ W
      rw [hcompat]; exact hkW a
    have hmin1 : IsCentreChartIndex yX W0.toSubring i1 := by
      refine ⟨fun h => hx20 (by rw [h, map_zero]), fun j => ?_⟩
      show algebraMap K₀ (chartGaloisField c) (yX j / yX i1) ∈ W
      rw [map_div₀]
      exact (hminX2 _ (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩)).1
    have hmapP : ∀ a ∈ affinePiece k yX i1,
        algebraMap K₀ (chartGaloisField c) a ∈ affinePieceOfSet k (Y : Set (chartGaloisField c)) w := by
      intro a ha
      induction ha using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        rw [map_div₀]
        have := (hminX2 _ (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩)).2
        exact (hpcw _).2 (isIntegral_algebraMap (x := (⟨_, this⟩ :
          affinePieceOfSet k (Y₀ : Set (chartGaloisField c)) _)))
      | algebraMap a => rw [hcompat]; exact Subalgebra.algebraMap_mem _ a
      | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
      | mul x y _ _ hx hy => rw [map_mul]; exact Subalgebra.mul_mem _ hx hy
    have hzR : ∀ z ∈ locAtUnits (affinePiece k yX i1) W0.toSubring,
        algebraMap K₀ (chartGaloisField c) z ∈ (R : Set (chartGaloisField c)) := by
      intro z hz
      obtain ⟨a, ha, b, hb, hbV, rfl⟩ := hz
      rw [hRe, map_div₀]
      refine ⟨_, hmapP a ha, _, hmapP b hb, ⟨(map_ne_zero _).2 hbV.1, hbV.2.1, ?_⟩, rfl⟩
      rw [← map_inv₀]; exact hbV.2.2
    refine ⟨_, locAtUnits_isLocalRingOfModel W0 hkW0 hmin1, fun z hz => ⟨hzR z hz, ?_⟩⟩
    have hDR' := locAtUnits_dominatedBySubring (fun a ha => mem_of_mem_affinePiece_of_isCentreChartIndex hkW0 hmin1 ha)
    rw [(hDR' z hz).2, (hDW _ (hzR z hz)).2]
    unfold IsNonunitIn
    have e1 : algebraMap K₀ (chartGaloisField c) z = 0 ↔ z = 0 := map_eq_zero_iff _ hinjK0
    have e2 : z⁻¹ ∈ (W0.toSubring : Set K₀) ↔
        (algebraMap K₀ (chartGaloisField c) z)⁻¹ ∈ (W.toSubring : Set (chartGaloisField c)) := by
      rw [← map_inv₀]; exact Iff.rfl
    rw [e1, e2]
  ·
    rw [hSeq]
    exact locAtUnits_affinePieceOfSet_isLocalRingOfModel V hkV hy hy0' hminY
  ·
    intro ν' hν' S' hS' hdom
    rw [eq_locAtUnits_of_dominatedBySubring hS' (dominatedBySubring_of_isDominatedBy c hν' hdom) hy hy0' hminY, hSeq]

end Foliation.Curves.Local.Uniformization

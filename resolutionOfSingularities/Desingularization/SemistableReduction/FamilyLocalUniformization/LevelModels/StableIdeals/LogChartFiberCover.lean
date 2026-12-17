import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.SimplexMonoid
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.Normalization
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

theorem le_of_mem_normalizedBlowup_of_dominates {kk : Type u} [Field kk] [IsAlgClosed kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K} {B : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L}
    {s : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K} (hM : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModel A L B s) {S : Subalgebra kk L.formField} (hS : S ∈ B.F.X) (hpi : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S)
    {R : Subalgebra g.vE.integer A.K} (hR : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety s) (hdR : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R (L.baseChangeLocalization S))
    {T : Subalgebra g.vE.integer A.K} (hST : L.baseChangeLocalization S ≤ T) (hTn : ∀ z : A.K, IsIntegral T z → z ∈ T)
    (hDominates : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R T) : R ≤ T := by
  obtain ⟨sp, 𝔰, -, hIdl, -, hDn, hX⟩ := hM.sp
  have hNO' := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.normalizedBlowupLiesOverLevelModel kk g A.K L A.variety sp s 𝔰 A.F.var hM.st.1.1 hIdl hDn
  have hSn : S ∈ Desingularization.LogRegularModels.normalizedBlowup sp.𝒳 𝔰 := hX ▸ hS
  obtain ⟨S0, hS0, j', hj', hj'0, N', hN', ⟨q, -, hSq⟩, hdS0⟩ := id hSn
  have hpi0 : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S0 := ⟨sp.pin S0 hS0, fun hu => hpi.2 ⟨hpi.1, hu.2.1, hdS0.1 hu.2.2⟩⟩
  obtain ⟨R1, hR1, hV1, rfl⟩ := sp.vert S0 hS0 hpi0
  have hO : L.subfieldIntegers ⊆ (S : Set L.formField) := fun y ⟨x, _, hx1, hy⟩ =>
    hdS0.1 (show L.incl y ∈ R1 by rw [hy]; exact R1.algebraMap_mem (⟨x, hx1⟩ : g.vE.integer))
  obtain ⟨R', hR', hd'⟩ := hNO'.2 S hSn hO
  have := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isLocalRing_of_mem_normalizedBlowup hR'
  have hpR : algebraMap g.Eb A.K L.ϖ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R' := by rw [← L.embedding_formUniformizer_eq_uniformizer]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_mem_nonUnits_of_mem_nonUnits L R' hd' hpi
  have hV' : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R' := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_nonUnits_of_valuation_lt_one R' L.ne hpR g.π_lt
  have h1 : (1 : L.baseChangeSubalgebra S) ∉ L.extendedMaximalIdeal S := fun h => (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coe_mem_nonUnits_of_mem_nonUnitIdeal L R' hV' hd' h).2 ⟨R'.one_mem, one_ne_zero, by simp⟩
  have hloc : IsLocalRing (L.baseChangeLocalization S) := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isLocalRing_localizationAt (L.extendedMaximalIdeal_isMaximal_of_one_notMem S h1).isPrime
  have hVS : Desingularization.SemistableReduction.LevelSubrings.IsVertical g (L.baseChangeLocalization S) := by
    have h := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_mem_nonunitsIn_baseChangeLocalization L S h1 hpi
    rw [L.embedding_formUniformizer_eq_uniformizer] at h
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_nonUnits_of_valuation_lt_one _ L.ne h g.π_lt
  have hdS : Desingularization.LogRegularModels.Dominates (L.comapSubalgebra (L.baseChangeLocalization S)) S :=
    ⟨fun f hf => Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem_subalgebra _ (L.embedding_mem_baseChangeSubalgebra S hf), fun f hf => ⟨Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem_subalgebra _ (L.embedding_mem_baseChangeSubalgebra S hf.1),
      fun hu => (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_mem_nonunitsIn_baseChangeLocalization L S h1 hf).2 ⟨Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem_subalgebra _ (L.embedding_mem_baseChangeSubalgebra S hf.1), (map_ne_zero L.incl).2 hu.2.1,
        by rw [← map_inv₀]; exact hu.2.2⟩⟩⟩
  have hdR1 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates (L.baseChangeLocalization S) R1 := by
    have h := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.dominates_of_dominates_comapSubalgebra L (L.baseChangeLocalization S) hVS (S := L.comapSubalgebra R1) ⟨le_trans hdS0.1 hdS.1, fun _ hf => hdS.2 (hdS0.2 hf)⟩
    rwa [← sp.lev R1 hR1 hV1] at h
  have hlR := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isLocalRing_of_mem_normalizedBlowup hR
  obtain ⟨R0, hR0, j, hj, hj0, N, hNdef, ⟨p, -, hRp⟩, hdR0⟩ := hR
  obtain ⟨V, hVv, hVd⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_valuationSubalgebra_dominates R
  have h01 : R0 = R1 := A.F.var.2 R0 hR0 R1 hR1 V hVv (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.dominates_trans hVd hdR0)
    (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.dominates_trans hVd (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.dominates_trans hdR hdR1))
  subst h01
  obtain ⟨hlev, hdn⟩ := hDn.1 R0 hR0
  have hjj : L.incl j' ∈ s R0 := by
    have : j' ∈ L.comapSet (s R0) := hdn ▸ hj'
    exact this
  have hjj0 : L.incl j' ≠ 0 := (map_ne_zero L.incl).2 hj'0
  have hfS : ∀ f ∈ 𝔰 (L.comapSubalgebra R0), f / j' ∈ S := by
    intro f hf
    rw [hSq]
    refine Algebra.subset_adjoin (Or.inl ?_)
    rw [hN']
    refine Algebra.subset_adjoin ?_
    have hm : f / j' ∈ Algebra.adjoin kk ((L.comapSubalgebra R0 : Set L.formField) ∪ (fun f => f / j') '' 𝔰 (L.comapSubalgebra R0)) :=
      Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)
    exact isIntegral_algebraMap (x := (⟨f / j', hm⟩ : Algebra.adjoin kk _))
  have hdiv : ∀ x ∈ s R0, x / L.incl j' ∈ L.baseChangeLocalization S := by
    intro x hx
    have hx' : x ∈ Submodule.span R0 (L.incl '' L.comapSet (s R0)) := by
      have h := hx
      rw [hlev] at h
      exact h
    clear hx
    induction hx' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, hf, rfl⟩ := hx
      rw [← hdn] at hf
      rw [← map_div₀]
      exact Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem_subalgebra _ (L.embedding_mem_baseChangeSubalgebra S (hfS f hf))
    | zero => rw [zero_div]; exact (L.baseChangeLocalization S).zero_mem
    | add x y _ _ hx hy => rw [add_div]; exact (L.baseChangeLocalization S).add_mem hx hy
    | smul r x _ hx =>
      show (r : A.K) * x / L.incl j' ∈ L.baseChangeLocalization S
      rw [mul_div_assoc]
      exact (L.baseChangeLocalization S).mul_mem (hdR1.1 r.2) hx
  have hRN : ∀ y ∈ N, y ∈ R := fun y hy => by rw [hRp]; exact Algebra.subset_adjoin (Or.inl hy)
  have hadjR : ∀ y ∈ Algebra.adjoin g.vE.integer ((R0 : Set A.K) ∪ (fun f => f / j) '' s R0), y ∈ N :=
    fun y hy => by
      rw [hNdef]
      exact Algebra.subset_adjoin (isIntegral_algebraMap (x := (⟨y, hy⟩ : Algebra.adjoin g.vE.integer _)))
  have hw : L.incl j' / j ∈ R := hRN _ (hadjR _ (Algebra.subset_adjoin (Or.inr ⟨_, hjj, rfl⟩)))
  have huS : j / L.incl j' ∈ L.baseChangeLocalization S := hdiv j hj
  have huU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (L.baseChangeLocalization S) (j / L.incl j') :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_of_dominates_of_mem hdR huS ⟨hdR.1 huS, div_ne_zero hj0 hjj0, by rw [inv_div]; exact hw⟩
  have hdivj : ∀ x ∈ s R0, x / j ∈ L.baseChangeLocalization S := by
    intro x hx
    have heq : x / j = x / L.incl j' * (j / L.incl j')⁻¹ := by
      rw [inv_div]; field_simp
    rw [heq]
    exact (L.baseChangeLocalization S).mul_mem (hdiv x hx) huU.2.2
  have hadj : Algebra.adjoin g.vE.integer ((R0 : Set A.K) ∪ (fun f => f / j) '' s R0) ≤ L.baseChangeLocalization S := by
    refine Algebra.adjoin_le ?_
    rintro y (hy | ⟨x, hx, rfl⟩)
    · exact hdR1.1 hy
    · exact hdivj x hx
  have hNle : ∀ y ∈ N, y ∈ T := by
    intro y hy
    rw [hNdef] at hy
    refine (Algebra.adjoin_le ?_ : Algebra.adjoin g.vE.integer _ ≤ T) hy
    intro x hx
    exact hTn x (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isIntegral_of_le (hadj.trans hST) hx)
  rw [hRp]
  refine Algebra.adjoin_le ?_
  rintro y (hy | ⟨b, hb, rfl⟩)
  · exact hNle y hy
  · have hbR : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (b : A.K) := by
      refine ⟨hRN _ b.2, fun h0 => hb ?_, ?_⟩
      · rw [show b = 0 from Subtype.ext h0]; exact p.zero_mem
      · rw [hRp]; exact Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
    exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_of_dominates_of_mem hDominates (hNle _ b.2) hbR).2.2

theorem mem_of_isIntegral_of_mem_normalizedBlowup {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K}
    {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K} {R : Subalgebra g.vE.integer K} (hR : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X J) (z : K) (hz : IsIntegral R z) : z ∈ R := by
  obtain ⟨R0, -, j, -, -, N, hN, ⟨p, hp, rfl⟩, -⟩ := hR
  refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_localizationAt_of_isIntegral N (fun x hx => ?_) p hp z hz
  rw [hN] at hx ⊢
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_normalization_of_isIntegral _ x hx

theorem logChartCoversFiber {kk : Type u} [Field kk] [IsAlgClosed kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LogChartCoversFiber g := by
  intro A L B s hM S hS hpi A' ρ c d x Q₀ y W a i₁ h ha hn R hR hdR
  have hlR := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isLocalRing_of_mem_normalizedBlowup hR
  obtain ⟨hPA, -⟩ := h.et
  obtain ⟨q, hq, hSq⟩ := h.pt
  have hAS : A' ≤ S := by
    rw [hSq]; exact fun z hz => Algebra.subset_adjoin (Or.inl hz)
  have hSR : ∀ z ∈ S, L.incl z ∈ R := fun z hz => hdR.1 (Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem_subalgebra _ (L.embedding_mem_baseChangeSubalgebra S hz))
  have hle : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexChartAlgebra L A' x a i₁ ≤ R := by
    refine Algebra.adjoin_le ?_
    rintro z (⟨w, hw, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact hSR w (hAS hw)
    · obtain ⟨N, hN0, -, hm⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_pow_term_mem_of_mem_simplexMonoid L x a i₁ ha h.pos h.pi R (fun i => hSR _ (hAS (hPA (h.coord_mem_chartAlgebra i)))) t ht
      refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_of_isIntegral_of_mem_normalizedBlowup hR _ ⟨Polynomial.X ^ N - Polynomial.C (⟨_, hm⟩ : R), Polynomial.monic_X_pow_sub_C _ hN0.ne', ?_⟩
      simp
  set A'' := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexChartAlgebra L A' x a i₁ with hA''
  let p : Ideal A'' := (IsLocalRing.maximalIdeal R).comap (Subalgebra.inclusion hle)
  have hp : p.IsPrime := Ideal.comap_isPrime _ _
  have hmem : ∀ b : A'', b ∉ p ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (b : A.K) := by
    intro b
    have : b ∈ p ↔ ¬ IsUnit (Subalgebra.inclusion hle b) := by
      show Subalgebra.inclusion hle b ∈ IsLocalRing.maximalIdeal R ↔ _
      rw [IsLocalRing.mem_maximalIdeal]; rfl
    rw [this, not_not, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnit_iff_ne_zero_and_inv_mem]
    exact ⟨fun hh => ⟨hle b.2, hh.1, hh.2⟩, fun hh => ⟨hh.2.1, hh.2.2⟩⟩
  set T := Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A'' p with hT
  have hTR : T ≤ R := by
    refine Algebra.adjoin_le ?_
    rintro z (hz | ⟨b, hb, rfl⟩)
    · exact hle hz
    · exact ((hmem b).1 hb).2.2
  have hDominates : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R T := by
    refine ⟨hTR, fun f hf => ⟨hTR hf.1, fun hu => hf.2 ⟨hf.1, hu.2.1, ?_⟩⟩⟩
    obtain ⟨a', b', hb', hab⟩ := Desingularization.SemistableReduction.LevelSubrings.exists_mul_eq_of_mem_localizationAt_of_isPrime hp hf.1
    have hb'U := (hmem b').1 hb'
    have ha'U : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (a' : A.K) := by
      rw [← hab]
      exact ⟨R.mul_mem hu.1 hb'U.1, mul_ne_zero hu.2.1 hb'U.2.1, by rw [mul_inv]; exact R.mul_mem hu.2.2 hb'U.2.2⟩
    have : f⁻¹ = (b' : A.K) * (a' : A.K)⁻¹ := by
      rw [← hab, mul_inv, mul_comm f⁻¹, ← mul_assoc, mul_inv_cancel₀ hb'U.2.1, one_mul]
    rw [this]
    exact T.mul_mem (Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem_subalgebra _ b'.2) (Desingularization.SemistableReduction.LevelSubrings.inv_mem_localizationAt_of_not_mem_ideal ((hmem a').2 ha'U))
  have hAT : ∀ w ∈ A', L.incl w ∈ A'' := fun w hw => Algebra.subset_adjoin (Or.inl ⟨w, hw, rfl⟩)
  have hSdn : S ≤ L.comapSubalgebra T := by
    rw [hSq]
    refine Algebra.adjoin_le ?_
    rintro z (hz | ⟨b, hb, rfl⟩)
    · exact Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem_subalgebra _ (hAT z hz)
    · show L.incl (b : L.formField)⁻¹ ∈ T
      have hbS : (b : L.formField)⁻¹ ∈ S := by rw [hSq]; exact Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
      have hb0 : (b : L.formField) ≠ 0 := fun h0 => hb (by rw [show b = 0 from Subtype.ext h0]; exact q.zero_mem)
      rw [map_inv₀]
      refine Desingularization.SemistableReduction.LevelSubrings.inv_mem_localizationAt_of_not_mem_ideal (b := (⟨L.incl b, hAT _ b.2⟩ : A'')) ((hmem _).2 ⟨hSR _ (hAS b.2), (map_ne_zero L.incl).2 hb0, ?_⟩)
      rw [← map_inv₀]; exact hSR _ hbS
  have hupA : L.baseChangeSubalgebra S ≤ T := Algebra.adjoin_le (by rintro _ ⟨w, hw, rfl⟩; exact hSdn hw)
  have hST : L.baseChangeLocalization S ≤ T := by
    refine Algebra.adjoin_le ?_
    rintro z (hz | ⟨b, hb, rfl⟩)
    · exact hupA hz
    · have hbU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (b : A.K) := by
        refine ⟨hdR.1 (Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem_subalgebra _ b.2), fun h0 => hb ?_, hdR.1 (Desingularization.SemistableReduction.LevelSubrings.inv_mem_localizationAt_of_not_mem_ideal hb)⟩
        rw [show b = 0 from Subtype.ext h0]; exact (L.extendedMaximalIdeal S).zero_mem
      exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_of_dominates_of_mem hDominates (hupA b.2) hbU).2.2
  have hRle := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_of_mem_normalizedBlowup_of_dominates hM hS hpi hR hdR hST (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_localizationAt_of_isIntegral A'' hn p hp) hDominates
  exact ⟨p, hp, le_antisymm hRle hTR⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

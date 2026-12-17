import Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup.LocalMonomialChart.DualMonomials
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
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.WeakFactorization Desingularization.WeakFactorization

universe u

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]
  {X : _root_.Desingularization.LogRegularModels.Model k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {m : ℕ} {ξ : Fin m → Subalgebra k K} {KK : _root_.Desingularization.LogRegularModels.IdealSheaf k K}

def UnimodularVertexHypothesis (X : _root_.Desingularization.LogRegularModels.Model k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ξ : Fin m → Subalgebra k K) (KK : _root_.Desingularization.LogRegularModels.IdealSheaf k K) : Prop :=
  ∀ R ∈ X, ∀ g ∈ newtonExponents X D ξ KK (componentIndices ξ R), IsPointedAt (componentIndices ξ R) (newtonExponents X D ξ KK (componentIndices ξ R)) g →
    ∃ r u : Fin m → Fin m → ℤ, IsUnimodularVertex (componentIndices ξ R) (newtonExponents X D ξ KK (componentIndices ξ R)) g r u

open Classical in
noncomputable def newtonDataOfSnc (hX : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) (hKK : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X KK) (hM : ∀ R ∈ X, _root_.Desingularization.LogRegularModels.IsMonomialIdeal D KK R)
    (hfree : UnimodularVertexHypothesis X D ξ KK) : NewtonData m where
  strata := componentSupports X ξ
  down := fun S hS T hT => componentSupports_downward_closed hX hS hT
  exponents := newtonExponents X D ξ KK
  exponents_nonempty := fun S hS => by obtain ⟨R, hR, rfl⟩ := mem_componentSupports.1 hS; exact newtonExponents_nonempty hX hKK hM hR
  exponents_supportedIn_nonneg := fun S hS g hg => by obtain ⟨R, hR, rfl⟩ := mem_componentSupports.1 hS; exact newtonExponents_nonneg hX hR hg
  supportFunction_compat := fun S hS T hT w hw hwT => supportFunction_newtonExponents_restrict hX hKK hM hS hT hw hwT
  ray := fun S g => if h : ∃ r u : Fin m → Fin m → ℤ, IsUnimodularVertex S (newtonExponents X D ξ KK S) g r u then h.choose else 0
  dualRay := fun S g => if h : ∃ r u : Fin m → Fin m → ℤ, IsUnimodularVertex S (newtonExponents X D ξ KK S) g r u then
    h.choose_spec.choose else 0
  isUnimodularVertex := fun S hS g hg hp => by
    obtain ⟨R, hR, rfl⟩ := mem_componentSupports.1 hS
    have h := hfree R hR g hg hp
    simp only [dif_pos h]
    exact h.choose_spec.choose_spec

theorem cone_subset_cone_unitVectors {S : Finset (Fin m)} {Γ : Finset (Fin m → ℤ)} {g : Fin m → ℤ} {r u : Fin m → Fin m → ℤ}
    (hF : IsUnimodularVertex S Γ g r u) {σ : Finset (Fin m → ℤ)} (hσ : σ ⊆ S.image r) : rationalCone σ ⊆ rationalCone (unitVectors S) := by
  intro x hx
  have key : ∀ v ∈ σ, SupportedIn S v ∧ ∀ l, 0 ≤ v l := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (hσ hv)
    exact ray_supportedIn_and_nonneg S Γ g r u hF i hi
  rw [mem_cone_unitVectors]
  obtain ⟨a, ha, rfl⟩ := hx
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun v hv => mul_nonneg (ha v) (by exact_mod_cast (key v hv).2 i)
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun v hv => by rw [(key v hv).1 i hi]; simp

theorem dualMonomials_antitone {R : Subalgebra k K} {σ τ : Finset (Fin m → ℤ)} (h : σ ⊆ τ) :
    Desingularization.WeakFactorization.ToroidalFans.dualConeMonomials D ξ R τ ⊆ Desingularization.WeakFactorization.ToroidalFans.dualConeMonomials D ξ R σ := by
  rintro f ⟨a, ha, b, hb, rfl, hab⟩
  exact ⟨a, ha, b, hb, rfl, fun v hv => hab v (h hv)⟩

private theorem tmc_dominates_trans {A B C : Subalgebra k K} (h₁ : LogRegularModels.Dominates A B)
    (h₂ : LogRegularModels.Dominates B C) : LogRegularModels.Dominates A C :=
  ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

private theorem tmc_isUnitIn_of_dominates {S T : Subalgebra k K} (h : LogRegularModels.Dominates S T) {b : K}
    (hb : b ∈ T) (hu : LogRegularModels.IsUnitIn S b) : LogRegularModels.IsUnitIn T b := by
  by_contra hn
  have h' : b ∈ LogRegularModels.nonUnits T := ⟨hb, hn⟩
  have h'' : b ∈ S ∧ ¬ LogRegularModels.IsUnitIn S b := h.2 h'
  exact h''.2 hu

private theorem tmc_dominates_of_le {O T R : Subalgebra k K} (hRT : R ≤ T) (hTO : T ≤ O)
    (hOR : LogRegularModels.Dominates O R) : LogRegularModels.Dominates T R := by
  refine ⟨hRT, fun x hx => ?_⟩
  have hx' : x ∈ R ∧ ¬ LogRegularModels.IsUnitIn R x := hx
  have hxO : x ∈ O ∧ ¬ LogRegularModels.IsUnitIn O x := hOR.2 hx
  refine ⟨hRT hx'.1, fun hu => hxO.2 ?_⟩
  have hu' : x ∈ T ∧ x ≠ 0 ∧ x⁻¹ ∈ T := hu
  exact ⟨hTO hu'.1, hu'.2.1, hTO hu'.2.2⟩

theorem normalizedBlowup_eq_toricModel (hX : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) (hKK : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X KK) (hM : ∀ R ∈ X, _root_.Desingularization.LogRegularModels.IsMonomialIdeal D KK R)
    (hfree : UnimodularVertexHypothesis X D ξ KK) (Δ : RegularFan m)
    (hΔ : ∀ τ, τ ∈ Δ.cones ↔ ∃ S ∈ (newtonDataOfSnc hX hKK hM hfree).strata, ∃ g ∈ (newtonDataOfSnc hX hKK hM hfree).exponents S,
      IsPointedAt S ((newtonDataOfSnc hX hKK hM hfree).exponents S) g ∧ τ ⊆ (newtonDataOfSnc hX hKK hM hfree).vertexRays S g)
    (hface : ∀ τ ∈ Δ.cones, ∀ S ∈ (newtonDataOfSnc hX hKK hM hfree).strata, rationalCone τ ⊆ rationalCone (unitVectors S) →
      ∃ g ∈ (newtonDataOfSnc hX hKK hM hfree).exponents S, IsPointedAt S ((newtonDataOfSnc hX hKK hM hfree).exponents S) g ∧
        τ ⊆ (newtonDataOfSnc hX hKK hM hfree).vertexRays S g) :
    _root_.Desingularization.LogRegularModels.normalizedBlowup X KK = Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ := by
  classical
  have hB := ChartProperties.subalgebraSpectrumProperties k
  have hV := ChartProperties.normalVarietyProperties k
  set F := newtonDataOfSnc hX hKK hM hfree with hFdef
  have hstrata : F.strata = componentSupports X ξ := rfl
  have hexp : F.exponents = newtonExponents X D ξ KK := rfl
  ext R'
  constructor
  · intro hR'
    have hR'0 := hR'
    unfold _root_.Desingularization.LogRegularModels.normalizedBlowup at hR'0
    simp only [Set.mem_ofPred_eq] at hR'0
    obtain ⟨R, hR, j, hj, hj0, A₀, hA₀, hR'A, hdom⟩ := hR'0
    obtain ⟨hloc, -, -⟩ := hB.spec_iff.1 hR'A
    obtain ⟨O, hOv, hOR'⟩ := hB.val_ex hloc
    have hOR : LogRegularModels.Dominates O R := tmc_dominates_trans hOR' hdom
    obtain ⟨L⟩ := nonempty_localMonomialChart hX hR
    let P : AddSubmonoid (Fin m → ℤ) :=
      { carrier := {c | L.monomial c ∈ O}
        zero_mem' := by
          show L.monomial 0 ∈ O
          rw [L.monomial_zero]
          exact one_mem O
        add_mem' := by
          intro a b ha hb
          show L.monomial (a + b) ∈ O
          rw [L.monomial_add]
          exact mul_mem ha hb }
    have hmemP : ∀ c, c ∈ P ↔ L.monomial c ∈ O := fun c => Iff.rfl
    have htot : ∀ c : Fin m → ℤ, c ∈ P ∨ -c ∈ P := by
      intro c
      rcases hOv (L.monomial c) with h | h
      · exact Or.inl ((hmemP c).2 h)
      · refine Or.inr ((hmemP _).2 ?_)
        rw [L.monomial_neg]
        exact h
    have hsat : ∀ c : Fin m → ℤ, ∀ n : ℕ, 0 < n → n • c ∈ P → c ∈ P := by
      intro c n hn h
      rw [hmemP] at h ⊢
      rw [L.monomial_nsmul] at h
      rcases hOv (L.monomial c) with h' | h'
      · exact h'
      · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
        have hx0 := L.monomial_ne_zero c
        have heq : L.monomial c ^ (n' + 1) * ((L.monomial c)⁻¹) ^ n' = L.monomial c := by
          rw [pow_succ, inv_pow]
          field_simp
        rw [← heq]
        exact mul_mem h (pow_mem h' _)
    have he : ∀ i ∈ componentIndices ξ R, (Pi.single i 1 : Fin m → ℤ) ∈ P := by
      intro i _
      rw [hmemP]
      refine hOR.1 (L.monomial_mem hX hR (fun l _ => ?_))
      rw [Pi.single_apply]
      split_ifs <;> norm_num
    obtain ⟨g, hg, hgP, hp⟩ := exists_pointed_vertex (componentIndices ξ R)
      (newtonExponents X D ξ KK (componentIndices ξ R)) (newtonExponents_nonempty hX hKK hM hR) P htot hsat he
    have hS : componentIndices ξ R ∈ F.strata := by
      rw [hstrata]
      exact mem_componentSupports.2 ⟨R, hR, rfl⟩
    have hU := F.isUnimodularVertex (componentIndices ξ R) hS g hg hp
    have hVM := vertexMonoid_subset_of (componentIndices ξ R) (newtonExponents X D ξ KK (componentIndices ξ R)) g P hsat he hgP
    have hraysupp : ∀ v ∈ (componentIndices ξ R).image (F.ray (componentIndices ξ R) g),
        SupportedIn (componentIndices ξ R) v := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
      exact hU.ray_supportedIn i hi
    have hdualO : Desingularization.WeakFactorization.ToroidalFans.dualConeMonomials D ξ R
        ((componentIndices ξ R).image (F.ray (componentIndices ξ R) g)) ⊆ O := by
      intro q hq
      obtain ⟨c, hc, hcv, hu⟩ := L.dualMonomials_form hX hR hraysupp hq
      have hcM : c ∈ vertexMonoid (componentIndices ξ R) (newtonExponents X D ξ KK (componentIndices ξ R)) g :=
        (hU.mem_vertexMonoid_iff c hc).2 (fun i hi => hcv _ (Finset.mem_image_of_mem _ hi))
      have hmc : L.monomial c ∈ O := (hmemP c).1 (hVM c hcM)
      have hu' : q / L.monomial c ∈ R ∧ q / L.monomial c ≠ 0 ∧ (q / L.monomial c)⁻¹ ∈ R := hu
      have hq' : q = q / L.monomial c * L.monomial c := by
        field_simp [L.monomial_ne_zero c]
      rw [hq']
      exact mul_mem (hOR.1 hu'.1) hmc
    have hRA : R ≤ Algebra.adjoin k ((R : Set K) ∪ Desingularization.WeakFactorization.ToroidalFans.dualConeMonomials D ξ R
        ((componentIndices ξ R).image (F.ray (componentIndices ξ R) g))) :=
      fun x hx => Algebra.subset_adjoin (Or.inl hx)
    have hAO : Algebra.adjoin k ((R : Set K) ∪ Desingularization.WeakFactorization.ToroidalFans.dualConeMonomials D ξ R
        ((componentIndices ξ R).image (F.ray (componentIndices ξ R) g))) ≤ O :=
      Algebra.adjoin_le (Set.union_subset (fun x hx => hOR.1 hx) hdualO)
    obtain ⟨hOloc, -, -⟩ := hB.val hOv
    obtain ⟨T, ⟨hTA, hOT⟩, -⟩ := hB.centre hOloc hAO
    obtain ⟨-, hAT, -⟩ := hB.spec_iff.1 hTA
    have hTR : LogRegularModels.Dominates T R := tmc_dominates_of_le (hRA.trans hAT) hOT.1 hOR
    have hTNB : T ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X KK :=
      mem_normalizedBlowup_of_chart hX hKK hM hR hg hU hTA hTR
    
    have hX' := hX
    obtain ⟨hXn, hDc, -, hsnc, -, -⟩ := hX'
    let G : LogRegularModels.TorusGrading k K 0 :=
      { pc := fun _ => ⊤
        one := Submodule.mem_top
        mul := fun _ _ _ _ _ _ => Submodule.mem_top
        inv := fun _ _ _ => Submodule.mem_top
        indep := by
          intro i
          have h0 : (⨆ (j : Fin 0 → ℤ) (_ : j ≠ i), (⊤ : Submodule k K)) = ⊥ := by
            refine le_bot_iff.1 (iSup₂_le fun j hj => absurd (Subsingleton.elim j i) hj)
          simp only [h0, disjoint_bot_right]
        frac := fun x => ⟨x, Submodule.mem_iSup_of_mem 0 Submodule.mem_top, 1,
          Submodule.mem_iSup_of_mem 0 Submodule.mem_top, one_ne_zero, (div_one x).symm⟩ }
    have hGinv : ∀ A : Subalgebra k K, G.IsInvariant A := by
      intro A x hx
      exact Submodule.mem_iSup_of_mem 0 ⟨Submodule.mem_top, hx⟩
    have hcov : G.IsCoveredByInvariantCharts X := by
      intro R₁ hR₁
      obtain ⟨A, hA, hR₁A, hAX⟩ := hV.pt hXn hR₁
      exact ⟨A, hA, hGinv A, hR₁A, hAX⟩
    have hidl : ∀ J, LogRegularModels.IsCoherentIdeal X J → G.IsInvariantIdeal X J := by
      intro J hJ A hA _ hAX
      obtain ⟨S, -, hSA, -, hSJ⟩ := hJ A hA hAX
      exact ⟨S, hSA, fun f _ => ⟨0, Submodule.mem_top⟩, hSJ⟩
    let FP : LogRegularModels.TorusInvariantPair k K 0 :=
      { X := X
        G := G
        π := D
        var := hXn
        inv := hcov
        idl := hDc
        πinv := hidl D hDc
        reg := fun R₁ hR₁ _ => by
          obtain ⟨C, -⟩ := hsnc R₁ hR₁
          exact ⟨C⟩ }
    have hNBvar := ((ChartProperties.normalizedBlowupProperties k).isVariety K 0 FP X KK hXn hcov hKK
      (hidl KK hKK)).1
    have hEq : R' = T := hV.dom_eq hNBvar hR' hTNB hOloc hOR' hOT
    subst hEq
    unfold Desingularization.WeakFactorization.ToroidalFans.toricModel
    simp only [Set.mem_ofPred_eq]
    refine ⟨R, hR, (componentIndices ξ R).image (F.ray (componentIndices ξ R) g), ?_, ?_, hTA, hTR⟩
    · exact (hΔ _).2 ⟨componentIndices ξ R, hS, g, hg, hp, Finset.Subset.refl _⟩
    · rw [localCone_eq_unitVectors]
      exact cone_subset_cone_unitVectors hU (Finset.Subset.refl _)
  · intro hR'
    have hR'0 := hR'
    unfold Desingularization.WeakFactorization.ToroidalFans.toricModel at hR'0
    simp only [Set.mem_ofPred_eq] at hR'0
    obtain ⟨R, hR, σ, hσ, hcone, hR'B, hdom⟩ := hR'0
    have hS : componentIndices ξ R ∈ F.strata := by
      rw [hstrata]
      exact mem_componentSupports.2 ⟨R, hR, rfl⟩
    rw [localCone_eq_unitVectors] at hcone
    obtain ⟨g, hg, hp, hσsub⟩ := hface σ hσ (componentIndices ξ R) hS hcone
    have hU := F.isUnimodularVertex (componentIndices ξ R) hS g hg hp
    obtain ⟨c, hcS, hcM, hc0, hc1⟩ := exists_face_cutting_functional (componentIndices ξ R) _ g _ _ hU σ hσsub
    obtain ⟨L⟩ := nonempty_localMonomialChart hX hR
    obtain ⟨hloc, hBR', hfrac⟩ := hB.spec_iff.1 hR'B
    have hAB : Algebra.adjoin k ((R : Set K) ∪ Desingularization.WeakFactorization.ToroidalFans.dualConeMonomials D ξ R
        ((componentIndices ξ R).image (F.ray (componentIndices ξ R) g))) ≤
        Algebra.adjoin k ((R : Set K) ∪ Desingularization.WeakFactorization.ToroidalFans.dualConeMonomials D ξ R σ) :=
      Algebra.adjoin_mono (Set.union_subset_union_right _ (dualMonomials_antitone (D := D) (ξ := ξ) (R := R) hσsub))
    obtain ⟨T, ⟨hTA, hR'T⟩, -⟩ := hB.centre hloc (hAB.trans hBR')
    obtain ⟨-, hAT, -⟩ := hB.spec_iff.1 hTA
    have hRA : R ≤ Algebra.adjoin k ((R : Set K) ∪ Desingularization.WeakFactorization.ToroidalFans.dualConeMonomials D ξ R
        ((componentIndices ξ R).image (F.ray (componentIndices ξ R) g))) :=
      fun x hx => Algebra.subset_adjoin (Or.inl hx)
    have hTR : LogRegularModels.Dominates T R := tmc_dominates_of_le (hRA.trans hAT) hR'T.1 hdom
    have hTNB : T ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X KK :=
      mem_normalizedBlowup_of_chart hX hKK hM hR hg hU hTA hTR
    suffices hEq : R' = T by rw [hEq]; exact hTNB
    refine le_antisymm ?_ hR'T.1
    have hsuppfull : ∀ v ∈ (componentIndices ξ R).image (F.ray (componentIndices ξ R) g),
        SupportedIn (componentIndices ξ R) v := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
      exact hU.ray_supportedIn i hi
    have hsuppσ : ∀ v ∈ σ, SupportedIn (componentIndices ξ R) v := fun v hv => hsuppfull v (hσsub hv)
    have hcr : ∀ i ∈ componentIndices ξ R, 0 ≤ intPairing c (F.ray (componentIndices ξ R) g i) :=
      (hU.mem_vertexMonoid_iff c hcS).1 hcM
    have hcfull : ∀ v ∈ (componentIndices ξ R).image (F.ray (componentIndices ξ R) g), 0 ≤ intPairing c v := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
      exact hcr i hi
    have htT : L.monomial c ∈ T :=
      hAT (Algebra.subset_adjoin (Or.inr (L.monomial_mem_dualMonomials hX hR hsuppfull hcS hcfull)))
    have hnegS : SupportedIn (componentIndices ξ R) (-c) := fun i hi => by simp [hcS i hi]
    have htinvR' : (L.monomial c)⁻¹ ∈ R' := by
      rw [← L.monomial_neg]
      refine hBR' (Algebra.subset_adjoin (Or.inr (L.monomial_mem_dualMonomials hX hR hsuppσ hnegS ?_)))
      intro v hv
      have h0 := hc0 v hv
      simp only [intPairing, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at h0 ⊢
      linarith
    have htinvT : (L.monomial c)⁻¹ ∈ T := by
      have hu : LogRegularModels.IsUnitIn R' (L.monomial c) :=
        ⟨hR'T.1 htT, L.monomial_ne_zero c, htinvR'⟩
      have hu' : L.monomial c ∈ T ∧ L.monomial c ≠ 0 ∧ (L.monomial c)⁻¹ ∈ T :=
        tmc_isUnitIn_of_dominates hR'T htT hu
      exact hu'.2.2
    have hBT : Algebra.adjoin k ((R : Set K) ∪ Desingularization.WeakFactorization.ToroidalFans.dualConeMonomials D ξ R σ) ≤ T := by
      refine Algebra.adjoin_le (Set.union_subset (fun x hx => (hRA.trans hAT) hx) ?_)
      intro q hq
      obtain ⟨d, hdS, hdσ, hu⟩ := L.dualMonomials_form hX hR hsuppσ hq
      set N : ℕ := ∑ i ∈ componentIndices ξ R, (intPairing d (F.ray (componentIndices ξ R) g i)).natAbs with hN
      have hdN : ∀ v ∈ (componentIndices ξ R).image (F.ray (componentIndices ξ R) g),
          0 ≤ intPairing (d + N • c) v := by
        intro v hv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
        have hsplit : intPairing (d + N • c) (F.ray (componentIndices ξ R) g i) =
            intPairing d (F.ray (componentIndices ξ R) g i) + (N : ℤ) * intPairing c (F.ray (componentIndices ξ R) g i) := by
          unfold intPairing
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
          ring
        rw [hsplit]
        by_cases hmem : F.ray (componentIndices ξ R) g i ∈ σ
        · rw [hc0 _ hmem, mul_zero, add_zero]
          exact hdσ _ hmem
        · have h1 := hc1 i hi hmem
          have hle : ((intPairing d (F.ray (componentIndices ξ R) g i)).natAbs : ℤ) ≤ (N : ℤ) := by
            rw [hN]
            exact_mod_cast Finset.single_le_sum (f := fun i => (intPairing d (F.ray (componentIndices ξ R) g i)).natAbs)
              (fun _ _ => Nat.zero_le _) hi
          have habs : -(intPairing d (F.ray (componentIndices ξ R) g i)) ≤
              ((intPairing d (F.ray (componentIndices ξ R) g i)).natAbs : ℤ) := by
            rw [Int.natCast_natAbs]
            exact neg_le_abs _
          nlinarith
      have hsuppdN : SupportedIn (componentIndices ξ R) (d + N • c) := fun i hi => by
        simp [hdS i hi, hcS i hi]
      have hmT : L.monomial (d + N • c) ∈ T :=
        hAT (Algebra.subset_adjoin (Or.inr (L.monomial_mem_dualMonomials hX hR hsuppfull hsuppdN hdN)))
      have hu' : q / L.monomial d ∈ R ∧ q / L.monomial d ≠ 0 ∧ (q / L.monomial d)⁻¹ ∈ R := hu
      have hq' : q = q / L.monomial d * L.monomial (d + N • c) * ((L.monomial c)⁻¹) ^ N := by
        rw [L.monomial_add, L.monomial_nsmul, inv_pow]
        have h1 := L.monomial_ne_zero d
        have h2 := L.monomial_ne_zero c
        field_simp
      rw [hq']
      exact mul_mem (mul_mem ((hRA.trans hAT) hu'.1) hmT) (pow_mem htinvT _)
    intro x hx
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hfrac x hx
    have hbu' : LogRegularModels.IsUnitIn T b := tmc_isUnitIn_of_dominates hR'T (hBT hb) hbu
    have hbu'' : b ∈ T ∧ b ≠ 0 ∧ b⁻¹ ∈ T := hbu'
    rw [div_eq_mul_inv]
    exact mul_mem (hBT ha) hbu''.2.2

end
end Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup

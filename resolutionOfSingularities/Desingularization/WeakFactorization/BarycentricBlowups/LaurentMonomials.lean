import Desingularization.WeakFactorization.BarycentricBlowups.AdmissibleStages
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalProperties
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
namespace Desingularization.WeakFactorization.BarycentricBlowups
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs

universe u

def chartMonoid {r : ℕ} (T : Finset (Fin r)) (j : Fin r) : AddSubmonoid (Fin r → ℤ) :=
  AddSubmonoid.closure ({a | ∀ i, 0 ≤ a i} ∪ (fun t => Pi.single t 1 - Pi.single j 1) '' (T : Set (Fin r)))

theorem mem_chartMonoid {r : ℕ} {T : Finset (Fin r)} {j : Fin r} (hj : j ∈ T) (a : Fin r → ℤ) :
    a ∈ chartMonoid T j ↔ (∀ i, i ≠ j → 0 ≤ a i) ∧ 0 ≤ ∑ t ∈ T, a t := by
  classical
  constructor
  · intro ha
    induction ha using AddSubmonoid.closure_induction with
    | mem x hx =>
      rcases hx with hx | ⟨t, ht, rfl⟩
      · exact ⟨fun i _ => hx i, Finset.sum_nonneg fun i _ => hx i⟩
      · refine ⟨fun i hi => ?_, ?_⟩
        · simp only [Pi.sub_apply, Pi.single_apply, if_neg hi]
          split_ifs <;> norm_num
        · simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_pi_single', if_pos (Finset.mem_coe.mp ht), if_pos hj, sub_self, le_refl]
    | zero => exact ⟨fun i _ => le_refl _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨hx1, hx2⟩ := hx
      obtain ⟨hy1, hy2⟩ := hy
      refine ⟨fun i hi => ?_, ?_⟩
      · simp only [Pi.add_apply]; exact add_nonneg (hx1 i hi) (hy1 i hi)
      · simp only [Pi.add_apply, Finset.sum_add_distrib]; exact add_nonneg hx2 hy2
  · rintro ⟨h1, h2⟩
    set S := T.erase j with hS
    set g : Fin r → (Fin r → ℤ) := fun t => Pi.single t 1 - Pi.single j 1 with hg
    set b : Fin r → ℤ := a - ∑ t ∈ S, a t • g t with hb
    have hbv : ∀ i, b i = if i = j then ∑ t ∈ T, a t else if i ∈ T then 0 else a i := by
      intro i
      have hsum : (∑ t ∈ S, a t • g t) i = (if i ∈ S then a i else 0) - (if i = j then ∑ t ∈ S, a t else 0) := by
        simp only [Finset.sum_apply, Pi.smul_apply, hg, Pi.sub_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
        congr 1
        · simp [Pi.single_apply, Finset.sum_ite_eq']
        · by_cases hij : i = j
          · subst hij; simp [Pi.single_apply]
          · simp [Pi.single_apply, hij]
      rw [hb, Pi.sub_apply, hsum]
      by_cases hij : i = j
      · subst hij
        have : i ∉ S := by simp [hS]
        rw [if_neg this, if_pos rfl, if_pos rfl, ← Finset.add_sum_erase T a hj]
        ring
      · rw [if_neg hij, if_neg hij]
        by_cases hiT : i ∈ T
        · have : i ∈ S := Finset.mem_erase.mpr ⟨hij, hiT⟩
          rw [if_pos this, if_pos hiT]; ring
        · have : i ∉ S := fun h => hiT (Finset.mem_of_mem_erase h)
          rw [if_neg this, if_neg hiT]; ring
    have hbnn : ∀ i, 0 ≤ b i := by
      intro i
      rw [hbv i]
      split_ifs with hij hiT
      · exact h2
      · exact le_refl _
      · exact h1 i hij
    have ha : a = b + ∑ t ∈ S, a t • g t := by rw [hb]; abel
    rw [ha]
    refine add_mem (AddSubmonoid.subset_closure (Or.inl hbnn)) (sum_mem fun t ht => ?_)
    have htj : t ≠ j := Finset.ne_of_mem_erase ht
    have htT : t ∈ T := Finset.mem_of_mem_erase ht
    have hat : a t = ((a t).toNat : ℤ) := (Int.toNat_of_nonneg (h1 t htj)).symm
    rw [hat, natCast_zsmul]
    exact nsmul_mem (S := chartMonoid T j) (AddSubmonoid.subset_closure (Or.inr ⟨t, htT, rfl⟩)) _

theorem chartMonoid_saturated {r : ℕ} {T : Finset (Fin r)} {j : Fin r} (hj : j ∈ T) :
    ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ chartMonoid T j → a ∈ chartMonoid T j := by
  intro a n hn hna
  rw [mem_chartMonoid hj] at hna ⊢
  obtain ⟨h1, h2⟩ := hna
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  refine ⟨fun i hi => ?_, ?_⟩
  · have := h1 i hi
    simp only [Pi.smul_apply, nsmul_eq_mul] at this
    exact nonneg_of_mul_nonneg_right (by simpa [mul_comm] using this) hn'
  · simp only [Pi.smul_apply, nsmul_eq_mul, ← Finset.mul_sum] at h2
    exact nonneg_of_mul_nonneg_right (by simpa [mul_comm] using h2) hn'

theorem chartMonoid_fg {r : ℕ} (T : Finset (Fin r)) (j : Fin r) : (chartMonoid T j).FG := by
  classical
  let G := Finset.univ.image (fun i : Fin r => (Pi.single i 1 : Fin r → ℤ)) ∪
    T.image (fun t => Pi.single t 1 - Pi.single j 1)
  refine (AddSubmonoid.fg_iff _).2 ⟨(G : Set (Fin r → ℤ)), ?_, G.finite_toSet⟩
  dsimp only [G]
  rw [Finset.coe_union, Finset.coe_image, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  apply le_antisymm
  · refine AddSubmonoid.closure_le.mpr ?_
    rintro x (⟨i, rfl⟩ | hx)
    · refine AddSubmonoid.subset_closure (Or.inl fun l => ?_)
      simp only [Pi.single_apply]; split_ifs <;> norm_num
    · exact AddSubmonoid.subset_closure (Or.inr hx)
  · refine AddSubmonoid.closure_le.mpr ?_
    rintro x (hx | hx)
    · have hxe : x = ∑ i, (x i).toNat • (Pi.single i 1 : Fin r → ℤ) := by
        conv_lhs => rw [← Finset.univ_sum_single x]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Pi.single_smul, nsmul_eq_mul, mul_one, Int.toNat_of_nonneg (hx i)]
      rw [hxe]
      exact sum_mem fun i _ => nsmul_mem (S := AddSubmonoid.closure (Set.range (fun i : Fin r => (Pi.single i 1 : Fin r → ℤ)) ∪ (fun t => Pi.single t 1 - Pi.single j 1) '' (T : Set (Fin r)))) (AddSubmonoid.subset_closure (Or.inl ⟨i, rfl⟩)) _
    · exact AddSubmonoid.subset_closure (Or.inr hx)

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (F : BirationalAlgebraFacts k) {K : Type u} [Field K] [Algebra k K]

theorem laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (a + b) = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e b := by
  simp only [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem laurentMonomial_single {r : ℕ} (e : Fin r → Kˣ) (i : Fin r) : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (Pi.single i 1) = (e i : K) := by
  classical
  show ((∏ x, e x ^ (Pi.single i (1 : ℤ) : Fin r → ℤ) x : Kˣ) : K) = (e i : K)
  rw [Fintype.prod_eq_single i (fun x hx => by rw [Pi.single_eq_of_ne hx, zpow_zero])]
  simp

theorem laurentMonomial_single_sub_single {r : ℕ} (e : Fin r → Kˣ) (t j : Fin r) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (Pi.single t 1 - Pi.single j 1) = (e t : K) / e j := by
  have hsub : ∀ a b : Fin r → ℤ, Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (a - b) = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e b := by
    intro a b
    simp only [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial, Pi.sub_apply, zpow_sub, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib, Units.val_mul, Units.val_inv_eq_inv_val]
  rw [hsub, laurentMonomial_single, laurentMonomial_single]

theorem laurentMonomial_mem_of_nonneg {r : ℕ} (e : Fin r → Kˣ) {R : Subalgebra k K} (he : ∀ i, (e i : K) ∈ R)
    {a : Fin r → ℤ} (ha : ∀ i, 0 ≤ a i) : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a ∈ R := by
  show ((∏ i, e i ^ a i : Kˣ) : K) ∈ R
  rw [Units.coe_prod]
  refine Subalgebra.prod_mem _ fun i _ => ?_
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (ha i)
  rw [hn, zpow_natCast, Units.val_pow_eq_pow_val]
  exact Subalgebra.pow_mem _ (he i) n

include F

theorem mem_spec_adjoin_ratios {X : _root_.Desingularization.LogRegularModels.Model k K} {π₀ : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {V : _root_.Desingularization.LogRegularModels.Model k K} (hG : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsGoodModelOver X π₀ V) {η : Subalgebra k K}
    (hηV : η ∈ V) (h2 : 2 ≤ (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) η).ncard) {R : Subalgebra k K} (hR : R ∈ V)
    (Cd : _root_.Desingularization.LogRegularModels.LogCoordinates R (_root_.Desingularization.LogRegularModels.pullback X π₀ R)) (hCd : Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord Cd) (T : Finset (Fin Cd.r))
    (hcl : Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η R = _root_.Desingularization.LogRegularModels.spanIn R ((fun i => (Cd.e i : K)) '' (T : Set (Fin Cd.r))))
    {j : Fin Cd.r} (hjT : j ∈ T) {ρ : Subalgebra k K} (hρ : ρ ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup V (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η)) (hd : _root_.Desingularization.LogRegularModels.Dominates ρ R)
    (hB₀ : ∀ t ∈ T, (Cd.e t : K) / Cd.e j ∈ ρ) :
    ρ ∈ _root_.Desingularization.LogRegularModels.spec (Algebra.adjoin k ((R : Set K) ∪ (fun t => (Cd.e t : K) / Cd.e j) '' (T : Set (Fin Cd.r)))) := by
  classical
  have SP := F.subalgebra_spectrum
  have NV := F.normal_variety
  have CI := F.coherent_ideals
  have hV : _root_.Desingularization.LogRegularModels.IsNormalVariety V := hG.2.2.1
  
  have heR : ∀ i, (Cd.e i : K) ∈ R := by
    intro i
    have hmem : (Pi.single i 1 : Fin Cd.r → ℤ) ∈ Cd.Q := (hCd _).mpr (fun l => by
      simp only [Pi.single_apply]; split_ifs <;> norm_num)
    have hne : (Pi.single i 1 : Fin Cd.r → ℤ) ≠ 0 := by
      intro h; have := congrFun h i; simp at this
    have hx : (Cd.e i : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
      rw [Cd.maxl]
      exact Submodule.subset_span (Or.inl ⟨Pi.single i 1, hmem, hne, (laurentMonomial_single Cd.e i).symm⟩)
    exact hx.1
  
  have hRB : R ≤ Algebra.adjoin k ((R : Set K) ∪ (fun t => (Cd.e t : K) / Cd.e j) '' (T : Set (Fin Cd.r))) :=
    fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hBρ : Algebra.adjoin k ((R : Set K) ∪ (fun t => (Cd.e t : K) / Cd.e j) '' (T : Set (Fin Cd.r))) ≤ ρ :=
    Algebra.adjoin_le (Set.union_subset (fun x hx => hd.1 hx) (by rintro _ ⟨t, ht, rfl⟩; exact hB₀ t ht))
  have hmonoB : ∀ a ∈ chartMonoid T j, Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial Cd.e a ∈
      Algebra.adjoin k ((R : Set K) ∪ (fun t => (Cd.e t : K) / Cd.e j) '' (T : Set (Fin Cd.r))) := by
    intro a ha
    induction ha using AddSubmonoid.closure_induction with
    | mem x hx =>
      rcases hx with hx | ⟨t, ht, rfl⟩
      · exact laurentMonomial_mem_of_nonneg Cd.e (fun i => hRB (heR i)) hx
      · rw [laurentMonomial_single_sub_single]
        exact Algebra.subset_adjoin (Or.inr ⟨t, ht, rfl⟩)
    | zero =>
      have h0 : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial Cd.e 0 = 1 := by simp [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial]
      rw [h0]; exact one_mem _
    | add x y _ _ hx hy =>
      rw [laurentMonomial_add]; exact mul_mem hx hy
  
  have hcoh := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialIdeals.isIdealSheaf_pullback CI hG
  obtain ⟨A, hA, hRA, hAV⟩ := NV.pt hV hR
  obtain ⟨S0, hS0f, hS0A, -, hS0⟩ := hcoh A hA hAV
  obtain ⟨s, hsA, hsR, a₀, hchart⟩ := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.existsLogChartNearPoint k K
    (_root_.Desingularization.LogRegularModels.pullback X π₀) A R hA hRA ⟨S0, hS0f, hS0A, hS0⟩ Cd
  have hAR : A ≤ R := ((SP.spec_iff).mp hRA).2.1
  have hAA1 : A ≤ Desingularization.SemistableReduction.BirationalAlgebra.away A s := by
    unfold Desingularization.SemistableReduction.BirationalAlgebra.away
    exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hA1R : Desingularization.SemistableReduction.BirationalAlgebra.away A s ≤ R := by
    unfold Desingularization.SemistableReduction.BirationalAlgebra.away
    exact Algebra.adjoin_le (Set.union_subset (fun x hx => hAR hx) (by rintro _ rfl; exact hsR.2.2))
  have hRA1 : R ∈ _root_.Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.away A s) := SP.mid hRA hAA1 hA1R
  
  have hQle : Cd.Q ≤ chartMonoid T j := fun a ha => AddSubmonoid.subset_closure (Or.inl ((hCd a).mp ha))
  obtain ⟨hA2norm, -⟩ := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.logChartSaturatedExtension k K
    (_root_.Desingularization.LogRegularModels.pullback X π₀) (fun _ => {Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial Cd.e a₀}) (Desingularization.SemistableReduction.BirationalAlgebra.away A s) Cd.r Cd.c Cd.d Cd.e Cd.Q
    (chartMonoid T j) Cd.y Cd.W a₀ hchart hQle (chartMonoid_fg T j) (chartMonoid_saturated hjT) (fun _ _ => rfl)
  have hA2B : Algebra.adjoin k ((Desingularization.SemistableReduction.BirationalAlgebra.away A s : Set K) ∪ {f | ∃ a ∈ chartMonoid T j, f = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial Cd.e a}) ≤
      Algebra.adjoin k ((R : Set K) ∪ (fun t => (Cd.e t : K) / Cd.e j) '' (T : Set (Fin Cd.r))) :=
    Algebra.adjoin_le (Set.union_subset (fun x hx => hRB (hA1R hx)) (by rintro _ ⟨a, ha, rfl⟩; exact hmonoB a ha))
  
  obtain ⟨_, _, _, _, _, A', _, hρA', _⟩ := id hρ
  have hρloc := ((SP.spec_iff).mp hρA').1
  obtain ⟨R2, ⟨hR2spec, hR2dom⟩, -⟩ := SP.centre hρloc (hA2B.trans hBρ)
  have hR2norm := Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.isNormal_of_mem_spec hA2norm hR2spec
  have hA2R2 := ((SP.spec_iff).mp hR2spec).2.1
  have hunit : ∀ b ∈ R2, _root_.Desingularization.LogRegularModels.IsUnitIn ρ b → _root_.Desingularization.LogRegularModels.IsUnitIn R2 b := by
    intro b hb hbρ
    by_contra hn
    exact (hR2dom.2 ⟨hb, hn⟩).2 hbρ
  have hRR2 : R ≤ R2 := by
    intro x hx
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := ((SP.spec_iff).mp hRA1).2.2 x hx
    have hb2 : b ∈ R2 := hA2R2 (Algebra.subset_adjoin (Or.inl hb))
    have hbu2 := hunit b hb2 ⟨hd.1 hbu.1, hbu.2.1, hd.1 hbu.2.2⟩
    rw [div_eq_mul_inv]
    exact mul_mem (hA2R2 (Algebra.subset_adjoin (Or.inl ha))) hbu2.2.2
  have hratio : ∀ t ∈ T, (Cd.e t : K) / Cd.e j ∈ R2 := by
    intro t ht
    rw [← laurentMonomial_single_sub_single Cd.e t j]
    exact hA2R2 (Algebra.subset_adjoin (Or.inr ⟨_, AddSubmonoid.subset_closure (Or.inr ⟨t, ht, rfl⟩), rfl⟩))
  
  have NBD := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k
  have hJ := closureIdeal_isIdeal F hV hηV h2
  obtain ⟨s', hs'S, -, hρN⟩ := (NBD.at_pt hV hJ hR hcl).mp ⟨hρ, hd.1⟩
  obtain ⟨t0, ht0, rfl⟩ := hs'S
  have hNρ := ((SP.spec_iff).mp hρN).2.1
  have hej : (Cd.e j : K) / Cd.e t0 ∈ ρ :=
    hNρ (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogBlowupPoints.le_normalize _ (Algebra.subset_adjoin (Or.inr ⟨_, ⟨j, hjT, rfl⟩, rfl⟩)))
  have ht0j : _root_.Desingularization.LogRegularModels.IsUnitIn R2 ((Cd.e t0 : K) / Cd.e j) :=
    hunit _ (hratio t0 ht0) ⟨hB₀ t0 ht0, div_ne_zero (Units.ne_zero _) (Units.ne_zero _), by rw [inv_div]; exact hej⟩
  have hS : ∀ x ∈ (fun i => (Cd.e i : K)) '' (T : Set (Fin Cd.r)), x / Cd.e t0 ∈ R2 := by
    rintro _ ⟨t, ht, rfl⟩
    have h2' := ht0j.2.2
    rw [inv_div] at h2'
    have hj0 : (Cd.e j : K) ≠ 0 := Units.ne_zero _
    have ht0' : (Cd.e t0 : K) ≠ 0 := Units.ne_zero _
    have heq : (Cd.e t : K) / Cd.e t0 = (Cd.e t / Cd.e j) * (Cd.e j / Cd.e t0) := by
      field_simp
    rw [heq]
    exact mul_mem (hratio t ht) h2'
  have hNR2 := Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.normalizedBlowupChart_le SP hRR2 hR2norm hS
  have hρR2 := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogBlowupPoints.le_of_mem_spec_of_dominates SP hρN hNR2 le_rfl hR2dom
  have hρeq : ρ = R2 := le_antisymm hρR2 hR2dom.1
  rw [← hρeq] at hR2spec
  exact SP.mid hR2spec hA2B hBρ

end
end Desingularization.WeakFactorization.BarycentricBlowups

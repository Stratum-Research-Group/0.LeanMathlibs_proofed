import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.ComponentIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussExtensionExistence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.PolydiscBoundsOfAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.WeightedBoundProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeGrading
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.StableIdealHomogeneousComponents
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Submodule
universe u

theorem exists_mem_of_forall₂_of_mem_left {α β : Type*} {r : α → β → Prop} {l₁ : List α} {l₂ : List β} (h : List.Forall₂ r l₁ l₂)
    {a : α} (ha : a ∈ l₁) : ∃ b ∈ l₂, r a b := by
  induction h with
  | nil => simp at ha
  | cons hab _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, h⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
  {v : ι → B.K} {N : ι → ℕ}

theorem exists_coeff_expansion_mul_prod_pow {p : LocalPresentation vk A.K} {p' : LocalPresentation vk B.K} (hp : ExtendsPresentationFixingVars i v p p') (f : A.K) (d : ι → ℕ) (α) :
    ∃ β, coeff β (p'.τ (i f * ∏ t, v t ^ d t)) = i (coeff α (p.τ f)) * ∏ t, v t ^ d t := by
  obtain ⟨⟨h, -, -, hco⟩, hv⟩ := hp
  refine ⟨Finsupp.equivMapDomain (finCongr h).symm α, ?_⟩
  have hvd : p'.τ (∏ t, v t ^ d t) = C (∏ t, v t ^ d t) := by
    rw [map_prod, map_prod]; exact Finset.prod_congr rfl (fun t _ => by rw [map_pow, map_pow, hv t])
  rw [map_mul, hvd, coeff_mul_C]
  obtain ⟨hf', e⟩ := hco ⟨f, Algebra.mem_top⟩ (Finsupp.equivMapDomain (finCongr h).symm α)
  rw [← Finsupp.equivMapDomain_trans, Equiv.symm_trans_self, Finsupp.equivMapDomain_refl] at e
  rw [show i f = ((i.restrictScalars vk.integer).comp (Subalgebra.val ⊤)) ⟨f, Algebra.mem_top⟩ from rfl, e]
  rfl

theorem mul_inv_pow_mem_of_mul_prod_mem_cubeChartOfGenerator (L : AlgebraicLemmas vk) (hWeightedBoundProperties : WeightedBoundProperties vk) (hc : IsCube A B i v N) {baseChart : Subalgebra vk.integer A.K} {g : A.K}
    (hg : g ∈ baseChart) (hg0 : g ≠ 0) {R1 : Subalgebra vk.integer A.K} (hR1 : CommutativeAlgebra.IsPoint R1) (hA0 : baseChart ≤ R1) {f : A.K} {e : ι → ℤ}
    (hmem : i f * ∏ t, v t ^ e t ∈ BallFamilies.cubeChartOfGenerator i baseChart g v N) : f * (g ^ (∑ t, N t * (-(e t)).toNat))⁻¹ ∈ R1 := by
  rw [L.valTest.mem hR1]
  intro w hwR hwC
  have hvars : IsPurelyTranscendentalBy i v := ⟨hc.indep, hc.gen⟩
  have hwg0 : w.v g ≠ 0 := by
    rw [← toMonoidWithZeroHom_apply w hwR]; exact (map_ne_zero (toMonoidWithZeroHom w hwR)).2 hg0
  have hwg : 0 < w.v g := lt_of_le_of_ne (w.nonneg g) (Ne.symm hwg0)
  have hA0le : ∀ a ∈ baseChart, w.v a ≤ 1 := fun a ha => (hwC.2 a (hA0 ha)).1
  have hg1 : w.v g ≤ 1 := hA0le g hg
  obtain ⟨c, hcdef⟩ : ∃ c : ι → ℝ, ∀ t, c t = if 0 ≤ e t then 1 else w.v g ^ N t := ⟨_, fun _ => rfl⟩
  have hcpos : ∀ t, 0 < c t := by
    intro t; rw [hcdef]; split_ifs
    · exact one_pos
    · exact pow_pos hwg _
  have hc1 : ∀ t, c t ≤ 1 := by
    intro t; rw [hcdef]; split_ifs
    · exact le_rfl
    · exact pow_le_one₀ hwg.le hg1
  have hc2 : ∀ t, w.v g ^ N t ≤ c t := by
    intro t; rw [hcdef]; split_ifs
    · exact pow_le_one₀ hwg.le hg1
    · exact le_rfl
  obtain ⟨η, hη, -⟩ := GaussExtensionProperties.existsUnique_isGaussExtension hWeightedBoundProperties i v c w hvars hcpos
  have htop : η.R = ⊤ := ((GaussExtensionProperties.support_eq_top_iff_and_isUnitIn_vars hvars hη hcpos).1).2 hwR
  have hres : ∀ x, w.v x = η.v (i x) := hη.1.2
  have hvc : ∀ t, η.v (v t) = c t := hη.2.2.1
  have hadj : Algebra.adjoin vk.integer ((baseChart.map (i.restrictScalars vk.integer) : Set B.K) ∪ Set.range v ∪ Set.range (fun a => i g ^ N a / v a)) ≤
      unitBall η htop := by
    rw [Algebra.adjoin_le_iff]
    rintro x ((hx | ⟨t, rfl⟩) | ⟨t, rfl⟩)
    · obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.1 hx
      show η.v (i a) ≤ 1; rw [← hres]; exact hA0le a ha
    · show η.v (v t) ≤ 1; rw [hvc]; exact hc1 t
    · show η.v (i g ^ N t / v t) ≤ 1
      rw [div_eq_mul_inv, toFun_mul η htop, ← toMonoidWithZeroHom_apply η htop (v t)⁻¹, map_inv₀, toMonoidWithZeroHom_apply, hvc,
        ← toMonoidWithZeroHom_apply η htop, map_pow, toMonoidWithZeroHom_apply, ← hres, ← div_eq_mul_inv, div_le_one (hcpos t)]
      exact hc2 t
  have hC : BallFamilies.cubeChartOfGenerator i baseChart g v N ≤ unitBall η htop := by
    unfold BallFamilies.cubeChartOfGenerator GlobalPrincipalization.normalization
    rw [Algebra.adjoin_le_iff]
    intro y hy
    exact toFun_le_one_of_isIntegral η htop (fun a ha => hadj ha) hy
  have h1 := hC hmem
  rw [mem_unitBall_iff, toFun_mul η htop, ← toMonoidWithZeroHom_apply η htop (∏ t, _), map_prod] at h1
  simp only [map_zpow₀, toMonoidWithZeroHom_apply, hvc] at h1
  have hprod : ∏ t, c t ^ e t = (w.v g ^ (∑ t, N t * (-(e t)).toNat))⁻¹ := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [hcdef]; split_ifs with h
    · have h0 : (-(e t)).toNat = 0 := by omega
      rw [one_zpow, h0, mul_zero, pow_zero, inv_one]
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, e t = -(m : ℤ) := ⟨(-(e t)).toNat, by omega⟩
      rw [hm, neg_neg, Int.toNat_natCast, zpow_neg, zpow_natCast, pow_mul]
  rw [toFun_mul w hwR, ← toMonoidWithZeroHom_apply w hwR (g ^ _)⁻¹, map_inv₀, map_pow, toMonoidWithZeroHom_apply, ← hprod, hres f]
  exact h1

theorem mem_of_mem_component_of_mem_iSup {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading vk K j)
    (D : (Fin j → ℤ) → Submodule vk.integer K) (hD : ∀ u x, x ∈ D u → x ∈ G.pc u) {w : Fin j → ℤ} {x : K}
    (hx : x ∈ G.pc w) (hxD : x ∈ ⨆ u, D u) : x ∈ D w := by
  classical
  obtain ⟨δ, hδ, hs⟩ := (Submodule.mem_iSup_iff_exists_finsupp D x).mp hxD
  have heq := (iSupIndep_iff_finsetSum_eq_imp_eq G.pc).mp G.indep (insert w δ.support) (fun u => δ u) (Pi.single w x)
    (fun u _ => ⟨hD u _ (hδ u), by
      by_cases h : u = w
      · subst h; rw [Pi.single_eq_same]; exact hx
      · rw [Pi.single_eq_of_ne h]; exact zero_mem _⟩)
    (by
      rw [Finset.sum_pi_single', if_pos (Finset.mem_insert_self _ _), ← hs, Finsupp.sum]
      exact (Finset.sum_subset (Finset.subset_insert _ _)
        (fun u _ hu => Finsupp.notMem_support_iff.mp hu)).symm)
  have h1 := heq w (Finset.mem_insert_self _ _)
  rw [Pi.single_eq_same] at h1
  rw [← h1]; exact hδ w

theorem exists_finite_generators_componentIdeal (L : AlgebraicLemmas vk) (hCubeChartsOverPrincipal : BallFamilies.CubeChartsOverPrincipalChart vk) (hc : IsCube A B i v N) {Φ : IdealSheaf vk B.K}
    (hΦi : IsCoherentIdealSheaf B.variety Φ) (hΦv : B.F.G.IsHomogeneousIdeal B.variety Φ) (d : ι → ℕ)
    (hcos : ∃ K : ℕ, ∀ R ∈ A.variety, ∀ p ∈ A.F.π R, ∀ R'' ∈ B.variety, R.map (i.restrictScalars vk.integer) ≤ R'' → i (p ^ K) * ∏ t, v t ^ d t ∈ Φ R'')
    {baseChart : Subalgebra vk.integer A.K} {g : A.K} (hA : IsInvariantPrincipalChart A baseChart g) :
    ∃ T, T.Finite ∧ CommutativeAlgebra.IsGeneratedOn baseChart (componentIdeal A B i v Φ d) T ∧ (∀ f ∈ T, CommutativeAlgebra.IsHomogeneous A.F.G f) ∧ ∃ f ∈ T, f ≠ 0 := by
  classical
  have hWeightedBoundProperties : WeightedBoundProperties vk := weightedBoundProperties vk
  obtain ⟨SJ, ⟨hSJA, hSJgen⟩, hSJhom, -⟩ := exists_generators_componentIdeal L hCubeChartsOverPrincipal hc hΦi hΦv d hcos hA
  obtain ⟨hCc, hCsub, hCi, hCge, hCpts⟩ := cubeChartOfGenerator_isAffineChart_and_dominates L hCubeChartsOverPrincipal hc hA
  obtain ⟨S, hSfin, ⟨hSC, hSgen⟩, hShom, hS0, hSne⟩ := L.idls.inv_fin hΦi hΦv hCc hCi hCsub
  obtain ⟨σ, hσ⟩ := hc.wt
  have hq := (BallFamilies.cubeGradingDetermined vk i ι v N A.F.G B.F.G σ ⟨hc.pos, hc.indep, hc.gen⟩ hσ).1
  have hv0 : ∀ a, v a ≠ 0 := fun a => hc.indep.ne_zero a
  have hvC : ∀ t, v t ∈ BallFamilies.cubeChartOfGenerator i baseChart g v N := fun t => by
    apply le_normalization; exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨t, rfl⟩))
  have huC : ∀ t, i g ^ N t / v t ∈ BallFamilies.cubeChartOfGenerator i baseChart g v N := fun t => by
    apply le_normalization; exact Algebra.subset_adjoin (Or.inr ⟨t, rfl⟩)
  obtain ⟨Wf, hWf⟩ : ∃ Wf : (Fin A.j → ℤ) → (ι → ℤ) → (Fin B.j → ℤ), ∀ l e, Wf l e = fun b => Sum.elim l e (σ b) :=
    ⟨_, fun _ _ => rfl⟩
  have hσ' : ∀ l (e : ι → ℤ) f, f ∈ A.F.G.pc l → i f * ∏ a, v a ^ e a ∈ B.F.G.pc (Wf l e) :=
    fun l e f hf => by rw [hWf]; exact hσ l e f hf
  have hq' : ∀ l e, (B.F.G.pc (Wf l e) : Set B.K) = BallFamilies.cubeGradedPiece i A.F.G v l e := fun l e => by rw [hWf]; exact hq l e
  have hWsub : ∀ l l' e e', Wf l e - Wf l' e' = Wf (l - l') (e - e') := by
    intro l l' e e'; rw [hWf, hWf, hWf]; funext b
    rw [Pi.sub_apply]; rcases σ b with a | a <;> rfl
  have hform : ∀ s, CommutativeAlgebra.IsHomogeneous B.F.G s →
      ∃ (l : Fin A.j → ℤ) (e : ι → ℤ) (f : A.K), f ∈ A.F.G.pc l ∧ s = i f * ∏ a, v a ^ e a := by
    rintro s ⟨l', hl'⟩
    have hle : Wf (fun j => l' (σ.symm (Sum.inl j))) (fun a => l' (σ.symm (Sum.inr a))) = l' := by
      rw [hWf]; funext b
      rcases h : σ b with j | a
      · show l' (σ.symm (Sum.inl j)) = l' b; rw [← h, Equiv.symm_apply_apply]
      · show l' (σ.symm (Sum.inr a)) = l' b; rw [← h, Equiv.symm_apply_apply]
    have h2 : s ∈ (B.F.G.pc (Wf (fun j => l' (σ.symm (Sum.inl j))) (fun a => l' (σ.symm (Sum.inr a)))) : Set B.K) := by
      rw [hle]; exact hl'
    rw [hq'] at h2
    obtain ⟨f, hf, e⟩ := h2
    exact ⟨_, _, f, hf, e⟩
  choose! ls es fs hfs hse using (fun s (hs : s ∈ S) => hform s (hShom s hs))
  have hsW : ∀ s ∈ S, s ∈ B.F.G.pc (Wf (ls s) (es s)) := by
    intro s hs
    have h1 := hσ' (ls s) (es s) (fs s) (hfs s hs)
    rw [← hse s hs] at h1; exact h1
  obtain ⟨n, hn⟩ : ∃ n : B.K → ℕ, ∀ s, n s = ∑ t, N t * (-((d t : ℤ) - es s t)).toNat := ⟨_, fun _ => rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : B.K → A.K, ∀ s, τ s = g ^ n s * fs s := ⟨_, fun _ => rfl⟩
  have hmon : ∀ s, i (g ^ n s) * ∏ t, v t ^ ((d t : ℤ) - es s t) ∈ BallFamilies.cubeChartOfGenerator i baseChart g v N := by
    intro s
    rw [map_pow, hn, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Subalgebra.prod_mem _ fun t _ => ?_
    generalize (d t : ℤ) - es s t = z
    rcases le_total 0 z with hz | hz
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hz
      have h0 : (-(m : ℤ)).toNat = 0 := by omega
      rw [h0, mul_zero, pow_zero, one_mul, zpow_natCast]; exact pow_mem (hvC t) m
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, z = -(m : ℤ) := ⟨(-z).toNat, by omega⟩
      rw [neg_neg, Int.toNat_natCast, zpow_neg, zpow_natCast, pow_mul, ← div_eq_mul_inv, ← div_pow]
      exact pow_mem (huC t) m
  have hvsplit : ∀ s, ∏ t, v t ^ d t = (∏ t, v t ^ ((d t : ℤ) - es s t)) * ∏ t, v t ^ es s t := by
    intro s
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [← zpow_add₀ (hv0 t), sub_add_cancel, zpow_natCast]
  have hτC : ∀ s ∈ S, i (τ s) * ∏ t, v t ^ d t = (i (g ^ n s) * ∏ t, v t ^ ((d t : ℤ) - es s t)) * s := by
    intro s hs
    have hs' := hse s hs
    calc i (τ s) * ∏ t, v t ^ d t
        = (i (g ^ n s) * ∏ t, v t ^ ((d t : ℤ) - es s t)) * (i (fs s) * ∏ t, v t ^ es s t) := by
          rw [hτ, map_mul, hvsplit s]; ring
      _ = (i (g ^ n s) * ∏ t, v t ^ ((d t : ℤ) - es s t)) * s := by rw [← hs']
  have hτA0 : ∀ s ∈ S, τ s ∈ baseChart := by
    intro s hs
    rw [L.base.mem_local]; intro R1 hR1
    have h1 := mul_inv_pow_mem_of_mul_prod_mem_cubeChartOfGenerator L hWeightedBoundProperties hc hA.gmem hA.g0 ⟨baseChart, hA.chart, hR1⟩ (le_of_mem_spec L hR1) (f := τ s)
      (e := fun t => (d t : ℤ)) (by simp only [zpow_natCast]; rw [hτC s hs]; exact mul_mem (hmon s) (hSC hs))
    have h0 : ∑ t, N t * (-((d t : ℕ) : ℤ)).toNat = 0 :=
      Finset.sum_eq_zero fun t _ => by rw [Int.toNat_of_nonpos (by omega), mul_zero]
    rw [h0, pow_zero, inv_one, mul_one] at h1; exact h1
  obtain ⟨D, hDdef⟩ : ∃ D : (Fin B.j → ℤ) → Submodule vk.integer B.K, ∀ u, D u = Submodule.span vk.integer
      {y | ∃ s ∈ S, ∃ c ∈ BallFamilies.cubeChartOfGenerator i baseChart g v N, c ∈ B.F.G.pc (u - Wf (ls s) (es s)) ∧ y = c * s} := ⟨_, fun _ => rfl⟩
  have hDpc : ∀ u x, x ∈ D u → x ∈ B.F.G.pc u := by
    intro u x hx
    have h1 : D u ≤ (B.F.G.pc u).restrictScalars vk.integer := by
      rw [hDdef]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨s, hs, c, -, hc', rfl⟩
      have h2 := B.F.G.mul _ _ c s hc' (hsW s hs)
      rw [sub_add_cancel] at h2
      exact h2
    exact h1 hx
  have hspanD : ∀ x, x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (BallFamilies.cubeChartOfGenerator i baseChart g v N) S → x ∈ ⨆ u, D u := by
    intro x hx
    obtain ⟨c, hcS, rfl⟩ := Submodule.mem_span_set.1 (show x ∈ Submodule.span (BallFamilies.cubeChartOfGenerator i baseChart g v N) S from hx)
    rw [Finsupp.sum]
    refine Submodule.sum_mem _ fun s hs => ?_
    obtain ⟨F, cc, hcc, e⟩ := L.grad.decomp hCi (c s).2
    show (c s) • s ∈ _
    rw [Subalgebra.smul_def, e, smul_eq_mul, Finset.sum_mul]
    refine Submodule.sum_mem _ fun l _ => Submodule.mem_iSup_of_mem (l + Wf (ls s) (es s)) ?_
    rw [hDdef]
    exact Submodule.subset_span ⟨s, hcS (Finset.mem_coe.2 hs), cc l, (hcc l).2,
      by rw [add_sub_cancel_right]; exact (hcc l).1, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : A.K →ₗ[vk.integer] B.K, ∀ a, φ a = i a * ∏ t, v t ^ d t :=
    ⟨(LinearMap.mulRight vk.integer (∏ t, v t ^ d t)).comp (i.restrictScalars vk.integer).toLinearMap, fun _ => rfl⟩
  have hkey : ∀ l0, D (Wf l0 fun t => (d t : ℤ)) ≤
      ((Submodule.span baseChart (τ '' S)).restrictScalars vk.integer).map φ := by
    intro l0
    rw [hDdef]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨s, hs, c, hcC, hcw, rfl⟩
    rw [hWsub] at hcw
    have hcq : c ∈ BallFamilies.cubeGradedPiece i A.F.G v (l0 - ls s) ((fun t => (d t : ℤ)) - es s) := by rw [← hq']; exact hcw
    obtain ⟨β', -, hcβ⟩ := hcq
    have hcβ' : c = i β' * ∏ t, v t ^ ((d t : ℤ) - es s t) := hcβ
    subst hcβ'
    have hβ : β' * (g ^ n s)⁻¹ ∈ baseChart := by
      rw [L.base.mem_local]; intro R1 hR1
      rw [hn]
      exact mul_inv_pow_mem_of_mul_prod_mem_cubeChartOfGenerator L hWeightedBoundProperties hc hA.gmem hA.g0 ⟨baseChart, hA.chart, hR1⟩ (le_of_mem_spec L hR1) hcC
    refine Submodule.mem_map.2 ⟨(β' * (g ^ n s)⁻¹) * τ s, ?_, ?_⟩
    · exact Submodule.smul_mem (Submodule.span baseChart (τ '' S)) (⟨_, hβ⟩ : baseChart) (Submodule.subset_span ⟨s, hs, rfl⟩)
    · have hgn : g ^ n s ≠ 0 := pow_ne_zero _ hA.g0
      have e1 : β' * (g ^ n s)⁻¹ * τ s = β' * fs s := by rw [hτ]; field_simp
      have hs' := hse s hs
      calc φ (β' * (g ^ n s)⁻¹ * τ s)
          = (i β' * ∏ t, v t ^ ((d t : ℤ) - es s t)) * (i (fs s) * ∏ t, v t ^ es s t) := by
            rw [hφ, e1, map_mul, hvsplit s]; ring
        _ = (i β' * ∏ t, v t ^ ((d t : ℤ) - es s t)) * s := by rw [← hs']
  have hSJT : ∀ f ∈ SJ, f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span baseChart (τ '' S) := by
    intro f hf
    obtain ⟨l0, hl0⟩ := hSJhom f hf
    have hx1 : i f * ∏ t, v t ^ d t ∈ B.F.G.pc (Wf l0 fun t => (d t : ℤ)) := by
      have h1 := hσ' l0 (fun t => (d t : ℤ)) f hl0
      simpa only [zpow_natCast] using h1
    have hx2 : i f * ∏ t, v t ^ d t ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (BallFamilies.cubeChartOfGenerator i baseChart g v N) S := by
      rw [L.base.span_local]; intro Q hQ
      obtain ⟨-, R, hR, hd⟩ := hCpts Q (hCsub hQ) (hCge Q hQ)
      rw [← hSgen Q hQ]
      have hfR : f ∈ componentIdeal A B i v Φ d R := by rw [hSJgen R hR]; exact mem_span_of_mem hf
      exact hfR.2 Q (hCsub hQ) hd.1
    obtain ⟨a, ha, hax⟩ := Submodule.mem_map.1 (hkey l0 (mem_of_mem_component_of_mem_iSup B.F.G D hDpc hx1 (hspanD _ hx2)))
    have hvd0 : ∏ t, v t ^ d t ≠ 0 := Finset.prod_ne_zero_iff.2 fun t _ => pow_ne_zero _ (hv0 t)
    rw [hφ] at hax
    have haf : a = f := i.toRingHom.injective (mul_right_cancel₀ hvd0 hax)
    rw [← haf]; exact ha
  refine ⟨τ '' S, hSfin.image τ, ⟨?_, fun R hR => ?_⟩, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩; exact hτA0 s hs
  · have hA0R := le_of_mem_spec L hR
    rw [hSJgen R hR]
    apply Set.Subset.antisymm
    · exact span_subset_span_of_subset fun f hf => span_subset_span_of_le hA0R (hSJT f hf)
    · refine span_subset_span_of_subset ?_
      rintro _ ⟨s, hs, rfl⟩
      rw [← hSJgen R hR]
      refine ⟨hA0R (hτA0 s hs), fun R'' hR'' hle => ?_⟩
      have hspec := (hCpts R'' hR'' ((Subalgebra.map_mono hA0R).trans hle)).1
      rw [hSgen R'' hspec, hτC s hs]
      exact mul_mem_span (le_of_mem_spec L hspec (hmon s)) (mem_span_of_mem hs)
  · rintro _ ⟨s, hs, rfl⟩; rw [hτ]; exact isHomogeneous_mul (isHomogeneous_pow hA.hom _) ⟨_, hfs s hs⟩
  · obtain ⟨s, hs⟩ := hSne
    refine ⟨τ s, ⟨s, hs, rfl⟩, ?_⟩
    rw [hτ]; refine mul_ne_zero (pow_ne_zero _ hA.g0) ?_
    intro h0; apply hS0 s hs; rw [hse s hs, h0, map_zero, zero_mul]

theorem componentIdeal_isStableIdeal (L : AlgebraicLemmas vk) (FC : FamilyLemmas vk) (hCubeChartsOverPrincipal : BallFamilies.CubeChartsOverPrincipalChart vk) (hc : IsCube A B i v N) {Φ : IdealSheaf vk B.K}
    (hΦi : IsCoherentIdealSheaf B.variety Φ) (hΦv : B.F.G.IsHomogeneousIdeal B.variety Φ)
    (hΦs : ∀ R'' ∈ B.variety, ∀ p', BallFamilies.IsMember B.c R'' p' → BallFamilies.MapsCoeffsInto p'.τ (Φ R'')) (d : ι → ℕ)
    (hcos : ∃ K : ℕ, ∀ R ∈ A.variety, ∀ p ∈ A.F.π R, ∀ R'' ∈ B.variety, R.map (i.restrictScalars vk.integer) ≤ R'' → i (p ^ K) * ∏ t, v t ^ d t ∈ Φ R'') :
    A.IsStableIdeal (componentIdeal A B i v Φ d) := by
  have hgen : ∀ R ∈ A.variety, ∃ baseChart S, ∃ g, IsInvariantPrincipalChart A baseChart g ∧ R ∈ spec baseChart ∧ S.Finite ∧ CommutativeAlgebra.IsGeneratedOn baseChart (componentIdeal A B i v Φ d) S ∧
      (∀ f ∈ S, CommutativeAlgebra.IsHomogeneous A.F.G f) ∧ ∃ f ∈ S, f ≠ 0 := by
    intro R hR
    obtain ⟨baseChart, g, hA, hRA⟩ := exists_isInvariantPrincipalChart_mem_spec L A hR
    obtain ⟨S, hSf, hS, hSh, hSn⟩ := exists_finite_generators_componentIdeal L hCubeChartsOverPrincipal hc hΦi hΦv d hcos hA
    exact ⟨baseChart, S, g, hA, hRA, hSf, hS, hSh, hSn⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · apply L.idls.loc
    intro R hR
    obtain ⟨baseChart, S, g, hA, hRA, hSf, hS, -, hSn⟩ := hgen R hR
    exact ⟨baseChart, S, hA.chart, hRA, hSf, hS, hSn⟩
  · apply L.idls.inv_loc
    intro R hR
    obtain ⟨baseChart, S, g, hA, hRA, -, hS, hSh, -⟩ := hgen R hR
    exact ⟨baseChart, S, hA.chart, hA.inv, hRA, hS, hSh⟩
  · intro R hR
    obtain ⟨K0, hK0⟩ := hcos
    rw [L.idls.pull_self A.F.var A.F.idl hR]
    intro p hp
    have hpR : p ∈ R := isCoherentIdealSheaf_apply_subset L A.F.var A.F.idl hR hp
    exact ⟨hpR, K0, mem_span_of_mem ⟨R.pow_mem hpR _, fun R'' hR'' hle => hK0 R hR p hp R'' hR'' hle⟩⟩
  · intro m hm R hR p hp f hf α
    apply L.icl.span.2.2.1
    apply mem_span_of_mem
    have hkeep := (FC.chainProperties.mapsCoeffsInto_of_isMember A.c A.F.var A.F.inv hR (Or.inr ⟨m, hm, hp⟩)).1
    refine ⟨hkeep f hf.1 α, fun R'' hR'' hle => ?_⟩
    obtain ⟨m', hm', hrel⟩ := exists_mem_of_forall₂_of_mem_left hc.lifts hm
    have hl := isLocalSubalgebra_of_mem L B.F.var hR''
    have hS := isLocalSubalgebra_comap i hl
    have hRS : R ≤ R''.comap (i.restrictScalars vk.integer) := fun x hx => hle ⟨x, hx, rfl⟩
    have hpS : p ∈ m.presentationsAt (R''.comap (i.restrictScalars vk.integer)) := by
      obtain ⟨idx, rfl, R₀, hR₀, hdom⟩ := hp
      obtain ⟨R3, ⟨hCentreMem, hd3⟩, -⟩ := L.base.centre hS ((le_of_mem_spec L hR₀).trans (hdom.1.trans hRS))
      exact ⟨idx, rfl, R3, hCentreMem, hd3⟩
    obtain ⟨p', hp', hind⟩ := (hrel R'' hR'').2 p hpS
    obtain ⟨β, hβ⟩ := exists_coeff_expansion_mul_prod_pow hind f d α
    have := hΦs R'' hR'' p' (Or.inr ⟨m', hm', hp'⟩) _ (hf.2 R'' hR'' hle) β
    rwa [hβ] at this
end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.StableIdealHomogeneousComponents

import Mathlib
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.SharpPresentation
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.TaylorUniqueness
universe u

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorHom

open Filter Topology

variable {F : Type u} [NormedField F] [IsUltrametricDist F]

noncomputable def monomialValue {e : ℕ} (σ : Fin e → F) (n : Fin e →₀ ℕ) : F := ∏ b, σ b ^ n b

lemma monomialValue_add {e : ℕ} (σ : Fin e → F) (i j : Fin e →₀ ℕ) : monomialValue σ (i + j) = monomialValue σ i * monomialValue σ j := by
  simp [monomialValue, pow_add, Finset.prod_mul_distrib]

lemma monomialValue_zero {e : ℕ} (σ : Fin e → F) : monomialValue σ 0 = 1 := by simp [monomialValue]

lemma monomialValue_single {e : ℕ} (σ : Fin e → F) (b : Fin e) : monomialValue σ (Finsupp.single b 1) = σ b := by
  unfold monomialValue
  rw [Finset.prod_eq_single b]
  · simp
  · intro c _ hc; simp [Ne.symm hc]
  · simp

lemma norm_monomialValue_le {e : ℕ} (σ : Fin e → F) (r : ℝ) (hr : ∀ b, ‖σ b‖ ≤ r)
    (n : Fin e →₀ ℕ) : ‖monomialValue σ n‖ ≤ r ^ (∑ b, n b) := by
  unfold monomialValue
  rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun b _ => by positivity) fun b _ => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hr b) _

lemma tendsto_sum_degree_cofinite_atTop (e : ℕ) : Tendsto (fun n : Fin e →₀ ℕ => ∑ b, n b) cofinite atTop := by
  rw [tendsto_atTop]
  intro N
  rw [Filter.eventually_cofinite]
  refine (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun _ : Fin e => N)).subset ?_
  intro n hn
  simp only [Set.mem_ofPred_eq, not_le] at hn
  simp only [Set.mem_Iic]
  intro b
  have hb : (Finsupp.equivFunOnFinite.symm fun _ : Fin e => N) b = N := by simp
  rw [hb]
  exact le_trans (Finset.single_le_sum (f := fun b => n b) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ b)) hn.le

lemma norm_tsum_le_of_forall_le {ι : Type*} (h : ι → F) (r : ℝ) (hr : 0 ≤ r) (hb : ∀ i, ‖h i‖ ≤ r) :
    ‖∑' i, h i‖ ≤ r := by
  by_cases hs : Summable h
  · have ht := (continuous_norm.tendsto _).comp hs.hasSum
    refine le_of_tendsto' ht fun s => ?_
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr fun i _ => hb i
  · rw [tsum_eq_zero_of_not_summable hs, norm_zero]; exact hr

variable {k : Type u} [Field k] {p e : ℕ}

noncomputable def taylorTerm (t : TaylorDatum k p e) (π : k →+* F) (σ : Fin e → F) (c : k) (n : Fin e →₀ ℕ) : F :=
  π (t.T c n) * monomialValue σ n

lemma norm_taylorTerm_le (t : TaylorDatum k p e) (π : k →+* F) (σ : Fin e → F) (hπ : ∀ c, ‖π c‖ ≤ 1)
    (r : ℝ) (hr : ∀ b, ‖σ b‖ ≤ r) (c : k) (n : Fin e →₀ ℕ) :
    ‖taylorTerm t π σ c n‖ ≤ r ^ (∑ b, n b) := by
  unfold taylorTerm
  rw [norm_mul]
  calc ‖π (t.T c n)‖ * ‖monomialValue σ n‖ ≤ 1 * r ^ (∑ b, n b) :=
        mul_le_mul (hπ _) (norm_monomialValue_le σ r hr n) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

lemma summable_taylorTerm [CompleteSpace F] (t : TaylorDatum k p e) (π : k →+* F) (σ : Fin e → F)
    (hπ : ∀ c, ‖π c‖ ≤ 1) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (hr : ∀ b, ‖σ b‖ ≤ r) (c : k) :
    Summable (taylorTerm t π σ c) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  have h1 : Tendsto (fun n : Fin e →₀ ℕ => r ^ (∑ b, n b)) cofinite (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp (tendsto_sum_degree_cofinite_atTop e)
  exact squeeze_zero_norm (norm_taylorTerm_le t π σ hπ r hr c) h1

lemma taylorMap_add (t : TaylorDatum k p e) (c d : k) (n : Fin e →₀ ℕ) : t.T (c + d) n = t.T c n + t.T d n := by
  rw [map_add]; rfl

lemma taylorMap_mul (t : TaylorDatum k p e) (c d : k) (n : Fin e →₀ ℕ) :
    t.T (c * d) n = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, t.T c q.1 * t.T d q.2 := by
  rw [map_mul]; exact MvPowerSeries.coeff_mul _ _ _

lemma taylorMap_one (t : TaylorDatum k p e) (n : Fin e →₀ ℕ) : t.T 1 n = if n = 0 then 1 else 0 := by
  rw [map_one]; exact MvPowerSeries.coeff_one _

lemma taylorMap_zero (t : TaylorDatum k p e) (n : Fin e →₀ ℕ) : t.T 0 n = 0 := by
  rw [map_zero]; rfl

local instance (priority := 10) instNonarchimedeanRing : NonarchimedeanRing F where
  toIsTopologicalRing := inferInstance
  is_nonarchimedean := NonarchimedeanAddGroup.is_nonarchimedean

section
variable [CompleteSpace F] (t : TaylorDatum k p e) (π : k →+* F) (σ : Fin e → F) (hπ : ∀ c, ‖π c‖ ≤ 1)
  (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (hr : ∀ b, ‖σ b‖ ≤ r)

noncomputable def taylorHom : k →+* F where
  toFun c := ∑' n, taylorTerm t π σ c n
  map_one' := by
    rw [tsum_eq_single 0]
    · simp [taylorTerm, taylorMap_one, monomialValue_zero]
    · intro n hn; simp [taylorTerm, taylorMap_one, hn]
  map_mul' c d := by
    have hS := fun c => summable_taylorTerm t π σ hπ r hr0 hr1 hr c
    rw [(hS c).tsum_mul_tsum_eq_tsum_sum_antidiagonal (hS d) ((hS c).mul_of_nonarchimedean (hS d))]
    congr 1; ext n
    simp only [taylorTerm, taylorMap_mul, map_sum, map_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    rw [← hq, monomialValue_add]; ring
  map_zero' := by simp [taylorTerm, taylorMap_zero]
  map_add' c d := by
    have hS := fun c => summable_taylorTerm t π σ hπ r hr0 hr1 hr c
    rw [← (hS c).tsum_add (hS d)]; congr 1; ext n; simp [taylorTerm, taylorMap_add, add_mul]

lemma taylorHom_apply (c : k) : taylorHom t π σ hπ r hr0 hr1 hr c = ∑' n, taylorTerm t π σ c n := rfl

lemma taylorHom_pBasis (b : Fin e) : taylorHom t π σ hπ r hr0 hr1 hr (t.s b) = π (t.s b) + σ b := by
  rw [taylorHom_apply, tsum_eq_sum (s := {0, Finsupp.single b 1})]
  · rw [Finset.sum_pair (Finsupp.single_ne_zero.mpr one_ne_zero).symm]
    simp [taylorTerm, t.var, monomialValue_zero, monomialValue_single]
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [taylorTerm, t.var, hn.1, hn.2]

lemma norm_taylorHom_sub_le (c : k) : ‖taylorHom t π σ hπ r hr0 hr1 hr c - π c‖ ≤ r := by
  classical
  rw [taylorHom_apply, (summable_taylorTerm t π σ hπ r hr0 hr1 hr c).tsum_eq_add_tsum_ite 0]
  have h0 : taylorTerm t π σ c 0 = π c := by simp [taylorTerm, t.const, monomialValue_zero]
  rw [h0, add_sub_cancel_left]
  refine norm_tsum_le_of_forall_le _ r hr0 fun n => ?_
  split_ifs with hn
  · simpa using hr0
  · refine (norm_taylorTerm_le t π σ hπ r hr c n).trans ?_
    have : 1 ≤ ∑ b, n b := by
      by_contra h
      push Not at h
      apply hn
      ext b
      have := Finset.single_le_sum (f := fun b => n b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
    calc r ^ (∑ b, n b) ≤ r ^ 1 := pow_le_pow_of_le_one hr0 hr1.le this
      _ = r := pow_one r

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorHom

open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorHom in
theorem Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.twistExistsUnique {k : Type u} [Field k] {p e : ℕ} [Fact p.Prime] [CharP k p] (t : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorDatum k p e)
    (F : Type u) [NormedField F] [IsUltrametricDist F] [CompleteSpace F] : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TwistExistsUnique t F := by
  intro π σ hπ hσ
  set s : NNReal := Finset.univ.sup fun b => ‖σ b‖₊ with hs
  have hs1 : s < 1 := by
    rw [hs, Finset.sup_lt_iff (by norm_num)]
    intro b _
    have := hσ b
    rw [← coe_nnnorm] at this
    exact_mod_cast this
  have hr : ∀ b, ‖σ b‖ ≤ (s : ℝ) := fun b => by
    rw [← coe_nnnorm]
    exact_mod_cast Finset.le_sup (f := fun b => ‖σ b‖₊) (Finset.mem_univ b)
  have hr0 : (0 : ℝ) ≤ s := s.2
  have hr1 : (s : ℝ) < 1 := by exact_mod_cast hs1
  have bound : ∀ (χ : k →+* F) (θ : ℝ), θ < 1 → (∀ c, ‖χ c - π c‖ ≤ θ) → ∀ c, ‖χ c‖ ≤ 1 := by
    intro χ θ hθ h c
    have : χ c = (χ c - π c) + π c := by ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((h c).trans hθ.le) (hπ c))
  refine ⟨taylorHom t π σ hπ s hr0 hr1 hr, ⟨fun b => taylorHom_pBasis t π σ hπ s hr0 hr1 hr b, s, hr1,
    norm_taylorHom_sub_le t π σ hπ s hr0 hr1 hr⟩, ?_⟩
  rintro χ' ⟨h1, θ, hθ, hθc⟩
  have : CharP F p := charP_of_injective_ringHom π.injective p
  refine TaylorUniqueness.eq_of_eq_on_pBasis_of_norm_sub_le_decidableEq p t.s t.pb (taylorHom t π σ hπ s hr0 hr1 hr) χ'
    (bound _ _ hr1 (norm_taylorHom_sub_le t π σ hπ s hr0 hr1 hr)) (bound _ _ hθ hθc)
    (fun b => by rw [h1, taylorHom_pBasis]) (max θ s) (max_lt hθ hr1) fun c => ?_
  have : χ' c - taylorHom t π σ hπ s hr0 hr1 hr c = (χ' c - π c) + -(taylorHom t π σ hπ s hr0 hr1 hr c - π c) := by
    ring
  rw [this]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (hθc c) ?_)
  rw [norm_neg]
  exact norm_taylorHom_sub_le t π σ hπ s hr0 hr1 hr c

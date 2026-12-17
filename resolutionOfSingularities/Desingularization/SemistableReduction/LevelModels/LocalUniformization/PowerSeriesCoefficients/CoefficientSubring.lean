import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.VanishingBelowDegree
open MvPowerSeries Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.VanishesBelowDegree

section
variable {K : Type*} [Field K]

def coeffSubring (R : Subring K) (σ : Type*) : Subring (MvPowerSeries σ K) where
  carrier := {F | ∀ d, coeff d F ∈ R}
  mul_mem' := fun {F G} hF hG d => by
    classical
    rw [coeff_mul]; exact R.sum_mem fun p _ => R.mul_mem (hF _) (hG _)
  one_mem' := fun d => by
    classical
    rw [coeff_one]; split_ifs
    · exact R.one_mem
    · exact R.zero_mem
  add_mem' := fun hF hG d => by rw [map_add]; exact R.add_mem (hF d) (hG d)
  zero_mem' := fun d => by rw [map_zero]; exact R.zero_mem
  neg_mem' := fun hF d => by rw [map_neg]; exact R.neg_mem (hF d)

theorem finsuppProd_pow_mem_coeffSubring (R : Subring K) {σ τ : Type*} (a : τ → MvPowerSeries σ K) (ha : ∀ s, a s ∈ coeffSubring R σ)
    (e : τ →₀ ℕ) : (e.prod fun s n => a s ^ n) ∈ coeffSubring R σ :=
  Subring.prod_mem _ fun s _ => Subring.pow_mem _ (ha s) _

theorem X_mem_coeffSubring (R : Subring K) {σ : Type*} (i : σ) : (X i : MvPowerSeries σ K) ∈ coeffSubring R σ := by
  classical
  intro d; rw [coeff_X]; split_ifs
  · exact R.one_mem
  · exact R.zero_mem

theorem subst_mem_coeffSubring (R : Subring K) {σ τ : Type*} {a : σ → MvPowerSeries τ K} (ha : HasSubst a)
    (haR : ∀ i, a i ∈ coeffSubring R τ) {F : MvPowerSeries σ K} (hF : F ∈ coeffSubring R σ) : subst a F ∈ coeffSubring R τ := by
  intro d
  rw [coeff_subst ha, finsum_eq_sum _ (coeff_subst_finite ha F d)]
  exact R.sum_mem fun e _ => by rw [smul_eq_mul]; exact R.mul_mem (hF e) (finsuppProd_pow_mem_coeffSubring R a haR e d)

theorem exists_subst_eq_X_of_vanishesBelowDegree_two_sub_X {σ : Type*} [Finite σ] (R : Subring K) (h : σ → MvPowerSeries σ K)
    (hh : ∀ i, VanishesBelowDegree 2 (h i - X i)) (hR : ∀ i, h i ∈ coeffSubring R σ) :
    ∃ e : σ → MvPowerSeries σ K, (∀ i, e i ∈ coeffSubring R σ) ∧ (∀ i, constantCoeff (e i) = 0) ∧
      ∀ i, subst e (h i) = X i := by
  classical
  have h1 : ∀ i, constantCoeff (h i) = 0 := fun i =>
    constantCoeff_eq_zero_of_vanishesBelowDegree_one (by simpa using vanishesBelowDegree_add (vanishesBelowDegree_mono (hh i) (by omega)) (vanishesBelowDegree_one_X (K := K) i))
  have hs : HasSubst h := hasSubst_of_constantCoeff_zero h1
  set w : (σ →₀ ℕ) → (σ →₀ ℕ) → K := fun d e => coeff d (e.prod fun s n => h s ^ n) with hw
  have hfin : ∀ d, (Function.support (w d)).Finite := by
    intro d
    have := coeff_subst_finite hs ((fun _ => (1 : K)) : MvPowerSeries σ K) d
    have heq : (fun e : σ →₀ ℕ => coeff e ((fun _ => (1 : K)) : MvPowerSeries σ K) •
        coeff d (e.prod fun s n => h s ^ n)) = w d := by
      funext e; show (1 : K) • _ = _; rw [one_smul]
    rw [heq] at this; exact this
  have hww : ∀ d e, d.degree ≤ e.degree → w d e = if d = e then 1 else 0 := fun d e hd => coeff_finsuppProd_pow_of_degree_le h hh e d hd
  let t : (σ →₀ ℕ) → Finset (σ →₀ ℕ) := fun d => (hfin d).toFinset.erase d
  let φ : (σ →₀ ℕ) → (σ →₀ ℕ) → K →+ K := fun d e => AddMonoidHom.mulRight (w d e)
  have hg : ∀ d, ∀ e ∈ t d, e.degree < d.degree := by
    intro d e he
    rw [Finset.mem_erase, Set.Finite.mem_toFinset, Function.mem_support] at he
    by_contra hc
    apply he.2
    rcases lt_or_eq_of_le (not_lt.1 hc) with hlt | heq
    · exact vanishesBelowDegree_finsuppProd_pow h h1 e d hlt
    · rw [hww d e heq.le, if_neg (Ne.symm he.1)]
  let T : MvPowerSeries σ K →+ MvPowerSeries σ K := (substAlgHom (R := K) hs).toLinearMap.toAddMonoidHom
  have hTapp : ∀ x, T x = subst h x := fun x => congrFun (coe_substAlgHom hs) x
  have hT : ∀ F d, coeff d (T F) = coeff d F + ∑ e ∈ t d, φ d e (coeff e F) := by
    intro F d
    rw [hTapp, coeff_subst hs]
    have hsub : Function.support (fun e => coeff e F • w d e) ⊆ ((hfin d).toFinset : Set _) := by
      intro e he
      rw [Function.mem_support] at he
      rw [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
      intro h0; apply he; rw [h0, smul_zero]
    rw [finsum_eq_sum_of_support_subset _ hsub]
    have hdmem : d ∈ (hfin d).toFinset := by
      rw [Set.Finite.mem_toFinset, Function.mem_support, hww d d le_rfl, if_pos rfl]; exact one_ne_zero
    rw [← Finset.add_sum_erase _ _ hdmem]
    simp only [φ, AddMonoidHom.mulRight_apply, smul_eq_mul]
    rw [hww d d le_rfl, if_pos rfl, mul_one]
  have hbij := triangularMap_bijective t (fun _ e => e) φ hg T hT
  have hcoef := coeff_triangularMap_mem_iff t (fun _ e => e) φ hg T hT R.toAddSubgroup
    (fun d e _ x hx => R.mul_mem hx (finsuppProd_pow_mem_coeffSubring R h hR e d))
  choose e he using fun i => hbij.2 (X i)
  have heR : ∀ i, e i ∈ coeffSubring R σ := fun i =>
    (hcoef (e i)).1 (by rw [he i]; exact X_mem_coeffSubring R i)
  have ht0 : t 0 = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
    have := hg 0 x hx; simp at this
  have he0 : ∀ i, constantCoeff (e i) = 0 := by
    intro i
    have := hT (e i) 0
    rw [he i, ht0, Finset.sum_empty, add_zero] at this
    rw [← coeff_zero_eq_constantCoeff_apply, ← this]; simp
  have hse : HasSubst e := hasSubst_of_constantCoeff_zero he0
  refine ⟨e, heR, he0, fun i => hbij.1 ?_⟩
  rw [hTapp, hTapp, subst_comp_subst_apply hse hs, subst_X hs]
  have : (fun s => subst h (e s)) = X := funext fun s => by rw [← hTapp]; exact he s
  rw [this, subst_self]; rfl
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.VanishesBelowDegree

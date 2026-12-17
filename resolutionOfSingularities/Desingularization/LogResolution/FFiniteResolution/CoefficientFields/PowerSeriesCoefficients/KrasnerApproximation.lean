import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.KrasnerApproximationOfUnstableDiscs
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.KrasnerLemma
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.StableDiscs
import Desingularization.LogResolution.RootApproximation.ValuationDisplacement
import Desingularization.LogResolution.AbhyankarInequality.MonicRootApproximation
open scoped NNReal IntermediateField
open Polynomial IntermediateField

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
namespace StableDiscs
open Desingularization.LogResolution.GoodCharts.GaloisDisplacement Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.Henselization.HenselLemma

variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem exists_monic_coeff_mem_eval_eq_zero_near [IsAlgClosed Ω] {k : Type u} [Field k] [Algebra k Ω] (l E : IntermediateField k Ω)
    (hden : ∀ x ∈ E, ∀ ε : ℝ≥0, 0 < ε → ∃ b ∈ l, w (x - b) < ε) (c : Ω)
    (hcint : IsIntegral E c) (r : ℝ≥0) (hr : 0 < r) :
    ∃ f₁ : Polynomial Ω, f₁.Monic ∧ f₁.natDegree = (minpoly E c).natDegree ∧ (∀ i, f₁.coeff i ∈ l) ∧
      ∃ c', f₁.eval c' = 0 ∧ w (c - c') < r := by
  classical
  set f := (minpoly E c).map (algebraMap E Ω) with hf
  set n := (minpoly E c).natDegree with hn
  have hfn : f.natDegree = n := natDegree_map _
  have hfm : f.Monic := (minpoly.monic hcint).map _
  have hfc : f.eval c = 0 := by rw [hf, eval_map, ← aeval_def, minpoly.aeval]
  set M := max 1 (w c) ^ n with hMdef
  have hM : 0 < M := pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _
  set η := r ^ n / M with hηdef
  have hη : 0 < η := div_pos (pow_pos hr _) hM
  have hex : ∀ i : ℕ, ∃ b, b ∈ l ∧ w (f.coeff i - b) < η := fun i => by
    obtain ⟨b, hb, h⟩ := hden (f.coeff i) (by rw [hf, coeff_map]; exact SetLike.coe_mem _) η hη
    exact ⟨b, hb, h⟩
  choose b hbl hbw using hex
  set f₁ : Polynomial Ω := X ^ n + ∑ i : Fin n, C (b i) * X ^ (i : ℕ) with hf₁
  have hdeg : degree (∑ i : Fin n, C (b i) * X ^ (i : ℕ)) < n := degree_sum_fin_lt _
  have hm : f₁.Monic := monic_X_pow_add hdeg
  have hnd : f₁.natDegree = n := by
    rw [hf₁, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  have hcoef : ∀ i, f₁.coeff i ∈ l := by
    intro i
    rw [hf₁, coeff_add, coeff_X_pow, finsetSum_coeff]
    refine add_mem (by split_ifs <;> simp) (sum_mem fun j _ => ?_)
    rw [coeff_C_mul_X_pow]
    split_ifs
    · exact hbl _
    · exact zero_mem _
  have h1 : eval c (X ^ n + ∑ i ∈ Finset.range n, C (f.coeff i) * X ^ i) = 0 := by
    rw [← hfn, ← hfm.as_sum]; exact hfc
  have heval : f₁.eval c = ∑ i : Fin n, (b i - f.coeff i) * c ^ (i : ℕ) := by
    simp only [hf₁, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C] at h1 ⊢
    rw [Finset.sum_range (fun i => f.coeff i * c ^ i)] at h1
    simp only [sub_mul, Finset.sum_sub_distrib]
    linear_combination h1
  have hlt : w (f₁.eval c) < r ^ n := by
    rw [heval]
    refine w.map_sum_lt (pow_pos hr n).ne' fun i _ => ?_
    rw [map_mul, map_pow, Valuation.map_sub_swap]
    have hp : w c ^ (i : ℕ) ≤ M :=
      (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) i.2.le)
    calc w (f.coeff i - b i) * w c ^ (i : ℕ) ≤ w (f.coeff i - b i) * M := by gcongr
      _ < η * M := mul_lt_mul_of_pos_right (hbw i) hM
      _ = r ^ n := div_mul_cancel₀ _ hM.ne'
  have : ∃ c' ∈ f₁.roots, w (c - c') < r := by
    by_contra hno
    push Not at hno
    have := pow_card_le_valuation_eval_prod_X_sub_C c r f₁.roots hno
    rw [prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm IsAlgClosed.card_roots_eq_natDegree,
      IsAlgClosed.card_roots_eq_natDegree, hnd] at this
    exact absurd hlt (not_lt.2 this)
  obtain ⟨c', hc', hcw⟩ := this
  exact ⟨f₁, hm, hnd, hcoef, c', ((mem_roots hm.ne_zero).1 hc').eq_zero, hcw⟩

theorem exists_near_sup_adjoin_eq_minpoly_coeff_mem [IsAlgClosed Ω] {k : Type u} [Field k] [Algebra k Ω] (l E : IntermediateField k Ω)
    (hIsoE : HasIsometricConjugates w E) (hlE : ∀ x ∈ l, x ∈ E)
    (hden : ∀ x ∈ E, ∀ ε : ℝ≥0, 0 < ε → ∃ b ∈ l, w (x - b) < ε) (c : Ω) (ε : ℝ≥0)
    (hsep : IsSeparable E c) (hε : 0 < ε) :
    ∃ c' : Ω, w (c' - c) < ε ∧ E ⊔ k⟮c'⟯ = E ⊔ k⟮c⟯ ∧
      ∀ i, ((minpoly E c').map (algebraMap E Ω)).coeff i ∈ l := by
  classical
  have hcint : IsIntegral E c := hsep.isIntegral
  set f := (minpoly E c).map (algebraMap E Ω) with hf
  have hf0 : f ≠ 0 := ((minpoly.monic hcint).map _).ne_zero
  set S := f.roots.toFinset.erase c with hS
  obtain ⟨r, hr0, hrε, hr⟩ := exists_pos_le_forall_le S (fun a => w (c - a))
    (fun a ha => pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2
      (sub_ne_zero.2 (Finset.ne_of_mem_erase ha).symm))) ε hε
  obtain ⟨f₁, hm, hnd, hcoef, c', hc'0, hcw⟩ := exists_monic_coeff_mem_eval_eq_zero_near (w := w) l E hden c hcint r hr0
  have hcoefE : ∀ i, f₁.coeff i ∈ E := fun i => hlE _ (hcoef i)
  have hc'E : IsIntegral E c' := isIntegral_of_monic E f₁ hcoefE hm hc'0
  have hsupc' : E ⊔ k⟮c'⟯ = restrictScalars k E⟮c'⟯ :=
    (restrictScalars_adjoin_eq_sup (K := E) (S := ({c'} : Set Ω))).symm
  have hsupc : E ⊔ k⟮c⟯ = restrictScalars k E⟮c⟯ :=
    (restrictScalars_adjoin_eq_sup (K := E) (S := ({c} : Set Ω))).symm
  have hIsoL : HasIsometricConjugates w (E ⊔ k⟮c'⟯) := Desingularization.LogResolution.Henselization.IsometricConjugates.hasIsometricConjugates_of_isIntegral hIsoE le_sup_left fun a ha => by
    rw [hsupc', mem_restrictScalars] at ha
    have := adjoin.finiteDimensional hc'E
    exact (isIntegral_iff (x := (⟨a, ha⟩ : E⟮c'⟯))).1 (IsIntegral.of_finite E _)
  have hcL : c ∈ E ⊔ k⟮c'⟯ := Desingularization.LogResolution.Henselization.HenselLemma.krasnerLemma (w := w) E (E ⊔ k⟮c'⟯) c c' le_sup_left hIsoL hsep
    ((le_sup_right : k⟮c'⟯ ≤ E ⊔ k⟮c'⟯) (mem_adjoin_simple_self k c')) (fun a' ha' hne => by
      have hmem : a' ∈ S := Finset.mem_erase.2 ⟨hne, Multiset.mem_toFinset.2
        ((mem_roots hf0).2 (by rw [IsRoot, hf, eval_map, ← aeval_def]; exact ha'))⟩
      exact hcw.trans_le (hr a' hmem))
  rw [hsupc', mem_restrictScalars] at hcL
  have hAB : E⟮c⟯ ≤ E⟮c'⟯ := adjoin_simple_le_iff.2 hcL
  have hME : (minpoly E c').map (algebraMap E Ω) ∣ f₁ := minpoly_map_dvd E f₁ hcoefE hc'0
  have hdeg' : (minpoly E c').natDegree ≤ (minpoly E c).natDegree := by
    rw [← hnd, ← natDegree_map (f := algebraMap E Ω)]; exact natDegree_le_of_dvd hME hm.ne_zero
  have := adjoin.finiteDimensional hc'E
  have heq : E⟮c⟯ = E⟮c'⟯ :=
    eq_of_le_of_finrank_le hAB (by rw [adjoin.finrank hc'E, adjoin.finrank hcint]; exact hdeg')
  have hn' : (minpoly E c').natDegree = (minpoly E c).natDegree := by
    rw [← adjoin.finrank hc'E, ← adjoin.finrank hcint, heq]
  have hMEm : ((minpoly E c').map (algebraMap E Ω)).Monic := (minpoly.monic hc'E).map _
  have hf₁eq : f₁ = (minpoly E c').map (algebraMap E Ω) :=
    eq_of_monic_of_dvd_of_natDegree_le hMEm hm hME (le_of_eq (by rw [natDegree_map, hn', hnd]))
  refine ⟨c', by rw [Valuation.map_sub_swap]; exact hcw.trans_le hrε, by rw [hsupc', hsupc, heq], fun i => ?_⟩
  rw [← hf₁eq]; exact hcoef i

theorem isIntegral_aeval_of_isIntegral {k : Type u} [Field k] [Algebra k Ω] {x : Ω} (hx : IsIntegral k x) (g : k[X]) :
    IsIntegral k (aeval x g) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n c => rw [aeval_monomial]; exact isIntegral_algebraMap.mul (hx.pow n)

theorem eval_prod_X_sub_C_le_pow_card (c : Ω) (s : ℝ≥0) (m : Multiset Ω) (h : ∀ a ∈ m, w (c - a) ≤ s) :
    w (((m.map fun a => X - C a).prod).eval c) ≤ s ^ Multiset.card m := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, eval_mul, map_mul, Multiset.card_cons, pow_succ']
    simp only [eval_sub, eval_X, eval_C]
    exact mul_le_mul' (h a (Multiset.mem_cons_self _ _)) (ih fun b hb => h b (Multiset.mem_cons_of_mem hb))

theorem pow_card_lt_eval_prod_X_sub_C (z : Ω) (s : ℝ≥0) (m : Multiset Ω) (hm : m ≠ 0) (h : ∀ y ∈ m, s < w (z - y)) :
    s ^ Multiset.card m < w (((m.map fun y => X - C y).prod).eval z) := by
  induction m using Multiset.induction_on with
  | empty => exact absurd rfl hm
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, eval_mul, map_mul, Multiset.card_cons, pow_succ']
    have ha : s < w (z - a) := h a (Multiset.mem_cons_self _ _)
    simp only [eval_sub, eval_X, eval_C]
    by_cases hm0 : m = 0
    · subst hm0
      simp only [Multiset.map_zero, Multiset.prod_zero, eval_one, map_one, Multiset.card_zero, pow_zero, mul_one]
      exact ha
    · exact mul_lt_mul'' ha (ih hm0 fun y hy => h y (Multiset.mem_cons_of_mem hy)) zero_le zero_le

theorem sub_le_of_aeval_minpoly_eq_zero [IsAlgClosed Ω] {k : Type u} [Field k] [Algebra k Ω] (K : IntermediateField k Ω)
    (hK : HasIsometricConjugates w K) {τ τ₁ z U : Ω} {s : ℝ≥0} (hτ : IsIntegral K τ)
    (hroots : ∀ y, aeval y (minpoly K τ) = 0 → w (y - U) ≤ s)
    (hτ₁ : IsIntegral K τ₁) (hτ₁s : w (τ₁ - U) ≤ s)
    (hz : aeval z (minpoly K τ₁) = 0) : w (z - U) ≤ s := by
  classical
  set h := minpoly K τ with hh
  set Hp := h.map (algebraMap K Ω) with hHp
  have hm : Hp.Monic := (minpoly.monic hτ).map _
  have hsplit : (Hp.roots.map fun a => X - C a).prod = Hp :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm IsAlgClosed.card_roots_eq_natDegree
  have hev : ∀ x, aeval x h = Hp.eval x := fun x => by rw [hHp, eval_map, aeval_def]
  have hiso : w (aeval z h) = w (aeval τ₁ h) := by
    apply hK _ _ (isIntegral_aeval_of_isIntegral hτ₁ h)
    have hd : minpoly K τ₁ ∣ (minpoly K (aeval τ₁ h)).comp h := by
      apply minpoly.dvd; rw [aeval_comp]; exact minpoly.aeval _ _
    obtain ⟨S, hS⟩ := hd
    have := congrArg (aeval z) hS
    rw [aeval_comp, map_mul, hz, zero_mul] at this
    exact this
  have hroot' : ∀ y ∈ Hp.roots, w (y - U) ≤ s := by
    intro y hy
    apply hroots
    rw [hev]; exact ((mem_roots hm.ne_zero).1 hy).eq_zero
  have hroot_mem : ∀ y ∈ Hp.roots, w (τ₁ - y) ≤ s := by
    intro y hy
    rw [show τ₁ - y = (τ₁ - U) + (U - y) by ring]
    exact le_trans (w.map_add _ _) (max_le hτ₁s (by rw [w.map_sub_swap]; exact hroot' y hy))
  have hup : w (Hp.eval z) ≤ s ^ Multiset.card Hp.roots := by
    calc w (Hp.eval z) = w (aeval τ₁ h) := by rw [← hev z, hiso]
      _ = w (Hp.eval τ₁) := by rw [hev]
      _ = w (((Hp.roots.map fun a => X - C a).prod).eval τ₁) := by rw [hsplit]
      _ ≤ _ := eval_prod_X_sub_C_le_pow_card τ₁ s _ hroot_mem
  have hne : Hp.roots ≠ 0 := by
    intro h0
    have hc : Multiset.card Hp.roots = Hp.natDegree := IsAlgClosed.card_roots_eq_natDegree
    rw [h0, Multiset.card_zero, hHp, natDegree_map] at hc
    exact (minpoly.natDegree_pos hτ).ne' hc.symm
  by_contra hlt
  push Not at hlt
  have hall : ∀ y ∈ Hp.roots, s < w (z - y) := by
    intro y hy
    by_contra hle
    push Not at hle
    have h2 : w (z - U) ≤ s := by
      rw [show z - U = (z - y) + (y - U) by ring]
      exact le_trans (w.map_add _ _) (max_le hle (hroot' y hy))
    exact absurd h2 (not_le.2 hlt)
  have := pow_card_lt_eval_prod_X_sub_C z s _ hne hall
  rw [hsplit] at this
  exact absurd hup (not_le.2 this)

theorem exists_lt_forall_root_sub_le {K : Type u} [Field K] [Algebra K Ω] (Q : K[X]) (hQ : Q ≠ 0) (U : Ω) (ρ : ℝ≥0) (hρ : 0 < ρ)
    (h : ∀ y, aeval y Q = 0 → w (y - U) < ρ) :
    ∃ s₁ : ℝ≥0, s₁ < ρ ∧ ∀ y, aeval y Q = 0 → w (y - U) ≤ s₁ := by
  classical
  have hQ' : Q.map (algebraMap K Ω) ≠ 0 := Polynomial.map_ne_zero hQ
  refine ⟨((Q.map (algebraMap K Ω)).roots.toFinset).sup (fun y => w (y - U)), ?_, ?_⟩
  · exact (Finset.sup_lt_iff (by simpa using hρ)).2 fun y hy => h y (by
      have := (mem_roots hQ').1 (Multiset.mem_toFinset.1 hy)
      rwa [IsRoot, eval_map, ← aeval_def] at this)
  · intro y hy
    exact Finset.le_sup (f := fun y => w (y - U)) (Multiset.mem_toFinset.2
      ((mem_roots hQ').2 (by rw [IsRoot, eval_map, ← aeval_def]; exact hy)))

theorem hasIsometricConjugates_closureSubfield [IsAlgClosed Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p] {κ : Subfield Ω} (l : IntermediateField κ Ω) :
    HasIsometricConjugates w (Subfield.toIntermediateField (closureSubfield w (l : Set Ω))
      (fun x => TaylorShiftSummability.mem_closureSubfield_of_mem (w := w) (S := (l : Set Ω)) (l.algebraMap_mem x)) : IntermediateField κ Ω) := by
  set F : IntermediateField κ Ω := Subfield.toIntermediateField (closureSubfield w (l : Set Ω))
      (fun x => TaylorShiftSummability.mem_closureSubfield_of_mem (w := w) (S := (l : Set Ω)) (l.algebraMap_mem x)) with hFdef
  haveI : CharP κ p := (RingHom.charP_iff (algebraMap κ Ω) (algebraMap κ Ω).injective p).2 inferInstance
  have hFh : Desingularization.henselization w F = (F : Set Ω) := by
    ext a; constructor
    · rintro ⟨-, hlim⟩
      apply Subfield.subset_closure
      intro ε hε
      obtain ⟨b, hb, hab⟩ := hlim ε hε
      obtain ⟨g, hg, hbg⟩ := StrassmannPreparation.exists_mem_sub_lt_of_mem_closureSubfield w l hb ε hε
      refine ⟨g, hg, ?_⟩
      have e : a - g = (a - b) + (b - g) := by ring
      rw [e]; exact w.map_add_lt hab hbg
    · intro ha
      exact ⟨isSeparable_algebraMap (⟨a, ha⟩ : F), fun ε hε => ⟨a, ha, by simpa using hε⟩⟩
  exact Desingularization.LogResolution.Henselization.IsometricConjugates.hasIsometricConjugates_of_henselization_eq w F p hFh

theorem stableDiscsNear_of_pow_sub_lt [IsAlgClosed Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p] {κ : Subfield Ω} (l' : IntermediateField κ Ω)
    {U τ a : Ω} {j : ℕ} {ρ : ℝ≥0}
    (hτ : IsIntegral (closureSubfield w (l' : Set Ω)) τ) (hUτ : w (U - τ) < ρ) (ha : a ∈ closureSubfield w (l' : Set Ω))
    (hUa : w (U ^ p ^ j - a) < ρ ^ p ^ j) :
    StableDiscsNear w (closureSubfield w (l' : Set Ω)) U ρ := by
  classical
  let K : IntermediateField κ Ω := Subfield.toIntermediateField (closureSubfield w (l' : Set Ω))
      (fun x => TaylorShiftSummability.mem_closureSubfield_of_mem (w := w) (S := (l' : Set Ω)) (l'.algebraMap_mem x))
  have hK : HasIsometricConjugates w K := hasIsometricConjugates_closureSubfield (p := p) l'
  have hτK : IsIntegral K τ := hτ
  have haK : a ∈ K := ha
  have hρ : 0 < ρ := lt_of_le_of_lt zero_le hUτ
  have hroots : ∀ τs, aeval τs (minpoly K τ) = 0 → w (τs - U) < ρ := by
    intro τs hτs
    have hz : aeval (τs ^ p ^ j) (minpoly K (τ ^ p ^ j)) = 0 := by
      have hd : minpoly K τ ∣ expand K (p ^ j) (minpoly K (τ ^ p ^ j)) := by
        apply minpoly.dvd
        rw [expand_aeval]; exact minpoly.aeval _ _
      obtain ⟨S, hS⟩ := hd
      have := congrArg (aeval τs) hS
      rw [expand_aeval, map_mul, hτs, zero_mul] at this
      exact this
    have hsh := Desingularization.LogResolution.Henselization.HenselLemma.valuation_sub_eq_of_aeval_minpoly_eq_zero hK (hτK.pow _) haK hz
    have h1 : w (τ ^ p ^ j - a) < ρ ^ p ^ j :=
      valuation_sub_lt_of_lt_of_lt w (g := U ^ p ^ j) (by rw [valuation_pow_char_pow_sub w p, pow_char_pow_lt_pow_char_pow_iff p, w.map_sub_swap]; exact hUτ) hUa
    have h2 : w (τs ^ p ^ j - U ^ p ^ j) < ρ ^ p ^ j :=
      valuation_sub_lt_of_lt_of_lt w (g := a) (by rw [hsh]; exact h1) (by rw [w.map_sub_swap]; exact hUa)
    rwa [valuation_pow_char_pow_sub w p, pow_char_pow_lt_pow_char_pow_iff p] at h2
  obtain ⟨s₁, hs₁, hs₁r⟩ := exists_lt_forall_root_sub_le (minpoly K τ) (minpoly.ne_zero hτK) U ρ hρ hroots
  refine ⟨s₁, hs₁, fun s hs _ => ⟨⟨τ, hτ, (hs₁r τ (minpoly.aeval K τ)).trans hs⟩, ?_⟩⟩
  intro τ₁ hτ₁ hτ₁s τ₁' hτ₁'
  exact sub_le_of_aeval_minpoly_eq_zero K hK hτK (fun y hy => (hs₁r y hy).trans hs) hτ₁ hτ₁s hτ₁'

end StableDiscs

variable (p : ℕ) [Fact p.Prime]

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.StableDiscs Desingularization.LogResolution.GoodCharts.GaloisDisplacement Desingularization.LogResolution.LocalMonomialization in
theorem existsKrasnerApproximationOfUnstableDiscs : ExistsKrasnerApproximationOfUnstableDiscs.{u} p := by
  intro Ω _ _ _ w hc κ l U hffin htriv hvff hthick hUtr hU1 hτex hns
  classical
  obtain ⟨τ, hτ, hUτ⟩ := hτex
  set ρ := infDist w U (l : Set Ω) with hρdef
  have hρ : 0 < ρ := lt_of_le_of_lt zero_le hUτ
  have hlF : ∀ x ∈ l, x ∈ closureSubfield w (l : Set Ω) := fun x hx => TaylorShiftSummability.mem_closureSubfield_of_mem (w := w) (S := (l : Set Ω)) hx
  set F : IntermediateField κ Ω := Subfield.toIntermediateField (closureSubfield w (l : Set Ω))
      (fun x => TaylorShiftSummability.mem_closureSubfield_of_mem (w := w) (S := (l : Set Ω)) (l.algebraMap_mem x)) with hFdef
  have hG : HasIsometricConjugates w F := hasIsometricConjugates_closureSubfield (p := p) l
  have hdF : infDist w U (F : Set Ω) = ρ := StrassmannPreparation.infDist_closureSubfield w l U
  have hτF : IsIntegral F τ := hτ
  haveI : CharP F p := (RingHom.charP_iff (algebraMap F Ω) (algebraMap F Ω).injective p).2 inferInstance
  obtain ⟨e, hse⟩ := exists_isSeparable_pow_char_pow p hτF
  set r := p ^ e with hr
  set ts := τ ^ r with hts
  let M := adjoinMinpolyRootSet F ts
  haveI : FiniteDimensional F M := finiteDimensional_adjoinMinpolyRootSet F ts
  haveI : IsGalois F M := isGalois_adjoinMinpolyRootSet_of_isSeparable F ts hse
  let t : M := ⟨ts, self_mem_adjoinMinpolyRootSet F ts hse⟩
  have hρr : 0 < ρ ^ r := pow_pos hρ r
  let H := subgroupDisplacementLt w hG t (ρ ^ r) hρr
  let E' := invariantsIntermediateField F M H
  have hEE' : F ≤ E' := le_invariantsIntermediateField H
  have hG' : HasIsometricConjugates w E' :=
    Desingularization.LogResolution.Henselization.IsometricConjugates.hasIsometricConjugates_of_isIntegral hG hEE' (fun a ha => isIntegral_coe (⟨a, mem_of_mem_invariantsIntermediateField ha⟩ : M))
  have hτE' : IsIntegral E' τ := isIntegral_of_le hEE' hτF
  have hconj : ∀ τs, aeval τs (minpoly E' τ) = 0 → w (U - τs) < ρ := by
    intro τs hτs
    have hz : aeval (τs ^ r) (minpoly E' (t : Ω)) = 0 := by
      have hd : minpoly E' τ ∣ expand E' r (minpoly E' ts) := by
        apply minpoly.dvd
        rw [expand_aeval]; exact minpoly.aeval _ _
      obtain ⟨S, hS⟩ := hd
      have := congrArg (aeval τs) hS
      rw [expand_aeval, map_mul, hτs, zero_mul] at this
      exact this
    obtain ⟨σ, hσH, hσ⟩ := exists_mem_apply_eq_of_root_minpoly_invariants H t (τs ^ r) hz
    have h2 : w (τs ^ r - τ ^ r) < ρ ^ r := by
      have := (mem_subgroupDisplacementLt_iff w).1 hσH
      rw [hσ] at this; exact this
    rw [hr, valuation_pow_char_pow_sub w p, pow_char_pow_lt_pow_char_pow_iff p] at h2
    exact valuation_sub_lt_of_lt_of_lt w hUτ (by rw [w.map_sub_swap]; exact h2)
  have hex : ∃ j : ℕ, ∃ b ∈ E', w (U ^ p ^ j - b) < ρ ^ p ^ j := by
    by_cases hlt : infDist w U (E' : Set Ω) < ρ
    · obtain ⟨c, hcl⟩ := exists_lt_of_ciInf_lt hlt
      exact ⟨0, c, c.2, by simpa using hcl⟩
    · have hle : infDist w U (E' : Set Ω) ≤ ρ := by
        rw [← hdF]
        exact le_ciInf fun c => ciInf_le' (fun c : (E' : Set Ω) => w (U - c)) ⟨c, hEE' c.2⟩
      have hd' : infDist w U (E' : Set Ω) = ρ := le_antisymm hle (not_lt.1 hlt)
      obtain ⟨s₁, hs₁, hs₁r⟩ := exists_lt_forall_root_sub_le (minpoly E' τ) (minpoly.ne_zero hτE') U ρ hρ
        (fun y hy => by rw [w.map_sub_swap]; exact hconj y hy)
      obtain ⟨b, hb, hbl⟩ := RootProximity.exists_pow_sub_lt_infDist_pow_of_roots_near p Ω w E'.toSubfield U s₁ (by rw [← hd'] at hρ; exact hρ)
        (by rw [← hd'] at hs₁; exact hs₁) τ hτE' hs₁r
      exact ⟨_, b, hb, by rw [← hd']; exact hbl⟩
  set j := Nat.find hex with hj
  obtain ⟨a0, ha0, hUa0⟩ := Nat.find_spec hex
  set q := p ^ j with hq
  have ha0M : a0 ∈ M := mem_of_mem_invariantsIntermediateField ha0
  have hsep0 : IsSeparable F a0 := isSeparable_coe (⟨a0, ha0M⟩ : M)
  have hden : ∀ x ∈ F, ∀ ε : ℝ≥0, 0 < ε → ∃ b ∈ l, w (x - b) < ε :=
    fun x hx => StrassmannPreparation.exists_mem_sub_lt_of_mem_closureSubfield w l hx
  have hlF' : ∀ x ∈ l, x ∈ F := fun x hx => hlF x hx
  obtain ⟨a, hwa, hEa, hcoefa⟩ := exists_near_sup_adjoin_eq_minpoly_coeff_mem l F hG hlF' hden a0 (ρ ^ q) hsep0 (pow_pos hρ q)
  have haE' : a ∈ E' := by
    have : a ∈ F ⊔ κ⟮a0⟯ := hEa ▸ (le_sup_right : κ⟮a⟯ ≤ F ⊔ κ⟮a⟯) (mem_adjoin_simple_self κ a)
    exact (sup_le hEE' (adjoin_simple_le_iff.2 ha0)) this
  have hUa : w (U ^ q - a) < ρ ^ q := valuation_sub_lt_of_lt_of_lt w hUa0 (by rw [w.map_sub_swap]; exact hwa)
  have hfar : ∀ a', aeval a' (minpoly F a) = 0 → a' ≠ a → ρ ^ q ≤ w (a' - a) := by
    intro a' ha' hne
    by_contra hlt
    replace hlt := not_le.1 hlt
    let am : M := ⟨a, mem_of_mem_invariantsIntermediateField haE'⟩
    obtain ⟨σ, hσ⟩ := exists_algEquiv_apply_eq_of_root_minpoly am a' ha'
    have hσH : σ ∈ H := by
      rw [mem_subgroupDisplacementLt_iff]
      have hτa : w (τ ^ q - a) < ρ ^ q := valuation_sub_lt_of_lt_of_lt w (g := U ^ q)
        (by rw [hq, valuation_pow_char_pow_sub w p, pow_char_pow_lt_pow_char_pow_iff p, w.map_sub_swap]; exact hUτ) hUa
      have hX : w ((t : Ω) ^ q - a ^ r) < (ρ ^ q) ^ r := by
        have e1 : (t : Ω) ^ q = (τ ^ q) ^ r := by
          show (τ ^ r) ^ q = _
          rw [← pow_mul, ← pow_mul, mul_comm]
        rw [e1, hr, valuation_pow_char_pow_sub w p, pow_char_pow_lt_pow_char_pow_iff p]; exact hτa
      have hσX : w (((σ t : M) : Ω) ^ q - a' ^ r) < (ρ ^ q) ^ r := by
        have h3 := valuation_algEquiv_apply_coe_eq w hG σ (t ^ q - am ^ r)
        have e2 : ((σ (t ^ q - am ^ r) : M) : Ω) = ((σ t : M) : Ω) ^ q - a' ^ r := by
          rw [map_sub, map_pow, map_pow]; push_cast; rw [hσ]
        have e3 : ((t ^ q - am ^ r : M) : Ω) = (t : Ω) ^ q - a ^ r := by push_cast; rfl
        rw [e2, e3] at h3
        rw [h3]; exact hX
      have haa : w (a' ^ r - a ^ r) < (ρ ^ q) ^ r := by
        rw [hr, valuation_pow_char_pow_sub w p, pow_char_pow_lt_pow_char_pow_iff p]; exact hlt
      have hsum : w (((σ t : M) : Ω) ^ q - (t : Ω) ^ q) < (ρ ^ q) ^ r := by
        have e4 : ((σ t : M) : Ω) ^ q - (t : Ω) ^ q =
            (((σ t : M) : Ω) ^ q - a' ^ r) + ((a' ^ r - a ^ r) + (a ^ r - (t : Ω) ^ q)) := by ring
        rw [e4]
        exact w.map_add_lt hσX (w.map_add_lt haa (by rw [w.map_sub_swap]; exact hX))
      have e5 : (ρ ^ q) ^ r = (ρ ^ r) ^ p ^ j := by rw [← pow_mul, ← pow_mul, mul_comm]
      rw [e5, hq, valuation_pow_char_pow_sub w p, pow_char_pow_lt_pow_char_pow_iff p] at hsum
      exact hsum
    have hfix : σ am = am := by
      obtain ⟨x, hx, hxa⟩ := mem_invariantsIntermediateField_iff.1 haE'
      have : x = am := Subtype.ext hxa
      rw [← this]; exact hx σ hσH
    apply hne
    rw [← hσ, hfix]
  have hsepa : IsSeparable F a := isSeparable_coe (⟨a, mem_of_mem_invariantsIntermediateField haE'⟩ : M)
  have hder : (derivative ((minpoly F a).map (algebraMap F Ω))).eval a ≠ 0 := by
    rw [derivative_map, eval_map, ← aeval_def]
    exact hsepa.aeval_derivative_ne_zero (minpoly.aeval F a)
  have hroot : ∀ z, ((minpoly F a).map (algebraMap F Ω)).eval z = 0 → aeval z (minpoly F a) = 0 := by
    intro z hz; rw [aeval_def, eval₂_eq_eval_map]; exact hz
  rcases Nat.eq_zero_or_pos j with hj0 | hj1
  · left
    have hq1 : q = 1 := by rw [hq, hj0, pow_zero]
    have hUa' : w (U - a) < ρ := by rw [hq1, pow_one, pow_one] at hUa; exact hUa
    refine ⟨a, hcoefa, hder, ?_, hUa'⟩
    intro z hz hza
    calc w (U - a) < ρ := hUa'
      _ = ρ ^ q := by rw [hq1, pow_one]
      _ ≤ w (z - a) := hfar z (hroot z hz) hza
      _ = w (a - z) := w.map_sub_swap _ _
  · right
    set la := IntermediateField.adjoin κ ((l : Set Ω) ∪ {a}) with hla
    have hlla : ∀ x ∈ l, x ∈ la := fun x hx => subset_adjoin κ _ (Or.inl hx)
    have hala : a ∈ la := subset_adjoin κ _ (Or.inr rfl)
    have hlaE' : la ≤ E' := by
      rw [hla, adjoin_le_iff]
      rintro x (hx | hx)
      · exact hEE' (hlF' x hx)
      · rw [Set.mem_singleton_iff.1 hx]; exact haE'
    have haF : a ∉ closureSubfield w (l : Set Ω) := fun haF => hns (stableDiscsNear_of_pow_sub_lt (p := p) l hτ hUτ haF hUa)
    have hτla : IsIntegral (closureSubfield w (la : Set Ω)) τ := by
      let Ka : IntermediateField κ Ω := Subfield.toIntermediateField (closureSubfield w (la : Set Ω))
        (fun x => TaylorShiftSummability.mem_closureSubfield_of_mem (w := w) (S := (la : Set Ω)) (la.algebraMap_mem x))
      have : IsIntegral Ka τ := Desingularization.LogResolution.Henselization.HenselLemma.isIntegral_of_monic Ka ((minpoly F τ).map (algebraMap F Ω))
        (fun i => by
          rw [coeff_map]
          exact TaylorShiftSummability.closureSubfield_mono (w := w) (fun x hx => hlla x hx) ((minpoly F τ).coeff i).2)
        ((minpoly.monic hτF).map _) (by rw [eval_map, ← aeval_def, minpoly.aeval])
      exact this
    refine ⟨j, a, hj1, fun hal => haF (hlF a hal), hUa, hcoefa, hder, fun z hz hza => ?_, ?_, ?_,
      stableDiscsNear_of_pow_sub_lt (p := p) la hτla hUτ (TaylorShiftSummability.mem_closureSubfield_of_mem (w := w) hala) hUa⟩
    · rw [w.map_sub_swap]; exact hfar z (hroot z hz) hza
    · apply le_antisymm
      · exact le_ciInf fun c => ciInf_le' (fun c : (la : Set Ω) => w (U - c)) ⟨c, hlla c c.2⟩
      · apply le_ciInf
        intro c
        by_contra hlt
        push Not at hlt
        exact Nat.find_min hex hj1 ⟨c, hlaE' c.2, by simpa using hlt⟩
    · intro j' hj' _ b hb
      by_contra hlt
      push Not at hlt
      exact Nat.find_min hex hj' ⟨b, hlaE' hb, hlt⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

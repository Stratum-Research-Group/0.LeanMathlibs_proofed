import Desingularization.LogResolution.ThickLocalUniformization.ThickPBasisRing
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.CompletionExtension
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HenselClosureProperties
open scoped NNReal
open MvPolynomial Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization
namespace AdmissibleGaussIdeals

section
variable {p : ℕ} [hp : Fact p.Prime] {K : Type u} [Field K] [CharP K p] {v : Valuation K ℝ≥0} {R : Subring K} {D : ℕ}
  {t : Fin D → K}

theorem exists_pos_mul_valuation_pow_le_sum_pMonomial (h : IsThickPBasisRing p v R t) : ∃ c : ℝ≥0, 0 < c ∧ ∀ (a : (Fin D → Fin p) → K) I,
    c * v (a I) ^ p ≤ v (∑ J, pMonomial p t J * a J ^ p) := by
  classical
  let E := Fintype.equivFin (Fin D → Fin p)
  have hind : IsPIndependent p fun i => pMonomial p t (E.symm i) := by
    intro a ha i
    obtain ⟨b, -, hb⟩ := h.pb 0
    have h0 := hb (fun _ => 0) (by simp [hp.out.ne_zero])
    have h1 := hb (fun I => a (E I)) (by
      rw [← ha]
      exact (Fintype.sum_equiv E _ _ fun I => by simp [pMonomial]).symm)
    have := congrFun (h1.trans h0.symm) (E.symm i)
    simpa using this
  obtain ⟨c, hc, hb⟩ := h.thick _ _ hind
  refine ⟨c, hc, fun a I => ?_⟩
  have := hb (fun i => a (E.symm i)) (E I)
  rw [Equiv.symm_apply_apply] at this
  rwa [Fintype.sum_equiv E.symm (fun i => pMonomial p t (E.symm i) * a (E.symm i) ^ p)
    (fun J => pMonomial p t J * a J ^ p) fun _ => rfl] at this

theorem exists_pos_forall_valuation_lt_mem_pow (h : IsThickPBasisRing p v R t) (m : Ideal R) (hm : ∀ r, r ∈ m ↔ v (r : K) < 1) (N : ℕ) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ a : R, v (a : K) < ε → a ∈ m ^ N := by
  classical
  obtain ⟨c, hc, hb⟩ := exists_pos_mul_valuation_pow_le_sum_pMonomial h
  suffices H : ∀ n, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ a : R, v (a : K) < ε → a ∈ m ^ (n + 1) by
    obtain ⟨ε, h1, h2⟩ := H N
    exact ⟨ε, h1, fun a ha => Ideal.pow_le_pow_right (Nat.le_succ N) (h2 a ha)⟩
  intro n
  induction n with
  | zero => exact ⟨1, one_pos, fun a ha => by simpa using (hm a).2 ha⟩
  | succ n ih =>
    obtain ⟨ε, hε, ih⟩ := ih
    refine ⟨c * ε ^ p, mul_pos hc (pow_pos hε _), fun a ha => ?_⟩
    obtain ⟨b, hbR, hab⟩ := h.span a a.2
    have hbm : ∀ I, (⟨b I, hbR I⟩ : R) ∈ m ^ (n + 1) := fun I => by
      apply ih
      have h1 := hb b I
      rw [← hab] at h1
      have h2 : v (b I) ^ p < ε ^ p := lt_of_mul_lt_mul_left (h1.trans_lt ha) hc.le
      exact lt_of_pow_lt_pow_left₀ p hε.le h2
    have e : a = ∑ I, (∏ i, (⟨t i, h.mem i⟩ : R) ^ (I i : ℕ)) * (⟨b I, hbR I⟩ : R) ^ p := by
      apply Subtype.ext
      rw [hab]
      simp [pMonomial]
    rw [e]
    refine Ideal.sum_mem _ fun I _ => Ideal.mul_mem_left _ _ ?_
    have h3 := Ideal.pow_mem_pow (hbm I) p
    rw [← pow_mul] at h3
    refine Ideal.pow_le_pow_right ?_ h3
    have := hp.out.two_le
    nlinarith
end

theorem injective_of_isCompletionExtension {A F : Type u} [CommRing A] [NormedField F] [IsUltrametricDist F] (I : Ideal A) (hfg : I.FG) (π : A →+* F)
    (π' : AdicCompletion I A →+* F) (h : IsCompletionExtension I π π')
    (H : ∀ (s : ℕ → A) (θ : ℝ), 0 ≤ θ → θ < 1 → (∀ n, ‖π (s n)‖ ≤ θ ^ n) → (∀ N n, N ≤ n → s N - s n ∈ I ^ N) →
      ∀ N, s N ∈ I ^ N) : Function.Injective π' := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective I A x
  obtain ⟨θ, h0, h1, hb⟩ := ExtensionToCompletion.exists_norm_le_pow_of_mem_pow _ (hfg.map _) π' h.2
  have hs := H (fun n => s n) θ h0 h1 (fun n => by
    have := hb n _ (ExtensionToCompletion.mk_sub_algebraMap_mem_map_pow I hfg s n)
    rw [map_sub, hx, zero_sub, norm_neg] at this
    rw [← h.1]
    exact this) (fun N n hn => by
    have := s.property hn
    rw [SModEq.sub_mem] at this
    simpa using this)
  apply AdicCompletion.ext
  intro n
  have h2 : (AdicCompletion.mk I A s).val n = Submodule.Quotient.mk (s n) := rfl
  rw [h2, AdicCompletion.val_zero_apply, Submodule.Quotient.mk_eq_zero]
  simpa using hs n

theorem maximalIdealMvPolynomial_eq_map_C {K : Type u} [Field K] (v : Valuation K ℝ≥0) (R : Subring K) (e : ℕ) (m : Ideal R)
    (hm : ∀ r, r ∈ m ↔ v (r : K) < 1) : Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e = m.map C := by
  unfold Desingularization.HenselianFunctions.maximalIdealMvPolynomial Ideal.map
  congr 1
  ext q
  constructor
  · rintro ⟨r, hr, rfl⟩; exact ⟨r, (hm r).2 hr, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨r, (hm r).1 hr, rfl⟩

def valuationLtOneIdeal {K : Type u} [Field K] (v : Valuation K ℝ≥0) (R : Subring K) (hR : R ≤ v.integer) : Ideal R where
  carrier := {r | v (r : K) < 1}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_setOf_eq, Subring.coe_add] at *
    exact (v.map_add _ _).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' := fun c x hx => by
    simp only [Set.mem_setOf_eq, smul_eq_mul, Subring.coe_mul, map_mul] at *
    exact (mul_le_of_le_one_left' (hR c.2)).trans_lt hx

theorem valuation_lt_of_norm_lt {K F : Type u} [Field K] [NormedField F] {v : Valuation K ℝ≥0} (P : K →+* F) (hP : ∀ f, ‖P f‖₊ = v f)
    (a : K) (ε : ℝ≥0) (h : ‖P a‖ < ε) : v a < ε := by
  rw [← hP]; exact_mod_cast h

end AdmissibleGaussIdeals
open Desingularization.LogResolution.ThickLocalUniformization.AdmissibleGaussIdeals

theorem completionExtensionInjective : CompletionExtensionInjective.{u} := by
  intro p _ K F _ _ _ _ v R D t h P hP
  haveI := h.noeth
  refine ⟨fun m hm π' hπ' => ?_, fun e s r hr hG π' hπ' => ?_⟩
  · refine injective_of_isCompletionExtension m (IsNoetherian.noetherian m) _ π' hπ' fun x θ h0 h1 hb hc N => ?_
    obtain ⟨ε, hε, hch⟩ := exists_pos_forall_valuation_lt_mem_pow h m hm N
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε by exact_mod_cast hε) h1
    have h2 : x (max N n) ∈ m ^ N := hch _ (valuation_lt_of_norm_lt P hP _ _ ((hb _).trans_lt
      ((pow_le_pow_of_le_one h0 h1.le (le_max_right N n)).trans_lt hn)))
    simpa using (m ^ N).add_mem (hc N _ (le_max_left N n)) h2
  · let m := valuationLtOneIdeal v R h.le
    have hm : ∀ r, r ∈ m ↔ v (r : K) < 1 := fun _ => Iff.rfl
    refine injective_of_isCompletionExtension _ (IsNoetherian.noetherian _) _ π' hπ' fun x θ h0 h1 hb hc N => ?_
    rw [maximalIdealMvPolynomial_eq_map_C v R e m hm] at hc ⊢
    rw [← Ideal.map_pow, mem_map_C_iff]
    intro d
    obtain ⟨ε, hε, hch⟩ := exists_pos_forall_valuation_lt_mem_pow h m hm N
    have hrd : 0 < ∏ i, r i ^ d i := Finset.prod_pos fun i _ => pow_pos (hr i) _
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (mul_pos (show (0 : ℝ) < ε by exact_mod_cast hε) hrd) h1
    have h2 : (x (max N n)).coeff d ∈ m ^ N := hch _ (valuation_lt_of_norm_lt P hP _ _ (lt_of_mul_lt_mul_right
      (((hG _ d).trans (hb _)).trans_lt ((pow_le_pow_of_le_one h0 h1.le (le_max_right N n)).trans_lt hn)) hrd.le))
    have h3 := hc N _ (le_max_left N n)
    rw [← Ideal.map_pow, mem_map_C_iff] at h3
    have h4 := (m ^ N).add_mem (h3 d) h2
    simpa using h4

namespace AdmissibleGaussIdeals
variable {K F : Type u} [Field K] [NormedField F] [IsUltrametricDist F] {v : Valuation K ℝ≥0} {R : Subring K}

theorem isAdmissible_comp_subtype (hR : R ≤ v.integer) (P : K →+* F) (hP : ∀ f, ‖P f‖₊ = v f) (m : Ideal R) (hm : ∀ r, r ∈ m ↔ v (r : K) < 1) :
    IsAdmissible m (P.comp R.subtype) := by
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · have : ‖P a‖₊ ≤ 1 := by rw [hP]; exact hR a.2
    exact_mod_cast this
  · have : ‖P a‖₊ < 1 := by rw [hP]; exact (hm a).1 ha
    exact_mod_cast this

theorem isAdmissible_evalPoint_map_C {A : Type u} [CommRing A] (m : Ideal A) (Q : A →+* F) (hQ : IsAdmissible m Q) {e : ℕ} (s : Fin e → F)
    (hs : ∀ i, ‖s i‖ ≤ 1) : IsAdmissible (m.map (C : A →+* MvPolynomial (Fin e) A)) (Desingularization.HenselianFunctions.evalPoint Q s) := by
  have h1 : ∀ q, ‖Desingularization.HenselianFunctions.evalPoint Q s q‖ ≤ 1 := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simpa [Desingularization.HenselianFunctions.evalPoint] using hQ.1 a
    | add a b ha hb => rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
    | mul_X a i ha =>
      rw [map_mul, norm_mul]
      exact mul_le_one₀ ha (norm_nonneg _) (by simpa [Desingularization.HenselianFunctions.evalPoint] using hs i)
  refine ⟨h1, fun q hq => ?_⟩
  refine Submodule.span_induction (p := fun q _ => ‖Desingularization.HenselianFunctions.evalPoint Q s q‖ < 1) ?_ ?_ ?_ ?_ hq
  · rintro _ ⟨a, ha, rfl⟩; simpa [Desingularization.HenselianFunctions.evalPoint] using hQ.2 a ha
  · simp
  · intro a b _ _ ha hb
    rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
  · intro a b _ hb
    rw [smul_eq_mul, map_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h1 a)).trans_lt hb

omit [IsUltrametricDist F] in
theorem isGaussWithRadii_mul_of_isGaussPoint (hR : R ≤ v.integer) (P : K →+* F) {e : ℕ} (s₀ : Fin e → F) (ν : K) (hν : v ν ≤ 1)
    (hG : Desingularization.HenselianFunctions.IsGaussPoint (P.comp v.integer.subtype) s₀) :
    IsGaussWithRadii (P.comp R.subtype) (fun i => P ν * s₀ i) fun _ => ‖P ν‖ := by
  classical
  intro q d
  let n : v.integer := ⟨ν, hν⟩
  let c : (Fin e →₀ ℕ) → v.integer := fun d => Subring.inclusion hR (q.coeff d) * ∏ i, n ^ d i
  let q' : MvPolynomial (Fin e) v.integer := ∑ d ∈ q.support, monomial d (c d)
  have hco : q'.coeff d = c d := by
    simp only [q', coeff_sum, coeff_monomial, Finset.sum_ite_eq']
    split_ifs with hd
    · rfl
    · simp [c, notMem_support_iff.1 hd]
  have hev : Desingularization.HenselianFunctions.evalPoint (P.comp v.integer.subtype) s₀ q' =
      Desingularization.HenselianFunctions.evalPoint (P.comp R.subtype) (fun i => P ν * s₀ i) q := by
    conv_rhs => rw [q.as_sum]
    simp only [q', map_sum, Desingularization.HenselianFunctions.evalPoint, coe_eval₂Hom, eval₂_monomial]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp)]
    simp [c, n, mul_pow, Finset.prod_mul_distrib, mul_assoc]
  have := hG.2 q' d
  rw [hco, hev] at this
  refine le_of_eq_of_le ?_ this
  simp [c, n, norm_prod]
end AdmissibleGaussIdeals

theorem henselFunctionIdentityPrinciple : HenselFunctionIdentityPrinciple.{u} := by
  intro p _ κ K F _ _ _ _ _ _ _ v R _ D t h P hP
  haveI := h.noeth
  obtain ⟨hI0, hI1⟩ := completionExtensionInjective p K F v R D t h P hP
  have H2 : ∀ (e : ℕ) (s : Fin e → F) (r : Fin e → ℝ), (∀ i, 0 < r i) → (∀ i, ‖s i‖ ≤ 1) →
      IsGaussWithRadii (P.comp R.subtype) s r → ∀ f : (MvPolynomial (Fin e) R →+* F) → F, IsHenselFunction κ (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) f →
        f (Desingularization.HenselianFunctions.evalPoint (P.comp R.subtype) s) = 0 → ∀ π, IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) π → f π = 0 := by
    intro e s r hr hs hG f hf h0
    have hA : IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) (Desingularization.HenselianFunctions.evalPoint (P.comp R.subtype) s) := by
      rw [maximalIdealMvPolynomial_eq_map_C v R e (valuationLtOneIdeal v R h.le) fun _ => Iff.rfl]
      exact isAdmissible_evalPoint_map_C _ _ (isAdmissible_comp_subtype h.le P hP _ fun _ => Iff.rfl) s hs
    have hE := ExtensionToCompletion.isCompletionExtension_extendToCompletion _ _ hA (IsNoetherian.noetherian _)
    exact identityPrinciple_forall κ _ F _ inferInstance f hf _ _ hA hE (hI1 e s r hr hG _ hE) h0
  refine ⟨fun m hm f hf h0 => ?_, H2, fun e s₀ ν hν0 hν hG => ?_⟩
  · have hA := isAdmissible_comp_subtype h.le P hP m hm
    have hE := ExtensionToCompletion.isCompletionExtension_extendToCompletion _ _ hA (IsNoetherian.noetherian _)
    exact identityPrinciple_forall κ _ F _ inferInstance f hf _ _ hA hE (hI0 m hm _ hE) h0
  · refine H2 e _ _ (fun _ => norm_pos_iff.2 (by simpa using hν0)) (fun i => ?_) (isGaussWithRadii_mul_of_isGaussPoint h.le P s₀ ν hν hG)
    rw [norm_mul]
    have : ‖P ν‖₊ ≤ 1 := by rw [hP]; exact hν
    exact mul_le_one₀ (by exact_mod_cast this) (norm_nonneg _) (hG.1 i)

end Desingularization.LogResolution.ThickLocalUniformization

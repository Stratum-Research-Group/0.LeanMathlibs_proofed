import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ResidueIntegrality
import Desingularization.LogResolution.ThickLocalUniformization.PBasisAppend
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

def IsGaussTuple (w : Valuation Ω ℝ≥0) (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) : Prop :=
  (∀ i, a i ≠ 0) ∧ ∀ (P : MvPolynomial (Fin N) K) (d : Fin N →₀ ℕ),
    w (P.coeff d : K) * ∏ i, w (a i) ^ d i ≤ w (MvPolynomial.aeval a P)

theorem isGaussTuple_fin_one_of_isGaussVariable {K : IntermediateField k Ω} {a : Ω} (hG : IsGaussVariable w K a) : IsGaussTuple w K (fun _ : Fin 1 => a) := by
  classical
  refine ⟨fun _ => hG.1, fun P d => ?_⟩
  by_cases hd : d ∈ P.support
  swap
  · rw [MvPolynomial.notMem_support_iff.1 hd]; simp
  set G : Polynomial Ω := ∑ e ∈ P.support, C ((P.coeff e : K) : Ω) * X ^ e 0 with hGd
  have hc : ∀ m, G.coeff m = ∑ e ∈ P.support, if m = e 0 then ((P.coeff e : K) : Ω) else 0 := fun m => by
    simp [G, finsetSum_coeff, coeff_C_mul_X_pow]
  have hK : ∀ m, G.coeff m ∈ K := fun m => by
    rw [hc]; exact sum_mem fun e _ => by split_ifs; exacts [(P.coeff e).2, zero_mem _]
  have h1 : G.coeff (d 0) = (P.coeff d : K) := by
    rw [hc, Finset.sum_eq_single d (fun e _ he => if_neg fun h => he (Finsupp.ext fun i => by
      rw [Subsingleton.elim i 0]; exact h.symm)) (fun h => absurd hd h), if_pos rfl]
  have h2 : G.eval a = MvPolynomial.aeval (fun _ : Fin 1 => a) P := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    simp [G, eval_finsetSum]
  have := hG.2 G hK (d 0)
  rw [h1, h2] at this
  simpa using this

variable {K K' : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

theorem exists_eq_aeval_div_aeval (hK' : K' = K ⊔ adjoin k (Set.range a)) {f : Ω} (hf : f ∈ K') :
    ∃ P Q : MvPolynomial (Fin N) K, f = MvPolynomial.aeval a P / MvPolynomial.aeval a Q := by
  rw [hK', ← IntermediateField.restrictScalars_adjoin_eq_sup] at hf
  exact (IntermediateField.mem_adjoin_range_iff K a f).1 hf

noncomputable def monomialTerm (a : Fin N → Ω) (P : MvPolynomial (Fin N) K) (d : Fin N →₀ ℕ) : Ω :=
  (P.coeff d : K) * laurentMonomial a (fun i => (d i : ℤ))

theorem aeval_eq_sum_monomialTerm (P : MvPolynomial (Fin N) K) : MvPolynomial.aeval a P = ∑ d ∈ P.support, monomialTerm a P d := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  simp [monomialTerm, laurentMonomial]

theorem exists_dominant_monomialTerm_of_isGaussTuple (hG : IsGaussTuple w K a) {P : MvPolynomial (Fin N) K} (h0 : MvPolynomial.aeval a P ≠ 0) :
    ∃ d, w (MvPolynomial.aeval a P) = w (monomialTerm a P d) ∧ ∀ e, w (monomialTerm a P e) ≤ w (monomialTerm a P d) := by
  have hle : ∀ e, w (monomialTerm a P e) ≤ w (MvPolynomial.aeval a P) := fun e => by
    have := hG.2 P e
    rwa [show w (P.coeff e : K) * ∏ i, w (a i) ^ e i = w (monomialTerm a P e) by simp [monomialTerm, valuation_laurentMonomial]] at this
  have hne : P.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]
    rintro rfl; exact h0 (map_zero _)
  obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image P.support (fun e => w (monomialTerm a P e)) hne
  have h1 : w (MvPolynomial.aeval a P) ≤ w (monomialTerm a P d) := by
    rw [aeval_eq_sum_monomialTerm]; exact Valuation.map_sum_le w hmax
  exact ⟨d, le_antisymm h1 (hle d), fun e => (hle e).trans h1⟩

theorem exists_monomialTerm_div_eq_mul_laurentMonomial (hG : IsGaussTuple w K a) (P Q : MvPolynomial (Fin N) K) (d e : Fin N →₀ ℕ) :
    ∃ h ∈ K, ∃ β, monomialTerm a P d / monomialTerm a Q e = h * laurentMonomial a β := by
  refine ⟨(P.coeff d : K) / (Q.coeff e : K), K.div_mem (P.coeff d).2 (Q.coeff e).2,
    (fun i => (d i : ℤ)) + -(fun i => (e i : ℤ)), ?_⟩
  rw [laurentMonomial_add hG.1, laurentMonomial_neg, monomialTerm, monomialTerm, mul_div_mul_comm, div_eq_mul_inv (laurentMonomial a _)]

theorem exists_valuation_eq_mul_laurentMonomial_of_isGaussTuple (hG : IsGaussTuple w K a) (hK' : K' = K ⊔ adjoin k (Set.range a)) {f : Ω} (hf : f ∈ K') (h0 : f ≠ 0) :
    ∃ h ∈ K, h ≠ 0 ∧ ∃ β, w f = w (h * laurentMonomial a β) := by
  obtain ⟨P, Q, rfl⟩ := exists_eq_aeval_div_aeval hK' hf
  obtain ⟨hP, hQ⟩ := div_ne_zero_iff.1 h0
  obtain ⟨d, hd, -⟩ := exists_dominant_monomialTerm_of_isGaussTuple hG hP
  obtain ⟨e, he, -⟩ := exists_dominant_monomialTerm_of_isGaussTuple hG hQ
  obtain ⟨h, hh, β, hβ⟩ := exists_monomialTerm_div_eq_mul_laurentMonomial hG P Q d e
  have e1 : w (MvPolynomial.aeval a P / MvPolynomial.aeval a Q) = w (h * laurentMonomial a β) := by
    rw [← hβ, map_div₀, map_div₀, hd, he]
  refine ⟨h, hh, fun h1 => ?_, β, e1⟩
  rw [h1, zero_mul, map_zero] at e1
  exact h0 ((Valuation.zero_iff w).1 e1)

theorem residueIntegral_sup_adjoin_of_isGaussTuple (hG : IsGaussTuple w K a) (hK' : K' = K ⊔ adjoin k (Set.range a)) {R : Subalgebra k Ω}
    (hR : ∀ f ∈ R, w f ≤ 1) (hi : ∀ f ∈ R, w f = 1 → f⁻¹ ∈ R)
    (hT : ∀ h ∈ K, ∀ β, w (h * laurentMonomial a β) = 1 → IsResidueIntegral w R (h * laurentMonomial a β)) : ResidueIntegral w K' R := by
  intro f hf h1
  rcases h1.lt_or_eq with h1 | h1
  · exact (IsResidueIntegral.of_lt_one h1).2
  obtain ⟨P, Q, rfl⟩ := exists_eq_aeval_div_aeval hK' hf
  have h0 : MvPolynomial.aeval a P / MvPolynomial.aeval a Q ≠ 0 := fun h => by rw [h] at h1; simp at h1
  obtain ⟨hP, hQ⟩ := div_ne_zero_iff.1 h0
  obtain ⟨d, hd, hdm⟩ := exists_dominant_monomialTerm_of_isGaussTuple hG hP
  obtain ⟨e, he, hem⟩ := exists_dominant_monomialTerm_of_isGaussTuple hG hQ
  have hwQ : w (MvPolynomial.aeval a Q) ≠ 0 := (Valuation.ne_zero_iff w).2 hQ
  have hPQ : w (MvPolynomial.aeval a P) = w (MvPolynomial.aeval a Q) := by
    rw [map_div₀] at h1; exact (div_eq_one_iff_eq hwQ).1 h1
  have hT0 : monomialTerm a Q e ≠ 0 := fun h => hwQ (by rw [he, h, map_zero])
  have key : ∀ S : MvPolynomial (Fin N) K, (∀ c, w (monomialTerm a S c) ≤ w (monomialTerm a Q e)) →
      IsResidueIntegral w R (MvPolynomial.aeval a S / monomialTerm a Q e) := by
    intro S hS
    rw [aeval_eq_sum_monomialTerm, Finset.sum_div]
    refine IsResidueIntegral.sum hR hi _ fun c _ => ?_
    have hle : w (monomialTerm a S c / monomialTerm a Q e) ≤ 1 := by rw [map_div₀]; exact div_le_one_of_le₀ (hS c) zero_le
    rcases hle.lt_or_eq with h | h
    · exact IsResidueIntegral.of_lt_one h
    · obtain ⟨g, hg, β, hβ⟩ := exists_monomialTerm_div_eq_mul_laurentMonomial hG S Q c e
      rw [hβ] at h ⊢
      exact hT g hg β h
  have h2 := key P fun c => (hdm c).trans (by rw [← hd, hPQ, he])
  have h3 := (key Q hem).inv_of_eq_one hR hi (by rw [map_div₀, he, div_self (he ▸ hwQ)])
  have := h2.mul hR hi h3
  rw [show MvPolynomial.aeval a P / monomialTerm a Q e * (MvPolynomial.aeval a Q / monomialTerm a Q e)⁻¹ =
    MvPolynomial.aeval a P / MvPolynomial.aeval a Q by field_simp] at this
  exact this.2

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

theorem isPBasis_of_mem_span_pMonomial_of_card_eq (p : ℕ) [Fact p.Prime] {L : Type u} [Field L] [CharP L p] {ι ι' : Type} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] {t : ι → L} (ht : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) (t' : ι' → L) (hc : Fintype.card ι' = Fintype.card ι)
    (hm : ∀ i, t i ∈ Submodule.span (frobeniusFieldRange p L) (Set.range (pMonomial p t'))) : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t' := by
  have htop : ∀ f : L, f ∈ Submodule.span (frobeniusFieldRange p L) (Set.range (pMonomial p t')) := fun f => by
    obtain ⟨b, hb, -⟩ := ht f
    rw [hb]
    refine Submodule.sum_mem _ fun I _ => mul_mem_span_pMonomial p t' ?_ (mem_span_pMonomial_of_mem_frobeniusFieldRange p t' (pow_mem_frobeniusFieldRange p _))
    exact Finset.prod_induction _ (· ∈ _) (fun _ _ => mul_mem_span_pMonomial p t') (mem_span_pMonomial_of_mem_frobeniusFieldRange p t' (one_mem _))
      fun i _ => pow_mem_span_pMonomial p t' (hm i) _
  have hli : LinearIndependent (frobeniusFieldRange p L) (pMonomial p t') :=
    linearIndependent_of_top_le_span_of_card_eq_finrank (fun f _ => htop f)
      (by rw [finrank_frobeniusFieldRange_eq_pow_card_of_isPBasis p ht, ← hc]; simp)
  refine isPBasis_of_forall_eq_sum_of_isPIndependent p (fun f => (mem_span_pMonomial_iff_exists_sum p f).1 (htop f)) fun b hb I => ?_
  have := Fintype.linearIndependent_iff.1 hli (fun J => ⟨b J ^ p, pow_mem_frobeniusFieldRange p _⟩) (by
    rw [← hb]; exact Finset.sum_congr rfl fun J _ => by rw [Subfield.smul_def, smul_eq_mul, mul_comm]) I
  exact eq_zero_of_pow_eq_zero (n := p) (congrArg Subtype.val this)

theorem mem_span_pMonomial (p : ℕ) [hp : Fact p.Prime] {L : Type u} [Field L] [CharP L p] {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ι → L) (i : ι) : t i ∈ Submodule.span (frobeniusFieldRange p L) (Set.range (pMonomial p t)) := by
  refine Submodule.subset_span ⟨fun j => if j = i then ⟨1, hp.out.one_lt⟩ else ⟨0, hp.out.pos⟩, ?_⟩
  unfold pMonomial
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

def IsPBasisIn (p : ℕ) (K : IntermediateField k Ω) {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → Ω) : Prop :=
  ∀ f ∈ K, ∃! c : (ι → Fin p) → Ω, (∀ I, c I ∈ K) ∧ f = ∑ I, (∏ j, t j ^ (I j : ℕ)) * c I ^ p

theorem isPBasisIn_iff_isPBasis (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (τ : ι → K) :
    IsPBasisIn p K (fun i => (τ i : Ω)) ↔ Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p τ := by
  have e : ∀ c : (ι → Fin p) → K, ((∑ I, pMonomial p τ I * c I ^ p : K) : Ω) =
      ∑ I, (∏ j, (τ j : Ω) ^ (I j : ℕ)) * (c I : Ω) ^ p := fun c => by simp [pMonomial]
  constructor
  · intro h f
    obtain ⟨c, ⟨hc, hf⟩, hu⟩ := h f f.2
    refine ⟨fun I => ⟨c I, hc I⟩, Subtype.ext (hf.trans (e fun I => ⟨c I, hc I⟩).symm), fun c' hc' => ?_⟩
    have := hu (fun I => c' I) ⟨fun I => (c' I).2, (congrArg Subtype.val hc').trans (e c')⟩
    funext I; exact Subtype.ext (congrFun this I)
  · intro h f hf
    obtain ⟨c, hc, hu⟩ := h ⟨f, hf⟩
    refine ⟨fun I => c I, ⟨fun I => (c I).2, (congrArg Subtype.val hc).trans (e c)⟩, fun c' hc' => ?_⟩
    have := hu (fun I => ⟨c' I, hc'.1 I⟩) (Subtype.ext (hc'.2.trans (e fun I => ⟨c' I, hc'.1 I⟩).symm))
    funext I; exact congrArg Subtype.val (congrFun this I)

theorem isPBasis_append_and_isThick_iff_of_isGaussTuple (p : ℕ) [Fact p.Prime] [CharP Ω p] (hG : IsGaussTuple w K a) (hK' : K' = K ⊔ adjoin k (Set.range a))
    (hle : K ≤ K') (ha : ∀ i, a i ∈ K') {D : ℕ} (t : Fin D → K) (ht : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) :
    Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Fin.append (fun i => IntermediateField.inclusion hle (t i)) fun i => (⟨a i, ha i⟩ : K')) ∧
      (Desingularization.LogResolution.ThickLocalUniformization.IsThick p (Desingularization.restrict w K) ↔ Desingularization.LogResolution.ThickLocalUniformization.IsThick p (Desingularization.restrict w K')) := by
  letI : Algebra K K' := (IntermediateField.inclusion hle).toAlgebra
  haveI : CharP K' p := (RingHom.charP_iff_charP K'.val.toRingHom p).2 inferInstance
  have hev : ∀ P : MvPolynomial (Fin N) K,
      ((MvPolynomial.aeval (fun i => (⟨a i, ha i⟩ : K')) P : K') : Ω) = MvPolynomial.aeval a P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]; rfl
    | add P Q hP hQ => rw [map_add, map_add, ← hP, ← hQ]; rfl
    | mul_X P i hP => rw [map_mul, map_mul, ← hP, MvPolynomial.aeval_X, MvPolynomial.aeval_X]; rfl
  refine isPBasisAppendAndThickIffOfGauss p K K' (Desingularization.restrict w K') N (fun i => ⟨a i, ha i⟩) (fun i => w (a i))
    (fun i => pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 (hG.1 i))) ⟨fun i => rfl, fun P d => ?_⟩ ?_ D t ht
  · show _ ≤ w ((MvPolynomial.aeval (fun i => (⟨a i, ha i⟩ : K')) P : K') : Ω)
    rw [hev]; exact hG.2 P d
  · rw [eq_top_iff]
    intro f _
    obtain ⟨P, Q, h⟩ := exists_eq_aeval_div_aeval hK' f.2
    refine (IntermediateField.mem_adjoin_range_iff K _ f).2 ⟨P, Q, Subtype.ext ?_⟩
    rw [h, ← hev, ← hev]; rfl

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions

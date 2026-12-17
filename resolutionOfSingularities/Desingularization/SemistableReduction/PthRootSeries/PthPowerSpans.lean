import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.TaylorPolydiscs.UniversalPolydiscFiber
open Polynomial IntermediateField
open scoped Pointwise

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.RadicalCoordinates

section
variable {k N : Type u} [Field k] [Field N] [Algebra k N] (p : ℕ)

def pthPowers : Set N := Set.range fun x : N => x ^ p

lemma pthPowers_mul_subset : pthPowers (N := N) p * pthPowers p ⊆ pthPowers p := by
  rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
  exact ⟨a * b, mul_pow a b p⟩

variable (B : IntermediateField k N)

lemma mul_mem_span_pthPowers {x y : N} (hx : x ∈ Submodule.span B (pthPowers (N := N) p))
    (hy : y ∈ Submodule.span B (pthPowers (N := N) p)) : x * y ∈ Submodule.span B (pthPowers (N := N) p) := by
  have := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at this
  exact Submodule.span_mono (pthPowers_mul_subset p) this

lemma one_mem_span_pthPowers : (1 : N) ∈ Submodule.span B (pthPowers (N := N) p) :=
  Submodule.subset_span ⟨1, one_pow p⟩

lemma pow_mem_span_pthPowers {x : N} (hx : x ∈ Submodule.span B (pthPowers (N := N) p)) (n : ℕ) :
    x ^ n ∈ Submodule.span B (pthPowers (N := N) p) := by
  induction n with
  | zero => simpa using one_mem_span_pthPowers p B
  | succ n ih => rw [pow_succ]; exact mul_mem_span_pthPowers p B ih hx

noncomputable def mulPthPowersSubalgebra : Subalgebra k N :=
  Submodule.toSubalgebra ((Submodule.span B (pthPowers (N := N) p)).restrictScalars k)
    (one_mem_span_pthPowers p B) (fun _ _ hx hy => mul_mem_span_pthPowers p B hx hy)

variable [Fact p.Prime] [CharP N p]

noncomputable def mulPthPowersField : IntermediateField k N :=
  (mulPthPowersSubalgebra p B).toIntermediateField fun x hx => by
    rcases eq_or_ne x 0 with rfl | h0
    · simp only [inv_zero]; exact zero_mem _
    have hp := (Fact.out : p.Prime)
    have key : ∀ q : ℕ, x⁻¹ = x ^ q * (x⁻¹) ^ (q + 1) := fun q => by
      rw [inv_pow, pow_succ]; field_simp
    have e : x⁻¹ = x ^ (p - 1) * (x⁻¹) ^ p := by
      have := key (p - 1); rwa [Nat.sub_add_cancel hp.one_lt.le] at this
    rw [e]
    exact mul_mem_span_pthPowers p B (pow_mem_span_pthPowers p B hx _) (Submodule.subset_span ⟨x⁻¹, rfl⟩)

lemma mem_mulPthPowersField_iff_mem_span {x : N} : x ∈ mulPthPowersField p B ↔ x ∈ Submodule.span B (pthPowers (N := N) p) := Iff.rfl

lemma le_mulPthPowersField : B ≤ mulPthPowersField p B := fun b hb => by
  rw [mem_mulPthPowersField_iff_mem_span]
  have : (⟨b, hb⟩ : B) • (1 : N) ∈ Submodule.span B (pthPowers (N := N) p) :=
    Submodule.smul_mem _ _ (one_mem_span_pthPowers p B)
  rwa [Algebra.smul_def, mul_one] at this

lemma pow_mem_mulPthPowersField (x : N) : x ^ p ∈ mulPthPowersField p B := Submodule.subset_span ⟨x, rfl⟩

lemma exists_sum_mul_pow_of_mem_mulPthPowersField {f : N} (hf : f ∈ mulPthPowersField p B) :
    ∃ (r : ℕ) (b : Fin r → B) (x : Fin r → N), f = ∑ i, (b i : N) * x i ^ p := by
  rw [mem_mulPthPowersField_iff_mem_span, Submodule.mem_span_set'] at hf
  obtain ⟨r, b, g, hg⟩ := hf
  have hx : ∀ i, ∃ x : N, x ^ p = (g i : N) := fun i => (g i).2
  choose x hx using hx
  refine ⟨r, b, x, ?_⟩
  rw [← hg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hx, Algebra.smul_def]; rfl

end

section
variable {k N : Type u} [Field k] [Field N] [Algebra k N] {p : ℕ} [hp : Fact p.Prime] [CharP N p]

lemma isIntegral_minpoly_finrank_of_pow_mem (G : IntermediateField k N) (hG : ∀ x : N, x ^ p ∈ G) {w : N} (hw : w ∉ G) :
    IsIntegral G w ∧ minpoly G w = X ^ p - C ⟨w ^ p, hG w⟩ ∧ Module.finrank G G⟮w⟯ = p := by
  have hirr : Irreducible (X ^ p - C (⟨w ^ p, hG w⟩ : G)) := by
    apply X_pow_sub_C_irreducible_of_prime hp.out
    intro b hb
    apply hw
    have hb' : (b : N) ^ p = w ^ p := by simpa using congrArg Subtype.val hb
    have h1 : ((b : N) - w) ^ p = 0 := by rw [sub_pow_char, hb', sub_self]
    have := (pow_eq_zero_iff hp.out.ne_zero).1 h1
    rw [sub_eq_zero] at this; rw [← this]; exact b.2
  have hroot : aeval w (X ^ p - C (⟨w ^ p, hG w⟩ : G)) = 0 := by simp
  have hmon : (X ^ p - C (⟨w ^ p, hG w⟩ : G)).Monic := monic_X_pow_sub_C _ hp.out.ne_zero
  have hint : IsIntegral G w := ⟨_, hmon, by rwa [aeval_def] at hroot⟩
  have hmin := minpoly.eq_of_irreducible_of_monic hirr hroot hmon
  refine ⟨hint, hmin.symm, ?_⟩
  rw [adjoin.finrank hint, ← hmin, natDegree_X_pow_sub_C]

theorem exists_derivation_eq_one_of_not_mem (G₀ : IntermediateField k N) (hG₀ : ∀ x : N, x ^ p ∈ G₀) {f : N} (hf : f ∉ G₀) :
    ∃ D : Derivation k N N, (∀ g ∈ G₀, D g = 0) ∧ D f = 1 := by
  obtain ⟨G, hG0G, hGmax⟩ := zorn_le_nonempty₀ {G : IntermediateField k N | f ∉ G} (by
    intro c hc hchain y hy
    refine ⟨sSup c, ?_, fun z hz => le_sSup hz⟩
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    intro hmem
    rw [sSup_eq_iSup', ← SetLike.mem_coe, coe_iSup_of_directed (hchain.directedOn.directed_val),
      Set.mem_iUnion] at hmem
    obtain ⟨i, hi⟩ := hmem
    exact hc i.2 hi) G₀ hf
  have hfG : f ∉ G := hGmax.prop
  have hGp : ∀ x : N, x ^ p ∈ G := fun x => hG0G (hG₀ x)
  have h1 : ∀ w : N, w ∉ G → f ∈ G⟮w⟯ := by
    intro w hw
    by_contra h
    have hle : G ≤ (G⟮w⟯).restrictScalars k := fun g hg => (G⟮w⟯).algebraMap_mem ⟨g, hg⟩
    have := hGmax.2 (show f ∉ (G⟮w⟯).restrictScalars k from h) hle
    exact hw (this (mem_adjoin_simple_self G w))
  have hall : ∀ w : N, w ∈ G⟮f⟯ := by
    intro w
    by_cases hw : w ∈ G
    · exact (G⟮f⟯).algebraMap_mem ⟨w, hw⟩
    obtain ⟨hwi, -, hwr⟩ := isIntegral_minpoly_finrank_of_pow_mem G hGp hw
    obtain ⟨-, -, hfr⟩ := isIntegral_minpoly_finrank_of_pow_mem G hGp hfG
    have hle : G⟮f⟯ ≤ G⟮w⟯ := adjoin_simple_le_iff.2 (h1 w hw)
    have : FiniteDimensional G G⟮w⟯ := adjoin.finiteDimensional hwi
    have heq := eq_of_le_of_finrank_eq hle (by rw [hfr, hwr])
    rw [heq]; exact mem_adjoin_simple_self G w
  obtain ⟨hfi, hmin, -⟩ := isIntegral_minpoly_finrank_of_pow_mem G hGp hfG
  have hsurj : Function.Surjective (aeval (R := G) f) := by
    intro w
    have := hall w
    rw [← mem_toSubalgebra, adjoin_simple_toSubalgebra_of_isAlgebraic hfi.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at this
    exact this
  have hd : ∀ q : G[X], aeval f q = 0 → aeval f (derivative' q) = 0 := by
    intro q hq
    obtain ⟨h, rfl⟩ := minpoly.dvd G f hq
    have hm : aeval f (minpoly G f) = 0 := minpoly.aeval G f
    have hp0 : (p : N) = 0 := CharP.cast_eq_zero N p
    simp only [derivative'_apply, derivative_mul, map_add, map_mul, hm, zero_mul, add_zero]
    rw [hmin]
    simp [derivative_X_pow]
  let D₀ : Derivation G N N := Derivation.liftOfSurjective hsurj hd
  refine ⟨D₀.restrictScalars k, fun g hg => ?_, ?_⟩
  · rw [Derivation.coe_restrictScalars]
    have : g = algebraMap G N ⟨g, hG0G hg⟩ := rfl
    rw [this, D₀.map_algebraMap]
  · rw [Derivation.coe_restrictScalars]
    have : f = aeval (R := G) f X := by simp
    rw [this, Derivation.liftOfSurjective_apply]
    simp

end

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L] {p : ℕ} [hp : Fact p.Prime] [CharP L p]

structure IsPthRootFunctional {B : Type u} [Field B] (p : ℕ) (μ : B → B) : Prop where
  add : ∀ a b, μ (a + b) = μ a + μ b
  smul : ∀ β b, μ (β ^ p * b) = β * μ b

lemma IsPthRootFunctional.apply_zero {B : Type u} [Field B] {μ : B → B} (h : IsPthRootFunctional p μ) : μ 0 = 0 := by
  have := h.add 0 0; simp at this; exact this

lemma IsPthRootFunctional.apply_sum_pow_mul {B : Type u} [Field B] {μ : B → B} (h : IsPthRootFunctional p μ) {r : ℕ} (β b : Fin r → B) :
    μ (∑ i, β i ^ p * b i) = ∑ i, β i * μ (b i) := by
  induction r with
  | zero => simp [h.apply_zero]
  | succ r ih => rw [Fin.sum_univ_succ, Fin.sum_univ_succ, h.add, h.smul, ih]

lemma eq_of_nsmul_eq_nsmul {σ : Type} {J K : σ →₀ ℕ} (h : p • K = p • J) : K = J := by
  ext i
  have := congrArg (fun F => F i) h
  simp only [Finsupp.smul_apply, smul_eq_mul] at this
  exact Nat.eq_of_mul_eq_mul_left hp.out.pos this

lemma coeff_nsmul_pow_char {σ : Type} {B : Type u} [Field B] [CharP B p] (P : MvPolynomial σ B) (J : σ →₀ ℕ) :
    MvPolynomial.coeff (p • J) (P ^ p) = MvPolynomial.coeff J P ^ p := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum P, sum_pow_char]
  simp only [MvPolynomial.monomial_pow, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hJ : J ∈ P.support
  · rw [Finset.sum_eq_single J]
    · simp
    · intro K _ hK; rw [if_neg]; exact fun h => hK (eq_of_nsmul_eq_nsmul h)
    · intro h; exact absurd hJ h
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.1 hJ, zero_pow hp.out.ne_zero]
    · intro K hK; rw [if_neg]; rintro h; rw [eq_of_nsmul_eq_nsmul h] at hK; exact hJ hK

lemma sum_C_mul_eq_zero_of_sum_C_mul_pow_eq_zero {σ : Type} {B : Type u} [Field B] [CharP B p] {μ : B → B} (hμ : IsPthRootFunctional p μ) {r : ℕ}
    (b : Fin r → B) (P : Fin r → MvPolynomial σ B)
    (h : ∑ i, MvPolynomial.C (b i) * P i ^ p = 0) : ∑ i, MvPolynomial.C (μ (b i)) * P i = 0 := by
  ext J
  have := congrArg (MvPolynomial.coeff (p • J)) h
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, coeff_nsmul_pow_char,
    MvPolynomial.coeff_zero_apply] at this ⊢
  have h2 := hμ.apply_sum_pow_mul (fun i => MvPolynomial.coeff J (P i)) b
  simp_rw [mul_comm (MvPolynomial.coeff J (P _) ^ p), this, hμ.apply_zero] at h2
  rw [show (∑ x, μ (b x) * MvPolynomial.coeff J (P x)) = ∑ i, MvPolynomial.coeff J (P i) * μ (b i)
    from Finset.sum_congr rfl fun i _ => mul_comm _ _]
  exact h2.symm
end

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L] {p : ℕ} [hp : Fact p.Prime] [CharP L p]

lemma sum_mul_eq_zero_of_sum_mul_pow_eq_zero_of_mem_adjoin {m : ℕ} {B : IntermediateField k L} {y : Fin m → L} (hind : AlgebraicIndependent B y)
    {μ : B → B} (hμ : IsPthRootFunctional p μ) {r : ℕ} (b : Fin r → B) (c : Fin r → L)
    (hc : ∀ i, c i ∈ IntermediateField.adjoin B (Set.range y))
    (h : ∑ i, (b i : L) * c i ^ p = 0) : ∑ i, (μ (b i) : L) * c i = 0 := by
  classical
  haveI : CharP B p := (algebraMap B L).charP (algebraMap B L).injective p
  have hc' : ∀ i, ∃ P Q : MvPolynomial (Fin m) B, MvPolynomial.aeval y Q ≠ 0 ∧
      c i = MvPolynomial.aeval y P / MvPolynomial.aeval y Q := by
    intro i
    obtain ⟨P, Q, hPQ⟩ := (IntermediateField.mem_adjoin_range_iff (F := B) (i := y) (x := c i)).1 (hc i)
    by_cases hQ : MvPolynomial.aeval y Q = 0
    · refine ⟨0, 1, by simp, ?_⟩; rw [hPQ, hQ, div_zero]; simp
    · exact ⟨P, Q, hQ, hPQ⟩
  choose P Q hQ hPQ using hc'
  set D := ∏ i, MvPolynomial.aeval y (Q i) with hDdef
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hQ i
  let R : Fin r → MvPolynomial (Fin m) B := fun i => P i * ∏ j ∈ Finset.univ.erase i, Q j
  have hR : ∀ i, MvPolynomial.aeval y (R i) = c i * D := by
    intro i
    simp only [R, map_mul, map_prod]
    rw [hDdef, ← Finset.mul_prod_erase Finset.univ (fun j => MvPolynomial.aeval y (Q j))
      (Finset.mem_univ i), hPQ i]
    field_simp [hQ i]
  have hCb : ∀ β : B, MvPolynomial.aeval y (MvPolynomial.C β) = (β : L) := fun β => by
    rw [MvPolynomial.aeval_C]; rfl
  have h1 : MvPolynomial.aeval y (∑ i, MvPolynomial.C (b i) * R i ^ p) = 0 := by
    simp only [map_sum, map_mul, map_pow, hCb, hR, mul_pow]
    have : ∑ i, (b i : L) * (c i ^ p * D ^ p) = (∑ i, (b i : L) * c i ^ p) * D ^ p := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, h, zero_mul]
  have h2 : ∑ i, MvPolynomial.C (b i) * R i ^ p = 0 :=
    (injective_iff_map_eq_zero _).1 hind _ h1
  have h4 := congrArg (MvPolynomial.aeval y) (sum_C_mul_eq_zero_of_sum_C_mul_pow_eq_zero hμ b R h2)
  simp only [map_sum, map_mul, hCb, hR, map_zero] at h4
  have : (∑ i, (μ (b i) : L) * c i) * D = 0 := by
    rw [Finset.sum_mul, ← h4]; exact Finset.sum_congr rfl fun i _ => by ring
  exact (mul_eq_zero.1 this).resolve_right hD

theorem sum_mul_eq_zero_of_sum_mul_pow_eq_zero {m : ℕ} {B : IntermediateField k L} {y : Fin m → L} (hy : Desingularization.SemistableReduction.UniversalPolydiscs.IsSeparatingTranscendenceBasisOver B y)
    {μ : B → B} (hμ : IsPthRootFunctional p μ) {r : ℕ} (b : Fin r → B) (x : Fin r → L)
    (h : ∑ i, (b i : L) * x i ^ p = 0) : ∑ i, (μ (b i) : L) * x i = 0 := by
  classical
  set L₀ := IntermediateField.adjoin B (Set.range y)
  haveI : CharP L₀ p := (algebraMap L₀ L).charP (algebraMap L₀ L).injective p
  haveI : ExpChar L₀ p := ExpChar.prime hp.out
  set V := Submodule.span L₀ (Set.range x)
  haveI : FiniteDimensional L₀ V := FiniteDimensional.span_of_finite L₀ (Set.finite_range x)
  haveI : Module.Free L₀ V := Module.Free.of_divisionRing L₀ V
  let bV := Module.finBasis L₀ V
  let e : Fin (Module.finrank L₀ V) → L := fun j => (bV j : L)
  have he : LinearIndependent L₀ e := bV.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
  have hep : LinearIndependent L₀ (fun j => e j ^ p ^ 1) :=
    he.map_pow_expChar_pow_of_isSeparable' p 1 (fun j => hy.2 (e j))
  let c : Fin r → Fin (Module.finrank L₀ V) → L₀ := fun i j =>
    bV.repr ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩ j
  have hx : ∀ i, x i = ∑ j, (c i j : L) * e j := by
    intro i
    have := congrArg Subtype.val (bV.sum_repr ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩).symm
    rw [Submodule.coe_sum] at this
    exact this.trans (Finset.sum_congr rfl fun j _ => by rw [Submodule.coe_smul, Algebra.smul_def]; rfl)
  have hxp : ∀ i, x i ^ p = ∑ j, (c i j : L) ^ p * e j ^ p := by
    intro i; rw [hx i, sum_pow_char]; simp [mul_pow]
  have hj : ∀ j, ∑ i, (b i : L) * (c i j : L) ^ p = 0 := by
    have h0 : ∑ j, (∑ i, algebraMap B L₀ (b i) * c i j ^ p) • (e j ^ p ^ 1) = 0 := by
      rw [← h]
      simp_rw [hxp, Finset.mul_sum, pow_one, Algebra.smul_def]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [map_mul, map_pow]
      rw [← mul_assoc]; rfl
    intro j
    have := congrArg Subtype.val (Fintype.linearIndependent_iff.1 hep _ h0 j)
    simpa using this
  have hj2 : ∀ j, ∑ i, (μ (b i) : L) * (c i j : L) = 0 := fun j =>
    sum_mul_eq_zero_of_sum_mul_pow_eq_zero_of_mem_adjoin hy.1 hμ b (fun i => (c i j : L)) (fun i => (c i j).2) (hj j)
  calc ∑ i, (μ (b i) : L) * x i = ∑ j, (∑ i, (μ (b i) : L) * c i j) * e j := by
        simp_rw [hx, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by simp [hj2]
end

section
variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_isPthRootFunctional_one (B : Type u) [Field B] [CharP B p] : ∃ μ : B → B, IsPthRootFunctional p μ ∧ μ 1 = 1 := by
  let F₀ : Subfield B := (frobenius B p).fieldRange
  have : ∃ φ : Module.Dual F₀ B, φ 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff F₀ (1 : B)).1 h)
  obtain ⟨φ, hφ⟩ := this
  let ψ : B → F₀ := fun b => (φ 1)⁻¹ * φ b
  have hψ : ∀ b, ∃ β : B, β ^ p = (ψ b : B) := fun b => by
    obtain ⟨β, hβ⟩ := (RingHom.mem_fieldRange).1 (ψ b).2
    exact ⟨β, hβ⟩
  choose μ hμ using hψ
  have inj : ∀ a b : B, a ^ p = b ^ p → a = b := fun a b h => frobenius_inj B p h
  refine ⟨μ, ⟨fun a b => inj _ _ ?_, fun β b => inj _ _ ?_⟩, inj _ _ ?_⟩
  · rw [add_pow_char, hμ, hμ, hμ]; simp [ψ, map_add, mul_add]
  · rw [mul_pow, hμ, hμ]
    have e : β ^ p * b = (⟨β ^ p, β, rfl⟩ : F₀) • b := rfl
    simp only [ψ, e, map_smul, smul_eq_mul, Subfield.coe_mul]
    ring
  · rw [hμ, one_pow]; simp [ψ, inv_mul_cancel₀ hφ]
end

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L] {p : ℕ} [hp : Fact p.Prime] [CharP L p]

theorem mem_of_pow_eq_sum_mul_pow {m : ℕ} {B : IntermediateField k L} {y : Fin m → L} (hy : Desingularization.SemistableReduction.UniversalPolydiscs.IsSeparatingTranscendenceBasisOver B y)
    (S : IntermediateField k L) (hBS : B ≤ S) {z : L} {r : ℕ} (b : Fin r → B) (x : Fin r → L)
    (hx : ∀ i, x i ∈ S) (hz : z ^ p = ∑ i, (b i : L) * x i ^ p) : z ∈ S := by
  haveI : CharP B p := (algebraMap B L).charP (algebraMap B L).injective p
  obtain ⟨μ, hμ, hμ1⟩ := exists_isPthRootFunctional_one (p := p) B
  have h := sum_mul_eq_zero_of_sum_mul_pow_eq_zero hy hμ (Fin.cons 1 fun i => -b i) (Fin.cons z x) (by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_succ, Fin.cons_zero, OneMemClass.coe_one, one_mul, NegMemClass.coe_neg,
      neg_mul, Finset.sum_neg_distrib, hz, sub_self, ← sub_eq_add_neg])
  rw [Fin.sum_univ_succ] at h
  simp only [Fin.cons_zero, Fin.cons_succ, hμ1, OneMemClass.coe_one, one_mul] at h
  have : z = -∑ i, (μ (-b i) : L) * x i := eq_neg_of_add_eq_zero_left h
  rw [this]
  exact neg_mem (sum_mem fun i _ => mul_mem (hBS (μ (-b i)).2) (hx i))
end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.RadicalCoordinates

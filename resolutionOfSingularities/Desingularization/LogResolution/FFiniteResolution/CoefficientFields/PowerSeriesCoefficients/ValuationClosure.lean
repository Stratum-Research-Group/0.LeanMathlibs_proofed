import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.FrobeniusApproximation
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ThickComponents
open scoped NNReal
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan

variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p]

abbrev pMonomial {j : ℕ} (s : Fin j → Ω) (I : Fin j → Fin p) : Ω := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p s I

def frobeniusImage (p : ℕ) [Fact p.Prime] [CharP Ω p] (F : Subfield Ω) : Subfield Ω :=
  F.map (@frobenius Ω _ p (ExpChar.prime Fact.out))

theorem mem_frobeniusImage {F : Subfield Ω} {x : Ω} : x ∈ frobeniusImage p F ↔ ∃ y ∈ F, y ^ p = x := by
  simp [frobeniusImage, Subfield.mem_map, frobenius_def]

theorem pow_mem_frobeniusImage {F : Subfield Ω} {y : Ω} (hy : y ∈ F) : y ^ p ∈ frobeniusImage p F := mem_frobeniusImage.2 ⟨y, hy, rfl⟩

theorem subfield_smul_eq_mul (K : Subfield Ω) (k : K) (y : Ω) : k • y = (k : Ω) * y := rfl

theorem pMonomial_mul_mem_span (K : Subfield Ω) {j : ℕ} (s : Fin j → Ω) (hs : ∀ i, s i ^ p ∈ K) (I J : Fin j → Fin p) :
    pMonomial (p := p) s I * pMonomial s J ∈ Submodule.span K (Set.range (pMonomial (p := p) s)) := by
  have hp0 : 0 < p := hp.out.pos
  let L : Fin j → Fin p := fun i => ⟨((I i : ℕ) + J i) % p, Nat.mod_lt _ hp0⟩
  let c : Ω := ∏ i, (s i ^ p) ^ (((I i : ℕ) + J i) / p)
  have hc : c ∈ K := prod_mem fun i _ => pow_mem (hs i) _
  have : pMonomial (p := p) s I * pMonomial s J = (⟨c, hc⟩ : K) • pMonomial s L := by
    rw [subfield_smul_eq_mul]
    simp only [pMonomial, PBasisAndFrobeniusFiniteness.pMonomial, c, L]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_add, ← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨L, rfl⟩)

theorem mul_mem_span_pMonomial (K : Subfield Ω) {j : ℕ} (s : Fin j → Ω) (hs : ∀ i, s i ^ p ∈ K) {x y : Ω}
    (hx : x ∈ Submodule.span K (Set.range (pMonomial (p := p) s)))
    (hy : y ∈ Submodule.span K (Set.range (pMonomial (p := p) s))) :
    x * y ∈ Submodule.span K (Set.range (pMonomial (p := p) s)) := by
  have key : Submodule.span K (Set.range (pMonomial (p := p) s)) * Submodule.span K (Set.range (pMonomial (p := p) s)) ≤
      Submodule.span K (Set.range (pMonomial (p := p) s)) := by
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨I, rfl⟩, _, ⟨J, rfl⟩, rfl⟩
    exact pMonomial_mul_mem_span K s hs I J
  exact key (Submodule.mul_mem_mul hx hy)

theorem one_mem_span_pMonomial (K : Subfield Ω) {j : ℕ} (s : Fin j → Ω) :
    (1 : Ω) ∈ Submodule.span K (Set.range (pMonomial (p := p) s)) :=
  Submodule.subset_span ⟨fun _ => ⟨0, hp.out.pos⟩, by simp [pMonomial, PBasisAndFrobeniusFiniteness.pMonomial]⟩

theorem mem_span_pMonomial (K : Subfield Ω) {j : ℕ} (s : Fin j → Ω) (i : Fin j) :
    s i ∈ Submodule.span K (Set.range (pMonomial (p := p) s)) := by
  refine Submodule.subset_span ⟨fun k => if k = i then ⟨1, hp.out.one_lt⟩ else ⟨0, hp.out.pos⟩, ?_⟩
  have : (fun k => s k ^ (((if k = i then (⟨1, hp.out.one_lt⟩ : Fin p) else ⟨0, hp.out.pos⟩) : Fin p) : ℕ)) =
      fun k => if k = i then s k else 1 := by
    funext k; by_cases h : k = i <;> simp [h]
  simp only [pMonomial, PBasisAndFrobeniusFiniteness.pMonomial]
  rw [this, Finset.prod_ite_eq']; simp

def monomialSpanSubalgebra (K : Subfield Ω) {j : ℕ} (s : Fin j → Ω) (hs : ∀ i, s i ^ p ∈ K) : Subalgebra K Ω :=
  (Submodule.span K (Set.range (pMonomial (p := p) s))).toSubalgebra (one_mem_span_pMonomial K s)
    (fun _ _ hx hy => mul_mem_span_pMonomial K s hs hx hy)

theorem mem_monomialSpanSubalgebra (K : Subfield Ω) {j : ℕ} (s : Fin j → Ω) (hs : ∀ i, s i ^ p ∈ K) {x : Ω} :
    x ∈ monomialSpanSubalgebra K s hs ↔ x ∈ Submodule.span K (Set.range (pMonomial (p := p) s)) := Iff.rfl

theorem mem_span_pMonomial_of_mem_adjoin (K : Subfield Ω) {j : ℕ} (s : Fin j → Ω) (hs : ∀ i, s i ^ p ∈ K) (x : Ω)
    (hx : x ∈ IntermediateField.adjoin K (Set.range s)) :
    x ∈ Submodule.span K (Set.range (pMonomial (p := p) s)) := by
  have alg : ∀ i, IsAlgebraic K (s i) := fun i =>
    ⟨X ^ p - C ⟨s i ^ p, hs i⟩, X_pow_sub_C_ne_zero hp.out.pos _, by simp only [map_sub, aeval_X_pow, aeval_C]; exact sub_eq_zero.2 rfl⟩
  have h1 : (IntermediateField.adjoin K (Set.range s)).toSubalgebra = Algebra.adjoin K (Set.range s) :=
    IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (by rintro _ ⟨i, rfl⟩; exact alg i)
  have hx' : x ∈ Algebra.adjoin K (Set.range s) := by rw [← h1]; exact hx
  exact (Algebra.adjoin_le (S := monomialSpanSubalgebra K s hs) (by rintro _ ⟨i, rfl⟩; exact mem_span_pMonomial K s i)) hx'

theorem pMonomial_cons (x : Ω) {j : ℕ} (s : Fin j → Ω) (I : Fin (j + 1) → Fin p) :
    pMonomial (p := p) (Fin.cons x s : Fin (j + 1) → Ω) I = x ^ (I 0 : ℕ) * pMonomial s (Fin.tail I) := by
  simp [pMonomial, PBasisAndFrobeniusFiniteness.pMonomial, Fin.prod_univ_succ, Fin.tail]

theorem linearIndependent_pMonomial_cons (K : Subfield Ω) {j : ℕ} (s : Fin j → Ω) (hs : ∀ i, s i ^ p ∈ K)
    (hind : LinearIndependent K (pMonomial (p := p) s)) (x : Ω) (hx : x ^ p ∈ K)
    (hxn : x ∉ Submodule.span K (Set.range (pMonomial (p := p) s))) :
    LinearIndependent K (pMonomial (p := p) (Fin.cons x s : Fin (j + 1) → Ω)) := by
  set E := IntermediateField.adjoin K (Set.range s) with hE
  have hxE : x ∉ E := fun h => hxn (mem_span_pMonomial_of_mem_adjoin K s hs x h)
  have hcE : x ^ p ∈ E := by
    exact E.algebraMap_mem (⟨x ^ p, hx⟩ : K)
  set c : E := ⟨x ^ p, hcE⟩ with hc
  have hirr : Irreducible (X ^ p - C c : E[X]) := by
    refine X_pow_sub_C_irreducible_of_prime hp.out (fun b hb => hxE ?_)
    have h1 : (b : Ω) ^ p = x ^ p := by
      have := congrArg (fun z : E => (z : Ω)) hb; simpa [c] using this
    have h2 : (b : Ω) = x := frobenius_inj Ω p (by simpa [frobenius_def] using h1)
    rw [← h2]; exact b.2
  have hmin : minpoly E x = X ^ p - C c :=
    (minpoly.eq_of_irreducible_of_monic hirr (by simp [c]) (monic_X_pow_sub_C _ hp.out.ne_zero)).symm
  have hli := linearIndependent_pow (K := E) x
  rw [hmin, natDegree_X_pow_sub_C] at hli
  rw [Fintype.linearIndependent_iff] at hind hli ⊢
  intro g hg I
  have hmemE : ∀ i : Fin p, (∑ J, (g (Fin.cons i J) : Ω) * pMonomial (p := p) s J) ∈ E := fun i =>
    sum_mem fun J _ => mul_mem (E.algebraMap_mem (g (Fin.cons i J)))
      (prod_mem fun k _ => pow_mem (IntermediateField.subset_adjoin K (Set.range s) (Set.mem_range_self k)) _)
  let e : Fin p → E := fun i => ⟨∑ J, (g (Fin.cons i J) : Ω) * pMonomial (p := p) s J, hmemE i⟩
  have hre : ∑ i, e i • x ^ (i : ℕ) = 0 := by
    rw [← hg, ← (Fin.consEquiv fun _ => Fin p).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    show (∑ J, (g (Fin.cons i J) : Ω) * pMonomial (p := p) s J) * x ^ (i : ℕ) = _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [subfield_smul_eq_mul]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, pMonomial_cons, Fin.cons_zero, Fin.tail_cons]
    ring
  have he := hli e hre
  have hJ : ∀ i J, g (Fin.cons i J) = 0 := by
    intro i J
    have h0 : (e i : Ω) = 0 := by rw [he i]; rfl
    refine hind (fun J => g (Fin.cons i J)) ?_ J
    simpa [subfield_smul_eq_mul, e] using h0
  rw [← Fin.cons_self_tail I]
  exact hJ _ _

theorem span_pMonomial_le_span_pMonomial_cons (K : Subfield Ω) (x : Ω) {j : ℕ} (s : Fin j → Ω) :
    Submodule.span K (Set.range (pMonomial (p := p) s)) ≤
      Submodule.span K (Set.range (pMonomial (p := p) (Fin.cons x s : Fin (j + 1) → Ω))) := by
  refine Submodule.span_mono ?_
  rintro _ ⟨J, rfl⟩
  refine ⟨Fin.cons ⟨0, hp.out.pos⟩ J, ?_⟩
  rw [pMonomial_cons]; simp

theorem head_mem_span_pMonomial_cons (K : Subfield Ω) (x : Ω) {j : ℕ} (s : Fin j → Ω) :
    x ∈ Submodule.span K (Set.range (pMonomial (p := p) (Fin.cons x s : Fin (j + 1) → Ω))) := by
  refine Submodule.subset_span ⟨Fin.cons ⟨1, hp.out.one_lt⟩ (fun _ => ⟨0, hp.out.pos⟩), ?_⟩
  rw [pMonomial_cons]; simp [pMonomial, PBasisAndFrobeniusFiniteness.pMonomial, Fin.tail]

theorem exists_linearIndependent_pMonomial_subfamily (K : Subfield Ω) : ∀ (k : ℕ) (g : Fin k → Ω), (∀ i, g i ^ p ∈ K) →
    ∃ j ≤ k, ∃ s : Fin j → Ω, (∀ i, ∃ i', s i = g i') ∧ LinearIndependent K (pMonomial (p := p) s) ∧
      ∀ i, g i ∈ Submodule.span K (Set.range (pMonomial (p := p) s))
  | 0, g, _ => ⟨0, le_rfl, Fin.elim0, fun i => i.elim0,
      linearIndependent_unique_iff.2 (by simp [pMonomial, PBasisAndFrobeniusFiniteness.pMonomial]), fun i => i.elim0⟩
  | k + 1, g, hg => by
    obtain ⟨j, hj, s, hsg, hind, hspan⟩ := exists_linearIndependent_pMonomial_subfamily K k (Fin.tail g) (fun i => hg _)
    have hs : ∀ i, s i ^ p ∈ K := fun i => by obtain ⟨i', h⟩ := hsg i; rw [h]; exact hg _
    by_cases h0 : g 0 ∈ Submodule.span K (Set.range (pMonomial (p := p) s))
    · refine ⟨j, by omega, s, fun i => ?_, hind, fun i => ?_⟩
      · obtain ⟨i', h⟩ := hsg i; exact ⟨i'.succ, h⟩
      · refine Fin.cases h0 (fun i => hspan i) i
    · refine ⟨j + 1, by omega, Fin.cons (g 0) s, ?_, linearIndependent_pMonomial_cons K s hs hind (g 0) (hg 0) h0, ?_⟩
      · intro i
        refine Fin.cases ⟨0, rfl⟩ (fun i => ?_) i
        obtain ⟨i', h⟩ := hsg i; exact ⟨i'.succ, by simpa [Fin.tail] using h⟩
      · intro i
        refine Fin.cases (head_mem_span_pMonomial_cons K (g 0) s) (fun i => span_pMonomial_le_span_pMonomial_cons K (g 0) s (hspan i)) i

theorem eq_of_sum_pMonomial_mul_pow_eq (F : Subfield Ω) {j : ℕ} (t : Fin j → F)
    (hind : LinearIndependent (frobeniusImage p F) (pMonomial (p := p) (fun i => (t i : Ω))))
    (a b : (Fin j → Fin p) → F)
    (h : ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t I * a I ^ p = ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t I * b I ^ p) : b = a := by
  rw [Fintype.linearIndependent_iff] at hind
  have hcoe : ∀ (c : (Fin j → Fin p) → F),
      ((∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t I * c I ^ p : F) : Ω) = ∑ I, pMonomial (p := p) (fun i => (t i : Ω)) I * (c I : Ω) ^ p := by
    intro c; simp [pMonomial, PBasisAndFrobeniusFiniteness.pMonomial]
  have h' := congrArg (fun z : F => (z : Ω)) h
  simp only [hcoe] at h'
  let d : (Fin j → Fin p) → frobeniusImage p F := fun I => ⟨(a I : Ω) ^ p - (b I : Ω) ^ p,
    sub_mem (pow_mem_frobeniusImage (a I).2) (pow_mem_frobeniusImage (b I).2)⟩
  have hd := hind d (by
    simp only [subfield_smul_eq_mul, d, sub_mul, Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    simpa [mul_comm] using h')
  funext I
  have h1 : (a I : Ω) ^ p = (b I : Ω) ^ p := by
    have := congrArg (fun z : frobeniusImage p F => (z : Ω)) (hd I); simpa [d, sub_eq_zero] using this
  exact Subtype.ext (frobenius_inj Ω p (by simpa [frobenius_def] using h1.symm))

theorem exists_hasPDegree_le_of_span (F : Subfield Ω) {k : ℕ} (g : Fin k → Ω) (hgF : ∀ i, g i ∈ F)
    (hF : ∀ f ∈ F, f ∈ Submodule.span (frobeniusImage p F) (Set.range (pMonomial (p := p) g))) :
    ∃ j ≤ k, PBasisAndFrobeniusFiniteness.HasPDegree p F j := by
  obtain ⟨j, hj, s, hsg, hind, hspan⟩ := exists_linearIndependent_pMonomial_subfamily (frobeniusImage p F) k g (fun i => pow_mem_frobeniusImage (hgF i))
  have hsF : ∀ i, s i ∈ F := fun i => by obtain ⟨i', h⟩ := hsg i; rw [h]; exact hgF _
  have hs : ∀ i, s i ^ p ∈ frobeniusImage p F := fun i => pow_mem_frobeniusImage (hsF i)
  have hle : Submodule.span (frobeniusImage p F) (Set.range (pMonomial (p := p) g)) ≤
      Submodule.span (frobeniusImage p F) (Set.range (pMonomial (p := p) s)) := by
    rw [Submodule.span_le]
    rintro _ ⟨I, rfl⟩
    have := Subalgebra.prod_mem (monomialSpanSubalgebra (frobeniusImage p F) s hs) (t := Finset.univ) (f := fun i => g i ^ (I i : ℕ))
      (fun i _ => Subalgebra.pow_mem _ ((mem_monomialSpanSubalgebra _ s hs).2 (hspan i)) _)
    exact (mem_monomialSpanSubalgebra _ s hs).1 this
  refine ⟨j, hj, fun i => ⟨s i, hsF i⟩, fun f => ?_⟩
  have hf := hle (hF f f.2)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hf
  choose a haF hac using fun I => mem_frobeniusImage.1 (c I).2
  have hPMonomialExpansion : f = ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p (fun i => (⟨s i, hsF i⟩ : F)) I * (⟨a I, haF I⟩ : F) ^ p := by
    apply Subtype.ext
    rw [← hc]
    simp only [subfield_smul_eq_mul, pMonomial, PBasisAndFrobeniusFiniteness.pMonomial]
    push_cast
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hac I, mul_comm]
  refine ⟨fun I => ⟨a I, haF I⟩, hPMonomialExpansion, fun b hb => ?_⟩
  have hind' : LinearIndependent (frobeniusImage p F) (pMonomial (p := p) (fun i => ((⟨s i, hsF i⟩ : F) : Ω))) := hind
  exact eq_of_sum_pMonomial_mul_pow_eq F (fun i => ⟨s i, hsF i⟩) hind' (fun I => ⟨a I, haF I⟩) b (hPMonomialExpansion.symm.trans hb)

theorem linearIndependent_pMonomial_and_spans_of_isPBasis (F : Subfield Ω) {n : ℕ} (t : Fin n → F) (ht : PBasisAndFrobeniusFiniteness.IsPBasis p t) :
    LinearIndependent (frobeniusImage p F) (pMonomial (p := p) (fun i => (t i : Ω))) ∧
      ∀ f ∈ F, f ∈ Submodule.span (frobeniusImage p F) (Set.range (pMonomial (p := p) (fun i => (t i : Ω)))) := by
  have hcoe : ∀ (c : (Fin n → Fin p) → F),
      ((∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t I * c I ^ p : F) : Ω) = ∑ I, pMonomial (p := p) (fun i => (t i : Ω)) I * (c I : Ω) ^ p := by
    intro c; simp [pMonomial, PBasisAndFrobeniusFiniteness.pMonomial]
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro c hc I
    choose a haF hac using fun I => mem_frobeniusImage.1 (c I).2
    let a' : (Fin n → Fin p) → F := fun I => ⟨a I, haF I⟩
    have h1 : (0 : F) = ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t I * a' I ^ p := by
      apply Subtype.ext; rw [hcoe]; simp only [a', hac, ZeroMemClass.coe_zero]; rw [← hc]; simp [subfield_smul_eq_mul, mul_comm]
    have h2 : (0 : F) = ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t I * (fun _ => (0 : F)) I ^ p := by
      simp [zero_pow hp.out.ne_zero]
    have := (ht 0).unique h1 h2
    have h3 : a' I = 0 := congrFun this I
    have h4 : a I = 0 := by have := congrArg Subtype.val h3; simpa [a'] using this
    apply Subtype.ext
    rw [← hac I, h4]; simp [zero_pow hp.out.ne_zero]
  · intro f hf
    obtain ⟨a, ha, -⟩ := ht ⟨f, hf⟩
    have h := congrArg (fun z : F => (z : Ω)) ha
    simp only [hcoe] at h
    rw [h]
    exact Submodule.sum_mem _ fun I _ => by
      rw [mul_comm]
      exact Submodule.smul_mem _ (⟨(a I : Ω) ^ p, pow_mem_frobeniusImage (a I).2⟩ : frobeniusImage p F) (Submodule.subset_span ⟨I, rfl⟩)

theorem card_le_of_linearIndependent_of_mem_span (K : Subfield Ω) {ι κ : Type} [Fintype ι] [Fintype κ] (x : ι → Ω) (y : κ → Ω)
    (hx : LinearIndependent K x) (hxy : ∀ i, x i ∈ Submodule.span K (Set.range y)) :
    Fintype.card ι ≤ Fintype.card κ ∧ Fintype.card ι ≤ (Set.range y).finrank K := by
  set V := Submodule.span K (Set.range y)
  have : Module.Finite K V := Module.Finite.span_of_finite K (Set.finite_range y)
  let x' : ι → V := fun i => ⟨x i, hxy i⟩
  have hx' : LinearIndependent K x' := LinearIndependent.of_comp V.subtype (by exact hx)
  have h1 := hx'.fintype_card_le_finrank
  have h2 := finrank_range_le_card (R := K) y
  exact ⟨h1.trans h2, h1⟩

theorem linearIndependent_of_card_le_of_mem_span (K : Subfield Ω) {ι κ : Type} [Fintype ι] [Fintype κ] (x : ι → Ω) (y : κ → Ω)
    (hx : LinearIndependent K x) (hxy : ∀ i, x i ∈ Submodule.span K (Set.range y))
    (hc : Fintype.card κ ≤ Fintype.card ι) : LinearIndependent K y := by
  obtain ⟨-, h1⟩ := card_le_of_linearIndependent_of_mem_span K x y hx hxy
  have h2 := finrank_range_le_card (R := K) y
  rw [linearIndependent_iff_card_eq_finrank_span]
  omega

theorem mem_adjoin_of_mem_span_pMonomial (K : Subfield Ω) {j : ℕ} (s : Fin j → Ω) {x : Ω}
    (hx : x ∈ Submodule.span K (Set.range (pMonomial (p := p) s))) : x ∈ IntermediateField.adjoin K (Set.range s) := by
  have : Submodule.span K (Set.range (pMonomial (p := p) s)) ≤
      Subalgebra.toSubmodule (IntermediateField.adjoin K (Set.range s)).toSubalgebra := by
    rw [Submodule.span_le]
    rintro _ ⟨I, rfl⟩
    exact (prod_mem fun k _ => pow_mem (IntermediateField.subset_adjoin K (Set.range s) (Set.mem_range_self k)) _ :
      _ ∈ IntermediateField.adjoin K (Set.range s))
  exact this hx

theorem mem_span_pMonomial_cons_of_mem_closure_union (K l : Subfield Ω) (hlK : ∀ x ∈ l, x ^ p ∈ K) {m : ℕ} (b : Fin m → l) (hb : PBasisAndFrobeniusFiniteness.IsPBasis p b)
    (U : Ω) (hU : U ^ p ∈ K) :
    ∀ x ∈ Subfield.closure ((l : Set Ω) ∪ {U}),
      x ∈ Submodule.span K (Set.range (pMonomial (p := p) (Fin.cons U (fun i => (b i : Ω)) : Fin (m + 1) → Ω))) := by
  set g : Fin (m + 1) → Ω := Fin.cons U (fun i => (b i : Ω))
  have hg : ∀ i, g i ^ p ∈ K := fun i => Fin.cases hU (fun i => hlK _ (b i).2) i
  set E := IntermediateField.adjoin K (Set.range g)
  have hl : ∀ x ∈ l, x ∈ E := by
    intro x hx
    obtain ⟨a, ha, -⟩ := hb ⟨x, hx⟩
    have h := congrArg (fun z : l => (z : Ω)) ha
    simp only at h
    apply mem_adjoin_of_mem_span_pMonomial (p := p) K g
    apply span_pMonomial_le_span_pMonomial_cons K U
    rw [h]; push_cast
    exact Submodule.sum_mem _ fun I _ => by
      rw [mul_comm]
      exact Submodule.smul_mem _ (⟨(a I : Ω) ^ p, hlK _ (a I).2⟩ : K)
        (Submodule.subset_span ⟨I, by simp [pMonomial, PBasisAndFrobeniusFiniteness.pMonomial]⟩)
  have hcl : Subfield.closure ((l : Set Ω) ∪ {U}) ≤ E.toSubfield := by
    rw [Subfield.closure_le]
    rintro x (hx | hx)
    · exact hl x hx
    · rw [Set.mem_singleton_iff.1 hx]
      exact IntermediateField.subset_adjoin K (Set.range g) ⟨0, rfl⟩
  intro x hx
  exact mem_span_pMonomial_of_mem_adjoin K g hg x (hcl hx)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan

open scoped NNReal
open Polynomial

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

def valuationClosure (l : Subfield Ω) : Subfield Ω where
  carrier := {x | ∀ ε : ℝ≥0, 0 < ε → ∃ c ∈ l, w (x - c) < ε}
  zero_mem' := fun ε hε => ⟨0, zero_mem _, by simpa using hε⟩
  one_mem' := fun ε hε => ⟨1, one_mem _, by simpa using hε⟩
  add_mem' := by
    intro x y hx hy ε hε
    obtain ⟨c, hc, h1⟩ := hx ε hε
    obtain ⟨c', hc', h2⟩ := hy ε hε
    refine ⟨c + c', add_mem hc hc', ?_⟩
    have : x + y - (c + c') = (x - c) + (y - c') := by ring
    rw [this]
    exact lt_of_le_of_lt (w.map_add _ _) (max_lt h1 h2)
  neg_mem' := by
    intro x hx ε hε
    obtain ⟨c, hc, h1⟩ := hx ε hε
    refine ⟨-c, neg_mem hc, ?_⟩
    have : -x - -c = -(x - c) := by ring
    rw [this, Valuation.map_neg]; exact h1
  mul_mem' := by
    intro x y hx hy ε hε
    set B : ℝ≥0 := w x + w y + 1 with hB
    have hB0 : 0 < B := by positivity
    have hδ : 0 < min 1 (ε / B) := lt_min one_pos (div_pos hε hB0)
    obtain ⟨c, hc, h1⟩ := hx _ hδ
    obtain ⟨c', hc', h2⟩ := hy _ hδ
    refine ⟨c * c', mul_mem hc hc', ?_⟩
    have hc'B : w c' ≤ B := by
      have : c' = y - (y - c') := by ring
      rw [this]
      refine (w.map_sub _ _).trans (max_le ?_ ?_)
      · rw [hB]; exact le_add_self.trans le_self_add
      · exact (le_of_lt (lt_of_lt_of_le h2 (min_le_left _ _))).trans (by rw [hB]; exact le_add_self)
    have hxB : w x ≤ B := by rw [hB, add_assoc]; exact le_self_add
    have e1 : (ε / B) * B = ε := div_mul_cancel₀ ε hB0.ne'
    have : x * y - c * c' = x * (y - c') + (x - c) * c' := by ring
    rw [this]
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ ?_)
    · rw [Valuation.map_mul]
      calc w x * w (y - c') ≤ B * w (y - c') := mul_le_mul_of_nonneg_right hxB zero_le
        _ < B * (ε / B) := mul_lt_mul_of_pos_left (lt_of_lt_of_le h2 (min_le_right _ _)) hB0
        _ = ε := by rw [mul_comm]; exact e1
    · rw [Valuation.map_mul]
      calc w (x - c) * w c' ≤ w (x - c) * B := mul_le_mul_of_nonneg_left hc'B zero_le
        _ < (ε / B) * B := mul_lt_mul_of_pos_right (lt_of_lt_of_le h1 (min_le_right _ _)) hB0
        _ = ε := e1
  inv_mem' := by
    intro x hx ε hε
    by_cases hx0 : x = 0
    · exact ⟨0, zero_mem _, by simpa [hx0] using hε⟩
    have hw : 0 < w x := by rw [pos_iff_ne_zero]; exact (Valuation.ne_zero_iff w).2 hx0
    have hδ : 0 < min (w x) (ε * w x * w x) := lt_min hw (by positivity)
    obtain ⟨c, hc, h1⟩ := hx _ hδ
    have hwc : w c = w x := by
      have : w (c - x) < w x := by
        rw [← Valuation.map_neg, neg_sub]; exact lt_of_lt_of_le h1 (min_le_left _ _)
      exact Valuation.map_eq_of_sub_lt w this
    have hc0 : c ≠ 0 := by
      intro h; rw [h, Valuation.map_zero] at hwc; exact hw.ne' hwc.symm
    refine ⟨c⁻¹, inv_mem hc, ?_⟩
    rw [inv_sub_inv hx0 hc0, Valuation.map_div, Valuation.map_mul, hwc, ← Valuation.map_neg, neg_sub]
    rw [div_lt_iff₀ (by positivity)]
    calc w (x - c) < ε * w x * w x := lt_of_lt_of_le h1 (min_le_right _ _)
      _ = ε * (w x * w x) := by ring

theorem mem_valuationClosure {l : Subfield Ω} {x : Ω} : x ∈ valuationClosure w l ↔ ∀ ε : ℝ≥0, 0 < ε → ∃ c ∈ l, w (x - c) < ε := ⟨fun h => h, fun h => h⟩

theorem le_valuationClosure (l : Subfield Ω) : l ≤ valuationClosure w l := fun x hx => (mem_valuationClosure w).2 fun ε hε => ⟨x, hx, by simpa using hε⟩

theorem isClosedForValuation_valuationClosure (l : Subfield Ω) : IsClosedForValuation w (valuationClosure w l : Set Ω) := by
  intro f hf
  rw [SetLike.mem_coe, mem_valuationClosure]
  intro ε hε
  obtain ⟨g, hg, h1⟩ := hf ε hε
  obtain ⟨c, hc, h2⟩ := (mem_valuationClosure w).1 hg ε hε
  refine ⟨c, hc, ?_⟩
  have : f - c = (f - g) + (g - c) := by ring
  rw [this]; exact lt_of_le_of_lt (w.map_add _ _) (max_lt h1 h2)

theorem valuationClosure_le (l F : Subfield Ω) (hlF : l ≤ F) (hF : IsClosedForValuation w (F : Set Ω)) : valuationClosure w l ≤ F := by
  intro x hx; apply hF; intro ε hε
  obtain ⟨c, hc, h⟩ := (mem_valuationClosure w).1 hx ε hε; exact ⟨c, hlF hc, h⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan

open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

def TendsToZero (r : ℕ → ℝ≥0) : Prop := ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ n ≥ N, r n < ε

noncomputable def invSucc (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0) + 1)

theorem invSucc_pos (n : ℕ) : 0 < invSucc n := by unfold invSucc; positivity

theorem invSucc_le_one (n : ℕ) : invSucc n ≤ 1 := by
  unfold invSucc
  rw [div_le_one (by positivity)]
  exact le_add_of_nonneg_left zero_le'

theorem tendsToZero_invSucc : TendsToZero invSucc := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn => ?_⟩
  unfold invSucc
  rw [div_lt_iff₀ (by positivity)]
  have h1 : 1 / ε < (n : ℝ≥0) + 1 :=
    lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
  have := (div_lt_iff₀ hε).1 h1
  rwa [mul_comm] at this

theorem tendsToZero_mul_const (r : ℕ → ℝ≥0) (hr : TendsToZero r) (c : ℝ≥0) : TendsToZero (fun n => r n * c) := by
  intro ε hε
  by_cases hc : c = 0
  · exact ⟨0, fun n _ => by simp [hc, hε]⟩
  obtain ⟨N, hN⟩ := hr (ε / c) (div_pos hε (pos_iff_ne_zero.2 hc))
  exact ⟨N, fun n hn => (lt_div_iff₀ (pos_iff_ne_zero.2 hc)).1 (hN n hn)⟩

theorem eq_zero_of_le_of_tendsToZero (r : ℕ → ℝ≥0) (hr : TendsToZero r) (a : ℝ≥0) (h : ∀ n, a ≤ r n) : a = 0 := by
  by_contra ha
  obtain ⟨N, hN⟩ := hr a (pos_iff_ne_zero.2 ha)
  exact absurd (hN N le_rfl) (not_lt.2 (h N))

theorem valuation_sub_le_max_sub (a b c : Ω) : w (a - c) ≤ max (w (a - b)) (w (b - c)) := by
  have := w.map_add (a - b) (b - c)
  rwa [sub_add_sub_cancel] at this

theorem exists_limit_of_tendsToZero_bound (hΩ : ThickLocalUniformization.IsCompleteValuation w) (x : ℕ → Ω) (r : ℕ → ℝ≥0) (hr : TendsToZero r)
    (hx : ∀ n m, w (x n - x m) ≤ max (r n) (r m)) :
    ∃ y, ∀ n, w (x n - y) ≤ r n := by
  obtain ⟨y, hy⟩ := hΩ x (fun ε hε => by
    obtain ⟨N, hN⟩ := hr ε hε
    exact ⟨N, fun m hm n hn => lt_of_le_of_lt (hx m n) (max_lt (hN m hm) (hN n hn))⟩)
  refine ⟨y, fun n => ?_⟩
  by_contra h
  push Not at h
  have he : 0 < w (x n - y) := lt_of_le_of_lt zero_le' h
  obtain ⟨N, hN⟩ := hy _ he
  obtain ⟨N', hN'⟩ := hr _ he
  have h1 := valuation_sub_le_max_sub w (x n) (x (max N N')) y
  have h2 := hx n (max N N')
  have h3 := hN (max N N') (le_max_left _ _)
  have h4 := hN' (max N N') (le_max_right _ _)
  exact lt_irrefl _ (lt_of_le_of_lt h1 (max_lt (lt_of_le_of_lt h2 (max_lt h h4)) h3))

theorem mem_of_tendsto_of_isClosedForValuation {S : Set Ω} (hS : IsClosedForValuation w S) (x : ℕ → Ω) (hxS : ∀ n, x n ∈ S) (y : Ω) (r : ℕ → ℝ≥0)
    (hr : TendsToZero r) (hxy : ∀ n, w (x n - y) ≤ r n) : y ∈ S := by
  refine hS y (fun ε hε => ?_)
  obtain ⟨N, hN⟩ := hr ε hε
  exact ⟨x N, hxS N, by rw [Valuation.map_sub_swap]; exact lt_of_le_of_lt (hxy N) (hN N le_rfl)⟩

section
variable (p : ℕ) [hp : Fact p.Prime] [CharP Ω p]

theorem isClosedForValuation_map_frobenius (hΩ : ThickLocalUniformization.IsCompleteValuation w) (F : Subfield Ω) (hF : IsClosedForValuation w (F : Set Ω)) :
    IsClosedForValuation w ((F.map (@frobenius Ω _ p (ExpChar.prime Fact.out)) : Subfield Ω) : Set Ω) := by
  intro f hf
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hex : ∀ n : ℕ, ∃ y ∈ F, w (f - y ^ p) < invSucc n ^ p := fun n => by
    obtain ⟨z, hz, hzf⟩ := hf (invSucc n ^ p) (pow_pos (invSucc_pos n) _)
    obtain ⟨y, hy, rfl⟩ := Subfield.mem_map.1 hz
    exact ⟨y, hy, by simpa [frobenius_def] using hzf⟩
  choose g hgF hg using hex
  have hcau : ∀ n m, w (g n - g m) ≤ max (invSucc n) (invSucc m) := by
    intro n m
    have h1 : w (g n - g m) ^ p = w (g n ^ p - g m ^ p) := by
      rw [← map_pow, sub_pow_char]
    have h2 : w (g n ^ p - g m ^ p) ≤ max (w (g n ^ p - f)) (w (f - g m ^ p)) := valuation_sub_le_max_sub w _ _ _
    rw [Valuation.map_sub_swap w (g n ^ p) f] at h2
    have h3 : w (g n - g m) ^ p ≤ (max (invSucc n) (invSucc m)) ^ p := by
      rw [h1]
      refine le_trans h2 (max_le ?_ ?_)
      · exact le_trans (le_of_lt (hg n)) (pow_le_pow_left₀ zero_le' (le_max_left _ _) _)
      · exact le_trans (le_of_lt (hg m)) (pow_le_pow_left₀ zero_le' (le_max_right _ _) _)
    exact (pow_le_pow_iff_left₀ zero_le' zero_le' hp0).1 h3
  obtain ⟨y, hy⟩ := exists_limit_of_tendsToZero_bound w hΩ g invSucc tendsToZero_invSucc hcau
  have hyF : y ∈ F := mem_of_tendsto_of_isClosedForValuation w hF g hgF y invSucc tendsToZero_invSucc hy
  refine Subfield.mem_map.2 ⟨y, hyF, ?_⟩
  rw [frobenius_def]
  have h0 : w (y ^ p - f) = 0 := by
    refine eq_zero_of_le_of_tendsToZero invSucc tendsToZero_invSucc _ (fun n => ?_)
    have h1 := valuation_sub_le_max_sub w (y ^ p) (g n ^ p) f
    have h2 : w (y ^ p - g n ^ p) = w (g n - y) ^ p := by
      rw [← sub_pow_char, map_pow, Valuation.map_sub_swap]
    have h3 : w (g n - y) ^ p ≤ invSucc n := le_trans (pow_le_pow_left₀ zero_le' (hy n) _)
      (pow_le_of_le_one zero_le' (invSucc_le_one n) hp0)
    have h4 : w (g n ^ p - f) ≤ invSucc n := by
      rw [Valuation.map_sub_swap]
      exact le_trans (le_of_lt (hg n)) (pow_le_of_le_one zero_le' (invSucc_le_one n) hp0)
    rw [h2] at h1
    exact le_trans h1 (max_le h3 h4)
  exact sub_eq_zero.1 ((Valuation.zero_iff w).1 h0)

end

section
variable (K : Subfield Ω)

theorem smul_eq_coe_mul (a : K) (x : Ω) : a • x = (a : Ω) * x := by
  rw [Subfield.smul_def, smul_eq_mul]

theorem isClosedForValuation_span_and_exists_coeff_bound (hΩ : ThickLocalUniformization.IsCompleteValuation w) (hK : IsClosedForValuation w (K : Set Ω)) :
    ∀ (d : ℕ) (v : Fin d → Ω), LinearIndependent K v →
      IsClosedForValuation w (Submodule.span K (Set.range v) : Set Ω) ∧
      ∃ C : ℝ≥0, 0 < C ∧ ∀ (c : Fin d → K) (i : Fin d), C * w (c i) ≤ w (∑ j, c j • v j) := by
  intro d
  induction d with
  | zero =>
    intro v _
    refine ⟨?_, 1, one_pos, fun c i => i.elim0⟩
    intro f hf
    have hf0 : f = 0 := by
      by_contra h
      obtain ⟨g, hg, hlt⟩ := hf (w f) ((Valuation.pos_iff w).2 h)
      have hg0 : g = 0 := by
        have : Set.range v = ∅ := Set.range_eq_empty v
        rw [this, Submodule.span_empty] at hg
        exact (Submodule.mem_bot K).1 hg
      rw [hg0, sub_zero] at hlt
      exact lt_irrefl _ hlt
    rw [hf0]
    exact Submodule.zero_mem _
  | succ d ih =>
    intro v hv
    rw [linearIndependent_finSucc] at hv
    obtain ⟨hvt, hv0⟩ := hv
    obtain ⟨hWc, C', hC', hC'b⟩ := ih (Fin.tail v) hvt
    set W := Submodule.span K (Set.range (Fin.tail v)) with hWdef
    have hδ : ∃ δ : ℝ≥0, 0 < δ ∧ ∀ y ∈ W, δ ≤ w (v 0 - y) := by
      by_contra h
      push Not at h
      exact hv0 (hWc _ (fun ε hε => by
        obtain ⟨y, hy, hlt⟩ := h ε hε
        exact ⟨y, hy, hlt⟩))
    obtain ⟨δ, hδ0, hδ⟩ := hδ
    have key : ∀ (a : K) (y : Ω), y ∈ W → δ * w (a : Ω) ≤ w (a • v 0 + y) := by
      intro a y hy
      by_cases ha : (a : Ω) = 0
      · rw [ha, map_zero, mul_zero]; exact zero_le'
      have hmem : -((a⁻¹ : K) • y) ∈ W := W.neg_mem (W.smul_mem _ hy)
      have h1 := hδ _ hmem
      have h2 : a • v 0 + y = (a : Ω) * (v 0 - -((a⁻¹ : K) • y)) := by
        rw [smul_eq_coe_mul, smul_eq_coe_mul]
        simp only [sub_neg_eq_add]
        rw [mul_add, ← mul_assoc, show (a : Ω) * ((a⁻¹ : K) : Ω) = 1 by simp [ha], one_mul]
      rw [h2, map_mul, mul_comm δ]
      exact mul_le_mul_right h1 _
    have hrange : Set.range v = insert (v 0) (Set.range (Fin.tail v)) := Fin.range_fin_succ v
    refine ⟨?_, ?_⟩
    · intro f hf
      rw [hrange] at hf ⊢
      have hex : ∀ n : ℕ, ∃ a : K, ∃ y ∈ W, w (f - (a • v 0 + y)) < invSucc n := fun n => by
        obtain ⟨x, hx, hlt⟩ := hf (invSucc n) (invSucc_pos n)
        obtain ⟨a, y, hy, rfl⟩ := Submodule.mem_span_insert.1 hx
        exact ⟨a, y, hy, hlt⟩
      choose a y hyW hxy using hex
      set r : ℕ → ℝ≥0 := fun n => invSucc n * δ⁻¹ with hr
      have hr0 : TendsToZero r := tendsToZero_mul_const invSucc tendsToZero_invSucc _
      have hcau : ∀ n m, w ((a n : Ω) - a m) ≤ max (r n) (r m) := by
        intro n m
        have h1 := key (a n - a m) (y n - y m) (W.sub_mem (hyW n) (hyW m))
        have h2 : (a n - a m) • v 0 + (y n - y m) = (a n • v 0 + y n) - (a m • v 0 + y m) := by
          rw [sub_smul]; ring
        rw [h2] at h1
        have h3 := valuation_sub_le_max_sub w (a n • v 0 + y n) f (a m • v 0 + y m)
        rw [Valuation.map_sub_swap w _ f] at h3
        have h4 : δ * w ((a n : Ω) - a m) ≤ max (invSucc n) (invSucc m) := by
          have := le_trans h1 h3
          push_cast at this
          exact le_trans this (max_le_max (le_of_lt (hxy n)) (le_of_lt (hxy m)))
        rcases le_total (invSucc n) (invSucc m) with h | h
        · rw [max_eq_right h] at h4
          refine le_trans ?_ (le_max_right _ _)
          show w ((a n : Ω) - a m) ≤ invSucc m * δ⁻¹
          rw [← div_eq_mul_inv, le_div_iff₀ hδ0, mul_comm]; exact h4
        · rw [max_eq_left h] at h4
          refine le_trans ?_ (le_max_left _ _)
          show w ((a n : Ω) - a m) ≤ invSucc n * δ⁻¹
          rw [← div_eq_mul_inv, le_div_iff₀ hδ0, mul_comm]; exact h4
      obtain ⟨α, hα⟩ := exists_limit_of_tendsToZero_bound w hΩ (fun n => (a n : Ω)) r hr0 hcau
      have hαK : α ∈ K := mem_of_tendsto_of_isClosedForValuation w hK _ (fun n => (a n).2) α r hr0 hα
      set αK : K := ⟨α, hαK⟩
      have hlim : f - αK • v 0 ∈ W := by
        refine mem_of_tendsto_of_isClosedForValuation w hWc y hyW _ (fun n => max (invSucc n) (r n * w (v 0)))
          (fun ε hε => ?_) (fun n => ?_)
        · obtain ⟨N1, hN1⟩ := tendsToZero_invSucc ε hε
          obtain ⟨N2, hN2⟩ := tendsToZero_mul_const r hr0 (w (v 0)) ε hε
          exact ⟨max N1 N2, fun n hn => max_lt (hN1 n (le_of_max_le_left hn)) (hN2 n (le_of_max_le_right hn))⟩
        · have h1 : y n - (f - αK • v 0) = (α - (a n : Ω)) * v 0 - (f - (a n • v 0 + y n)) := by
            rw [smul_eq_coe_mul, smul_eq_coe_mul]; ring
          rw [h1]
          refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_)
          · rw [map_mul, Valuation.map_sub_swap]
            exact le_trans (mul_le_mul_left (hα n) _) (le_max_right _ _)
          · exact le_trans (le_of_lt (hxy n)) (le_max_left _ _)
      exact Submodule.mem_span_insert.2 ⟨αK, _, hlim, by abel⟩
    · set M : ℝ≥0 := max 1 (w (v 0) / δ) with hM
      have hM1 : 1 ≤ M := le_max_left _ _
      have hM0 : 0 < M := lt_of_lt_of_le one_pos hM1
      refine ⟨min δ (C' / M), lt_min hδ0 (div_pos hC' hM0), fun c i => ?_⟩
      rw [Fin.sum_univ_succ]
      set y := ∑ j : Fin d, c j.succ • v j.succ with hy
      have hyW : y ∈ W := Submodule.sum_mem _ (fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
      have hk := key (c 0) y hyW
      have hc0 : w (c 0 : Ω) ≤ w (c 0 • v 0 + y) / δ := by
        rw [le_div_iff₀ hδ0, mul_comm]; exact hk
      have hyb : w y ≤ w (c 0 • v 0 + y) * M := by
        have h1 : w y ≤ max (w (c 0 • v 0 + y)) (w (c 0 • v 0)) := by
          have := Valuation.map_sub w (c 0 • v 0 + y) (c 0 • v 0)
          rwa [add_sub_cancel_left] at this
        refine le_trans h1 (max_le ?_ ?_)
        · exact le_mul_of_one_le_right zero_le' hM1
        · rw [smul_eq_coe_mul, map_mul]
          calc w (c 0 : Ω) * w (v 0) ≤ w (c 0 • v 0 + y) / δ * w (v 0) := mul_le_mul_left hc0 _
            _ = w (c 0 • v 0 + y) * (w (v 0) / δ) := by rw [div_mul_eq_mul_div, mul_div_assoc]
            _ ≤ w (c 0 • v 0 + y) * M := mul_le_mul_right (le_max_right _ _) _
      refine Fin.cases ?_ (fun j => ?_) i
      · exact le_trans (mul_le_mul_left (min_le_left _ _) _) hk
      · have h1 := hC'b (fun j => c j.succ) j
        have h2 : C' * w (c j.succ : Ω) ≤ w (c 0 • v 0 + y) * M := le_trans h1 hyb
        calc min δ (C' / M) * w (c j.succ : Ω) ≤ C' / M * w (c j.succ : Ω) :=
              mul_le_mul_left (min_le_right _ _) _
          _ = C' * w (c j.succ : Ω) / M := by rw [div_mul_eq_mul_div]
          _ ≤ w (c 0 • v 0 + y) := by rw [div_le_iff₀ hM0]; exact h2

theorem isClosedForValuation_span (hΩ : ThickLocalUniformization.IsCompleteValuation w) (hK : IsClosedForValuation w (K : Set Ω)) {ι : Type*} [Finite ι]
    (v : ι → Ω) : IsClosedForValuation w (Submodule.span K (Set.range v) : Set Ω) := by
  obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent K (Set.range v)
  have hfin : b.Finite := (Set.finite_range v).subset hbs
  haveI := hfin.fintype
  set e := Fintype.equivFin b
  have hli' : LinearIndependent K (fun i => ((e.symm i : b) : Ω)) := hli.comp e.symm e.symm.injective
  have hr : Set.range (fun i => ((e.symm i : b) : Ω)) = b := by
    ext x; constructor
    · rintro ⟨i, rfl⟩; exact (e.symm i).2
    · intro hx; exact ⟨e ⟨x, hx⟩, by simp⟩
  rw [← hspan, ← hr]
  exact (isClosedForValuation_span_and_exists_coeff_bound w K hΩ hK _ _ hli').1

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan

open scoped NNReal
open Polynomial

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan

section
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

theorem mem_span_of_inValuationClosure (hΩ : ThickLocalUniformization.IsCompleteValuation w) (K : Subfield Ω) (hK : IsClosedForValuation w (K : Set Ω)) {ι : Type}
    [Finite ι] (y : ι → Ω) (A S : Set Ω) (hAS : ThickLocalUniformization.InValuationClosure w A S)
    (hS : ∀ x ∈ S, x ∈ Submodule.span K (Set.range y)) : ∀ a ∈ A, a ∈ Submodule.span K (Set.range y) :=
  fun a ha => isClosedForValuation_span w K hΩ hK y a (fun ε hε => by
    obtain ⟨b, hb, h⟩ := hAS a ha ε hε
    exact ⟨b, hS b hb, h⟩)

theorem isClosedForValuation_frobeniusImage (hΩ : ThickLocalUniformization.IsCompleteValuation w) (F : Subfield Ω) (hF : IsClosedForValuation w (F : Set Ω)) :
    IsClosedForValuation w (frobeniusImage p F : Set Ω) := isClosedForValuation_map_frobenius w p hΩ F hF

theorem mem_span_pMonomial_of_isPBasis (K M : Subfield Ω) (hMK : ∀ x ∈ M, x ^ p ∈ K) {m : ℕ} (t : Fin m → M)
    (ht : PBasisAndFrobeniusFiniteness.IsPBasis p t) : ∀ x ∈ (M : Set Ω), x ∈ Submodule.span K (Set.range (pMonomial (p := p) (fun i => (t i : Ω)))) := by
  intro x hx
  obtain ⟨a, ha, -⟩ := ht ⟨x, hx⟩
  have h := congrArg (fun z : M => (z : Ω)) ha
  simp only at h
  rw [h]; push_cast
  exact Submodule.sum_mem _ fun I _ => by
    rw [mul_comm]
    exact Submodule.smul_mem _ (⟨(a I : Ω) ^ p, hMK _ (a I).2⟩ : K)
      (Submodule.subset_span ⟨I, by simp [pMonomial, PBasisAndFrobeniusFiniteness.pMonomial]⟩)

theorem frobeniusImage_mono {A B : Subfield Ω} (h : A ≤ B) : frobeniusImage p A ≤ frobeniusImage p B := by
  intro x hx; obtain ⟨y, hy, rfl⟩ := mem_frobeniusImage.1 hx; exact pow_mem_frobeniusImage (h hy)

theorem pMonomial_mem {F : Subfield Ω} {j : ℕ} (t : Fin j → F) (I : Fin j → Fin p) : pMonomial (p := p) (fun i => (t i : Ω)) I ∈ F :=
  prod_mem fun i _ => pow_mem (t i).2 _

theorem le_of_card_fun_fin_le {n m : ℕ} (h : Fintype.card (Fin n → Fin p) ≤ Fintype.card (Fin m → Fin p)) : n ≤ m := by
  simp only [Fintype.card_fun, Fintype.card_fin] at h
  exact (Nat.pow_le_pow_iff_right hp.out.one_lt).1 h

theorem mem_span_pow_of_mem_adjoin (L : Subfield Ω) (U : Ω) (hint : IsIntegral L U) :
    ∀ z ∈ IntermediateField.adjoin L {U},
      z ∈ Submodule.span L (Set.range fun i : Fin (minpoly L U).natDegree => U ^ (i : ℕ)) := by
  intro z hz
  have h1 := (IntermediateField.adjoin.powerBasis hint).basis.sum_repr ⟨z, hz⟩
  have h2 := congrArg (fun y : IntermediateField.adjoin L {U} => (y : Ω)) h1
  simp only [IntermediateField.coe_sum] at h2
  rw [← h2]
  refine Submodule.sum_mem _ fun i _ => ?_
  have hb : ((IntermediateField.adjoin.powerBasis hint).basis i : Ω) = U ^ (i : ℕ) := by
    rw [PowerBasis.coe_basis]; simp
  rw [IntermediateField.coe_smul, hb]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end

variable (p : ℕ) [hp : Fact p.Prime]

theorem pDegree_le_of_dense : PDegreeLeOfDense.{u} p := by
  intro Ω _ _ w hΩ M F hMSubF hF hdense m hm
  obtain ⟨t, ht⟩ := hm
  have hM := mem_span_pMonomial_of_isPBasis (p := p) (frobeniusImage p F) M (fun x hx => pow_mem_frobeniusImage (hMSubF hx)) t ht
  have hF' := mem_span_of_inValuationClosure w hΩ (frobeniusImage p F) (isClosedForValuation_frobeniusImage w hΩ F hF) _ _ _ hdense hM
  exact exists_hasPDegree_le_of_span F (fun i => (t i : Ω)) (fun i => hMSubF (t i).2) hF'

theorem hasPDegree_le_add_one_of_dense_adjoin {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0) (hΩ : ThickLocalUniformization.IsCompleteValuation w)
    (l F : Subfield Ω) (U : Ω) (n m : ℕ) (hlF : l ≤ F) (hUF : U ∈ F) (hF : IsClosedForValuation w (F : Set Ω))
    (hdense : ThickLocalUniformization.InValuationClosure w (F : Set Ω) (Subfield.closure ((l : Set Ω) ∪ {U}) : Set Ω))
    (hn : PBasisAndFrobeniusFiniteness.HasPDegree p F n) (hm : PBasisAndFrobeniusFiniteness.HasPDegree p l m) : n ≤ m + 1 := by
  obtain ⟨tF, htF⟩ := hn
  obtain ⟨b, hb⟩ := hm
  have hS := mem_span_pMonomial_cons_of_mem_closure_union (p := p) (frobeniusImage p F) l (fun x hx => pow_mem_frobeniusImage (hlF hx)) b hb U (pow_mem_frobeniusImage hUF)
  have hF' := mem_span_of_inValuationClosure w hΩ (frobeniusImage p F) (isClosedForValuation_frobeniusImage w hΩ F hF) _ _ _ hdense hS
  have hind := (linearIndependent_pMonomial_and_spans_of_isPBasis F tF htF).1
  have hc := (card_le_of_linearIndependent_of_mem_span (frobeniusImage p F) _ _ hind (fun I => hF' _ (pMonomial_mem tF I))).1
  exact le_of_card_fun_fin_le hc

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan

open scoped NNReal
open Polynomial

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan

variable (p : ℕ) [hp : Fact p.Prime]

theorem le_of_hasPDegree_of_inValuationClosure_adjoin_isIntegral {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0) (hΩ : ThickLocalUniformization.IsCompleteValuation w)
    (l F : Subfield Ω) (U : Ω) (n m : ℕ) (hlF : l ≤ F) (hUF : U ∈ F) (hF : IsClosedForValuation w (F : Set Ω))
    (hdense : ThickLocalUniformization.InValuationClosure w (F : Set Ω) (Subfield.closure ((l : Set Ω) ∪ {U}) : Set Ω))
    (hn : PBasisAndFrobeniusFiniteness.HasPDegree p F n) (hm : PBasisAndFrobeniusFiniteness.HasPDegree p l m) (hint : IsIntegral (valuationClosure w l) U) : n ≤ m := by
  obtain ⟨tF, htF⟩ := hn
  obtain ⟨b, hb⟩ := hm
  set L := valuationClosure w l with hLdef
  have hLc : IsClosedForValuation w (L : Set Ω) := isClosedForValuation_valuationClosure w l
  have hLF : L ≤ F := valuationClosure_le w l F hlF hF
  set d := (minpoly L U).natDegree with hddef
  have hd : 0 < d := minpoly.natDegree_pos hint
  have hlU : ∀ x ∈ (Subfield.closure ((l : Set Ω) ∪ {U}) : Set Ω),
      x ∈ Submodule.span L (Set.range fun i : Fin d => U ^ (i : ℕ)) := by
    intro x hx
    apply mem_span_pow_of_mem_adjoin L U hint
    have : Subfield.closure ((l : Set Ω) ∪ {U}) ≤ (IntermediateField.adjoin L {U}).toSubfield := by
      rw [Subfield.closure_le]
      rintro y (hy | hy)
      · exact (IntermediateField.adjoin L {U}).algebraMap_mem (⟨y, le_valuationClosure w l hy⟩ : L)
      · rw [Set.mem_singleton_iff.1 hy]; exact IntermediateField.mem_adjoin_simple_self L U
    exact this hx
  have hF1 := mem_span_of_inValuationClosure w hΩ L hLc _ _ _ hdense hlU
  have hl2 := mem_span_pMonomial_of_isPBasis (p := p) (frobeniusImage p L) l (fun x hx => pow_mem_frobeniusImage (le_valuationClosure w l hx)) b hb
  have hL2 := mem_span_of_inValuationClosure w hΩ (frobeniusImage p L) (isClosedForValuation_frobeniusImage w hΩ L hLc) _ (L : Set Ω) _
    (fun a ha => (mem_valuationClosure w).1 ha) hl2
  set f : (Fin m → Fin p) × Fin d → Ω := fun q => pMonomial (p := p) (fun i => (b i : Ω)) q.1 * U ^ (q.2 : ℕ) with hf
  have hF3 : ∀ z ∈ (F : Set Ω), z ∈ Submodule.span (frobeniusImage p L) (Set.range f) := by
    intro z hz
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun L).1 (hF1 z hz)
    rw [← hc]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun (frobeniusImage p L)).1 (hL2 _ (c i).2)
    rw [subfield_smul_eq_mul, ← he, Finset.sum_mul]
    refine Submodule.sum_mem _ fun I _ => ?_
    rw [subfield_smul_eq_mul, mul_assoc, ← subfield_smul_eq_mul]
    exact Submodule.smul_mem _ (e I) (Submodule.subset_span ⟨(I, i), rfl⟩)
  set x : (Fin n → Fin p) × Fin d → Ω := fun q => pMonomial (p := p) (fun i => (tF i : Ω)) q.1 * (U ^ (q.2 : ℕ)) ^ p
    with hx
  have hxF : ∀ q, x q ∈ F := fun q => mul_mem (pMonomial_mem tF q.1) (pow_mem (pow_mem hUF _) _)
  have hindF := (linearIndependent_pMonomial_and_spans_of_isPBasis F tF htF).1
  have hliL := linearIndependent_pow (K := L) U
  have hxi : LinearIndependent (frobeniusImage p L) x := by
    rw [Fintype.linearIndependent_iff] at hindF hliL ⊢
    intro c hc q
    have hcF : ∀ J i, (c (J, i) : Ω) * (U ^ (i : ℕ)) ^ p ∈ frobeniusImage p F := fun J i =>
      mul_mem (frobeniusImage_mono hLF (c (J, i)).2) (pow_mem_frobeniusImage (pow_mem hUF _))
    let e : (Fin n → Fin p) → frobeniusImage p F := fun J =>
      ⟨∑ i, (c (J, i) : Ω) * (U ^ (i : ℕ)) ^ p, sum_mem fun i _ => hcF J i⟩
    have he : ∀ J, e J = 0 := hindF e (by
      rw [Fintype.sum_prod_type] at hc
      rw [← hc]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [subfield_smul_eq_mul]
      show (∑ i, (c (J, i) : Ω) * (U ^ (i : ℕ)) ^ p) * _ = _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [subfield_smul_eq_mul]; simp only [x]; ring)
    obtain ⟨J, i⟩ := q
    choose a haL hac using fun q => mem_frobeniusImage.1 (c q).2
    let a' : Fin d → L := fun i => ⟨a (J, i), haL (J, i)⟩
    have hsum : ∑ i, a' i • U ^ (i : ℕ) = 0 := by
      have h0 : (e J : Ω) = 0 := by rw [he J]; rfl
      have h1 : (∑ i, a' i • U ^ (i : ℕ)) ^ p = 0 := by
        rw [sum_pow_char, ← h0]
        show _ = ∑ i, (c (J, i) : Ω) * (U ^ (i : ℕ)) ^ p
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [subfield_smul_eq_mul, mul_pow]
        exact congrArg (· * _) (hac (J, i))
      exact (pow_eq_zero_iff hp.out.ne_zero).1 h1
    have h4 := hliL a' hsum i
    apply Subtype.ext
    rw [← hac (J, i)]
    have h5 : a (J, i) = 0 := by have := congrArg Subtype.val h4; simpa [a'] using this
    rw [h5]; simp [zero_pow hp.out.ne_zero]
  have hc := (card_le_of_linearIndependent_of_mem_span (frobeniusImage p L) x f hxi (fun q => hF3 _ (hxF q))).1
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hc
  have h6 := Nat.le_of_mul_le_mul_right hc hd
  exact (Nat.pow_le_pow_iff_right hp.out.one_lt).1 h6

theorem pDegree_eq_and_transcendental_of_dense : PDegreeEqAndTranscendentalOfDense.{u} p := by
  intro Ω _ _ w hΩ l F U n m hlF hUF hF hdense hn hm hmn
  have hle := hasPDegree_le_add_one_of_dense_adjoin p w hΩ l F U n m hlF hUF hF hdense hn hm
  refine ⟨by omega, fun P hP0 hPc hPU => ?_⟩
  have hlift : P ∈ Polynomial.lifts (valuationClosure w l).subtype := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    exact ⟨⟨P.coeff i, (mem_valuationClosure w).2 (hPc i)⟩, rfl⟩
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts P).1 hlift
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq; exact hP0 hq.symm
  have hal : IsAlgebraic (valuationClosure w l) U := by
    refine ⟨q, hq0, ?_⟩
    rw [aeval_def, ← eval_map]
    have : map (algebraMap (valuationClosure w l) Ω) q = P := hq
    rw [this]; exact hPU
  have := le_of_hasPDegree_of_inValuationClosure_adjoin_isIntegral p w hΩ l F U n m hlF hUF hF hdense hn hm hal.isIntegral
  omega

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan

open scoped NNReal
open Polynomial

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan

section
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

theorem isThick_comap_of_linearIndependent_pMonomial (hΩ : ThickLocalUniformization.IsCompleteValuation w) (K0 : Subfield Ω) (hK0 : IsClosedForValuation w (K0 : Set Ω))
    (M : Subfield Ω) (hMK : ∀ x ∈ M, x ^ p ∈ K0) {j : ℕ} (t : Fin j → M) (ht : PBasisAndFrobeniusFiniteness.IsPBasis p t)
    (hind : LinearIndependent K0 (pMonomial (p := p) (fun i => (t i : Ω)))) : ThickLocalUniformization.IsThick p (w.comap M.subtype) := by
  set e := Fintype.equivFin (Fin j → Fin p)
  have hind' : LinearIndependent K0 (fun k => pMonomial (p := p) (fun i => (t i : Ω)) (e.symm k)) :=
    hind.comp e.symm e.symm.injective
  obtain ⟨-, C, hC, hbd⟩ := isClosedForValuation_span_and_exists_coeff_bound w K0 hΩ hK0 _ _ hind'
  refine Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.isThick_of_components p (w.comap M.subtype) t ht C hC ?_
  intro a I
  have h := hbd (fun k => ⟨((a (e.symm k)) : Ω) ^ p, hMK _ (a (e.symm k)).2⟩) (e I)
  simp only [Valuation.comap_apply, Subfield.coe_subtype]
  have hs : (∑ k, (⟨((a (e.symm k)) : Ω) ^ p, hMK _ (a (e.symm k)).2⟩ : K0) •
      pMonomial (p := p) (fun i => (t i : Ω)) (e.symm k)) =
      ((∑ J, (∏ i, t i ^ (J i : ℕ)) * a J ^ p : M) : Ω) := by
    simp only [subfield_smul_eq_mul]
    rw [e.symm.sum_comp (fun J => ((a J : Ω)) ^ p * pMonomial (p := p) (fun i => (t i : Ω)) J)]
    push_cast
    refine Finset.sum_congr rfl fun J _ => ?_
    simp [pMonomial, PBasisAndFrobeniusFiniteness.pMonomial, mul_comm]
  rw [← hs, ← Valuation.map_pow]
  simpa using h

end

variable (p : ℕ) [hp : Fact p.Prime]

theorem thick_of_dense_adjoin : ThickOfDenseAdjoin.{u} p := by
  intro Ω _ _ w hΩ l F U n m hlF hUF hF hdense hn hm hmn
  obtain ⟨tF, htF⟩ := hn
  obtain ⟨b, hb⟩ := hm
  have hindF := (linearIndependent_pMonomial_and_spans_of_isPBasis F tF htF).1
  have hFpF := isClosedForValuation_frobeniusImage w hΩ F hF
  set L := valuationClosure w l with hL
  have hLc : IsClosedForValuation w (L : Set Ω) := isClosedForValuation_valuationClosure w l
  have hlL : l ≤ L := le_valuationClosure w l
  have hLF : L ≤ F := valuationClosure_le w l F hlF hF
  have hK0 := isClosedForValuation_frobeniusImage w hΩ L hLc
  have hLspan := mem_span_of_inValuationClosure w hΩ (frobeniusImage p L) hK0 (pMonomial (p := p) (fun i => (b i : Ω))) (L : Set Ω) (l : Set Ω)
    (fun a ha ε hε => (mem_valuationClosure w).1 ha ε hε)
    (mem_span_pMonomial_of_isPBasis (frobeniusImage p L) l (fun x hx => pow_mem_frobeniusImage (hlL hx)) b hb)
  obtain ⟨j, hjm, hj⟩ := exists_hasPDegree_le_of_span L (fun i => (b i : Ω)) (fun i => hlL (b i).2) hLspan
  obtain ⟨s, hs⟩ := hj
  have hS := mem_span_pMonomial_cons_of_mem_closure_union (p := p) (frobeniusImage p F) L (fun x hx => pow_mem_frobeniusImage (hLF hx)) s hs U (pow_mem_frobeniusImage hUF)
  have hdense' : ThickLocalUniformization.InValuationClosure w (F : Set Ω) (Subfield.closure ((L : Set Ω) ∪ {U}) : Set Ω) := by
    intro a ha ε hε
    obtain ⟨c, hc, h⟩ := hdense a ha ε hε
    exact ⟨c, Subfield.closure_mono (Set.union_subset_union_left _ hlL) hc, h⟩
  have hF' := mem_span_of_inValuationClosure w hΩ (frobeniusImage p F) hFpF _ _ _ hdense' hS
  have hnj := le_of_card_fun_fin_le (p := p) (card_le_of_linearIndependent_of_mem_span (frobeniusImage p F) _ _ hindF (fun I => hF' _ (pMonomial_mem tF I))).1
  have hindb : LinearIndependent (frobeniusImage p L) (pMonomial (p := p) (fun i => (b i : Ω))) := by
    refine linearIndependent_of_card_le_of_mem_span (frobeniusImage p L) _ _ (linearIndependent_pMonomial_and_spans_of_isPBasis L s hs).1 (fun I => hLspan _ (pMonomial_mem s I)) ?_
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_le_pow_right hp.out.pos (by omega)
  refine ⟨isThick_comap_of_linearIndependent_pMonomial w hΩ (frobeniusImage p L) hK0 l (fun x hx => pow_mem_frobeniusImage (hlL hx)) b hb hindb, ?_⟩
  set lU := Subfield.closure ((l : Set Ω) ∪ {U}) with hlU
  have hlUF : lU ≤ F := by
    rw [hlU, Subfield.closure_le]
    rintro x (hx | hx)
    · exact hlF hx
    · rw [Set.mem_singleton_iff.1 hx]; exact hUF
  have hUlU : U ∈ lU := Subfield.subset_closure (Or.inr rfl)
  have hllU : ∀ x ∈ l, x ∈ lU := fun x hx => Subfield.subset_closure (Or.inl hx)
  have hsp := mem_span_pMonomial_cons_of_mem_closure_union (p := p) (frobeniusImage p lU) l (fun x hx => pow_mem_frobeniusImage (hllU x hx)) b hb U (pow_mem_frobeniusImage hUlU)
  obtain ⟨k, hkm, hk⟩ := exists_hasPDegree_le_of_span lU (Fin.cons U (fun i => (b i : Ω)) : Fin (m + 1) → Ω)
    (fun i => Fin.cases hUlU (fun i => hllU _ (b i).2) i) hsp
  obtain ⟨r, hr⟩ := hk
  have hlU2 := mem_span_pMonomial_of_isPBasis (frobeniusImage p F) lU (fun x hx => pow_mem_frobeniusImage (hlUF hx)) r hr
  have hF2 := mem_span_of_inValuationClosure w hΩ (frobeniusImage p F) hFpF _ _ _ hdense hlU2
  have hindr : LinearIndependent (frobeniusImage p F) (pMonomial (p := p) (fun i => (r i : Ω))) := by
    refine linearIndependent_of_card_le_of_mem_span (frobeniusImage p F) _ _ hindF (fun I => hF2 _ (pMonomial_mem tF I)) ?_
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_le_pow_right hp.out.pos (by omega)
  exact isThick_comap_of_linearIndependent_pMonomial w hΩ (frobeniusImage p F) hFpF lU (fun x hx => pow_mem_frobeniusImage (hlUF hx)) r hr hindr

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

theorem pDegreeLeOfDense_of_prime (p : ℕ) [Fact p.Prime] : PDegreeLeOfDense.{u} p := PMonomialSpan.pDegree_le_of_dense p

theorem pDegreeEqAndTranscendentalOfDense_of_prime (p : ℕ) [Fact p.Prime] : PDegreeEqAndTranscendentalOfDense.{u} p := PMonomialSpan.pDegree_eq_and_transcendental_of_dense p

theorem thickOfDenseAdjoin_of_prime (p : ℕ) [Fact p.Prime] : ThickOfDenseAdjoin.{u} p := PMonomialSpan.thick_of_dense_adjoin p

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

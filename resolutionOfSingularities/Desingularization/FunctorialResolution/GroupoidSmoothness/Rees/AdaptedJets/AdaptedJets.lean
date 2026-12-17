import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FrobeniusBases
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.AdaptedJetConditions
universe u

open scoped Pointwise

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.AdaptedJets

open Desingularization.FunctorialResolution.GroupoidSmoothness

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

abbrev idempotentQuotientIdeal (e : K) : Ideal K := Ideal.span {1 - e}

noncomputable def quotientByIdempotent (Q : BigradedData A K) (e : K) : BigradedData A (K ⧸ idempotentQuotientIdeal e) where
  piece ν := (Q.piece ν).map (Ideal.Quotient.mkₐ A (idempotentQuotientIdeal e)).toLinearMap
  one_mem_piece := ⟨1, Q.one_mem_piece, by simp⟩
  mul_mem_piece ν ν' x y hx hy := by
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := hy
    exact ⟨x * y, Q.mul_mem_piece ν ν' x y hx hy, by simp⟩
  piece_step n n' := Submodule.map_mono (Q.piece_step n n')
  baseIdeal := Q.baseIdeal

lemma mk_idempotent_eq_one (e : K) : Ideal.Quotient.mk (idempotentQuotientIdeal e) e = 1 := by
  rw [← map_one (Ideal.Quotient.mk (idempotentQuotientIdeal e)), Ideal.Quotient.eq]
  have h : e - 1 = -(1 - e) := by ring
  rw [h]
  exact neg_mem (Ideal.subset_span (Set.mem_singleton _))

lemma mul_idempotent_eq_zero_of_mk_eq_zero (e : K) (he : IsIdempotentElem e) (z : K) (hz : Ideal.Quotient.mk (idempotentQuotientIdeal e) z = 0) : z * e = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem] at hz
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  have h2 : e * e = e := he
  calc a * (1 - e) * e = a * (e - e * e) := by ring
    _ = 0 := by rw [h2, sub_self, mul_zero]

private lemma mul_mem_smul_piece_add (Q : BigradedData A K) (I : Ideal A) (ν ν' : ℕ × ℕ) {z : K}
    (hz : z ∈ Q.piece ν') {x : K} (hx : x ∈ I • Q.piece ν) : x * z ∈ I • Q.piece (ν + ν') := by
  refine Submodule.smul_induction_on (p := fun x => x * z ∈ I • Q.piece (ν + ν')) hx ?_ ?_
  · intro a ha n hn
    rw [smul_mul_assoc]
    exact Submodule.smul_mem_smul ha (Q.mul_mem_piece ν ν' n z hn hz)
  · intro x y hx hy
    rw [add_mul]
    exact add_mem hx hy

lemma mul_mem_smul_of_mem_degree_zero (Q : BigradedData A K) (I : Ideal A) (ν : ℕ × ℕ) {z : K} (hz : z ∈ Q.piece 0) {x : K}
    (hx : x ∈ I • Q.piece ν) : x * z ∈ I • Q.piece ν := by
  simpa using mul_mem_smul_piece_add Q I ν 0 hz hx

lemma isFrobeniusBasisAfterInverting_mul (Q : BigradedData A K) (y c : A) (m q : ℕ) (ν : ℕ × ℕ) {ι : Type} [Fintype ι] (b : ι → K)
    (h : IsFrobeniusBasisAfterInverting Q y m q ν b) : IsFrobeniusBasisAfterInverting Q (y * c) m q ν b := by
  unfold IsFrobeniusBasisAfterInverting at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun x hx => ?_⟩
  obtain ⟨t, a, ht⟩ := h3 x hx
  refine ⟨t, fun i => c ^ t * a i, ?_⟩
  have key : ((y * c) ^ t) ^ q • x - ∑ i, (c ^ t * a i) ^ q • b i
      = (c ^ t) ^ q • ((y ^ t) ^ q • x - ∑ i, a i ^ q • b i) := by
    rw [smul_sub, Finset.smul_sum, smul_smul]
    have e1 : ((y * c) ^ t) ^ q = (c ^ t) ^ q * (y ^ t) ^ q := by ring
    rw [e1]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, mul_pow]
  rw [key]
  exact Submodule.smul_mem _ _ ht

private lemma quotientByIdempotent_piece (Q : BigradedData A K) (e : K) (ν : ℕ × ℕ) :
    (quotientByIdempotent Q e).piece ν
      = (Q.piece ν).map (Ideal.Quotient.mkₐ A (idempotentQuotientIdeal e)).toLinearMap := rfl

private lemma quotientByIdempotent_baseIdeal (Q : BigradedData A K) (e : K) :
    (quotientByIdempotent Q e).baseIdeal = Q.baseIdeal := rfl

lemma isFrobeniusBasisAfterInverting_pull (Q : BigradedData A K) (e : K) (he0 : e ∈ Q.piece 0) (he : IsIdempotentElem e) (y : A) (m q : ℕ)
    (ν : ℕ × ℕ) {ι : Type} [Fintype ι] (b2 : ι → K ⧸ idempotentQuotientIdeal e) (h : IsFrobeniusBasisAfterInverting (quotientByIdempotent Q e) y m q ν b2) :
    ∃ b : ι → K, (∀ i, b i * e = b i) ∧ (∀ i, b i ∈ Q.piece ν) ∧
      (∀ a : ι → A, ∑ i, a i ^ q • b i ∈ Q.baseIdeal ^ m • Q.piece ν → ∀ i, a i ∈ Q.baseIdeal) ∧
      (∀ x ∈ Q.piece ν, ∃ (t : ℕ) (a : ι → A),
        (y ^ t) ^ q • (x * e) - ∑ i, a i ^ q • b i ∈ Q.baseIdeal ^ m • Q.piece ν) := by
  unfold IsFrobeniusBasisAfterInverting at h
  rw [quotientByIdempotent_baseIdeal] at h
  obtain ⟨h1, h2, h3⟩ := h
  set f := (Ideal.Quotient.mkₐ A (idempotentQuotientIdeal e)).toLinearMap with hf
  have hfmk : ∀ z : K, f z = Ideal.Quotient.mk (idempotentQuotientIdeal e) z := fun _ => rfl
  have hmem : ∀ i, ∃ z ∈ Q.piece ν, f z = b2 i := fun i => by
    have := h1 i
    rw [quotientByIdempotent_piece] at this
    exact this
  choose b0 hb0 hfb0 using hmem
  have hfe : f e = 1 := mk_idempotent_eq_one e
  have hfmul : ∀ z : K, f (z * e) = f z := fun z => by
    rw [hfmk, hfmk, map_mul, ← hfmk e, hfe, mul_one]
  have hee : e * e = e := he
  refine ⟨fun i => b0 i * e, fun i => by rw [mul_assoc, hee], fun i => by
    simpa using Q.mul_mem_piece ν 0 _ _ (hb0 i) he0, ?_, ?_⟩
  · intro a ha i
    apply h2 a _ i
    have hmap := Submodule.mem_map_of_mem (f := f) ha
    rw [Submodule.map_smul''] at hmap
    rw [quotientByIdempotent_piece]
    convert hmap using 1
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, hfmul, hfb0]
  · intro x hx
    have hx2 : Ideal.Quotient.mk (idempotentQuotientIdeal e) x ∈ (quotientByIdempotent Q e).piece ν := by
      rw [quotientByIdempotent_piece]
      exact Submodule.mem_map_of_mem hx
    obtain ⟨t, a, ht⟩ := h3 _ hx2
    rw [quotientByIdempotent_piece, ← Submodule.map_smul''] at ht
    obtain ⟨u, hu, hfu⟩ := ht
    refine ⟨t, a, ?_⟩
    have hD : f ((y ^ t) ^ q • x - ∑ i, a i ^ q • b0 i) = f u := by
      rw [hfu, map_sub, map_smul, map_sum, hfmk x]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, hfb0]
    have hz : Ideal.Quotient.mk (idempotentQuotientIdeal e) ((y ^ t) ^ q • x - ∑ i, a i ^ q • b0 i - u) = 0 := by
      rw [map_sub, ← hfmk, ← hfmk, hD, sub_self]
    have h0 := mul_idempotent_eq_zero_of_mk_eq_zero e he _ hz
    have hue := mul_mem_smul_of_mem_degree_zero Q _ ν he0 hu
    have hDe : ((y ^ t) ^ q • x - ∑ i, a i ^ q • b0 i) * e = u * e := by
      rw [sub_mul] at h0
      exact sub_eq_zero.mp h0
    have : (y ^ t) ^ q • (x * e) - ∑ i, a i ^ q • (b0 i * e) = ((y ^ t) ^ q • x - ∑ i, a i ^ q • b0 i) * e := by
      rw [sub_mul, Finset.sum_mul, smul_mul_assoc]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_mul_assoc]
    show (y ^ t) ^ q • (x * e) - ∑ i, a i ^ q • (b0 i * e) ∈ _
    rw [this, hDe]
    exact hue

lemma isFrobeniusBasisAfterInverting_combine (Q : BigradedData A K) (s : Finset ℕ) (ed : ℕ → K) (hed : ∀ D ∈ s, ed D ∈ Q.piece 0)
    (horth : ∀ D ∈ s, ∀ D' ∈ s, D ≠ D' → ed D * ed D' = 0) (hsum : ∑ D ∈ s, ed D = 1)
    (y : A) (m q : ℕ) (ν : ℕ × ℕ) (r : s → ℕ) (b : (D : s) → Fin (r D) → K)
    (hbe : ∀ D i, b D i * ed D = b D i) (hbm : ∀ D i, b D i ∈ Q.piece ν)
    (hind : ∀ D (a : Fin (r D) → A), ∑ i, a i ^ q • b D i ∈ Q.baseIdeal ^ m • Q.piece ν → ∀ i, a i ∈ Q.baseIdeal)
    (hsp : ∀ D, ∀ x ∈ Q.piece ν, ∃ (t : ℕ) (a : Fin (r D) → A),
      (y ^ t) ^ q • (x * ed D) - ∑ i, a i ^ q • b D i ∈ Q.baseIdeal ^ m • Q.piece ν) :
    IsFrobeniusBasisAfterInverting Q y m q ν (fun x : (Σ D : s, Fin (r D)) => b x.1 x.2) := by
  unfold IsFrobeniusBasisAfterInverting
  have hsum' : ∑ D : s, ed D = 1 := by rw [Finset.sum_coe_sort s ed]; exact hsum
  have hproj : ∀ (D : s) (c : (Σ D : s, Fin (r D)) → A),
      (∑ x, c x ^ q • b x.1 x.2) * ed D = ∑ i, c ⟨D, i⟩ ^ q • b D i := by
    intro D c
    rw [Finset.sum_mul, Fintype.sum_sigma, Finset.sum_eq_single D]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul_assoc, hbe]
    · intro D' _ hD'
      refine Finset.sum_eq_zero fun i _ => ?_
      have h0 : b D' i * ed D = 0 := by
        rw [← hbe D' i, mul_assoc, horth D'.1 D'.2 D.1 D.2 (fun h => hD' (Subtype.ext h)), mul_zero]
      rw [smul_mul_assoc, h0, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ D) h
  refine ⟨fun x => hbm x.1 x.2, ?_, ?_⟩
  · intro c hc x
    have h1 := mul_mem_smul_of_mem_degree_zero Q _ ν (hed x.1 x.1.2) hc
    rw [hproj] at h1
    exact hind x.1 (fun i => c ⟨x.1, i⟩) h1 x.2
  · intro x hx
    choose t a ht using fun D : s => hsp D x hx
    refine ⟨∑ D : s, t D, fun z => y ^ (∑ D : s, t D - t z.1) * a z.1 z.2, ?_⟩
    have key : ∀ D : s, (y ^ (∑ D : s, t D)) ^ q • (x * ed D)
        - ∑ i, (y ^ (∑ D : s, t D - t D) * a D i) ^ q • b D i
        = (y ^ (∑ D : s, t D - t D)) ^ q • ((y ^ t D) ^ q • (x * ed D) - ∑ i, a D i ^ q • b D i) := by
      intro D
      have hle : t D ≤ ∑ D : s, t D := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ D)
      have e1 : (y ^ (∑ D : s, t D)) ^ q = (y ^ (∑ D : s, t D - t D)) ^ q * (y ^ t D) ^ q := by
        rw [← mul_pow, ← pow_add, Nat.sub_add_cancel hle]
      rw [smul_sub, Finset.smul_sum, smul_smul, ← e1]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, mul_pow]
    have hx_eq : (y ^ (∑ D : s, t D)) ^ q • x - ∑ z : (Σ D : s, Fin (r D)), (y ^ (∑ D : s, t D - t z.1) * a z.1 z.2) ^ q • b z.1 z.2
        = ∑ D : s, ((y ^ (∑ D : s, t D)) ^ q • (x * ed D) - ∑ i, (y ^ (∑ D : s, t D - t D) * a D i) ^ q • b D i) := by
      rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.mul_sum, hsum', mul_one, Fintype.sum_sigma]
    rw [hx_eq]
    refine Submodule.sum_mem _ fun D _ => ?_
    rw [key]
    exact Submodule.smul_mem _ _ (ht D)

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

theorem exists_adapted_frobenius_bases (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    [Algebra k A] [Algebra.FiniteType k A] (Q : BigradedData A K) (e m : ℕ) (hP : Q.baseIdeal.IsPrime)
    (hM : ∀ ν, (Q.piece ν).FG) (hm : m ≤ p ^ e) (S : Finset (ℕ × ℕ)) (s : Finset ℕ) (ed : ℕ → K)
    (hed : ∀ D ∈ s, ed D ∈ Q.piece 0 ∧ IsIdempotentElem (ed D))
    (horth : ∀ D ∈ s, ∀ D' ∈ s, D ≠ D' → ed D * ed D' = 0) (hsum : ∑ D ∈ s, ed D = 1) :
    ∃ y : A, y ∉ Q.baseIdeal ∧ ∀ ν ∈ S, ∃ (r : ℕ) (b : Fin r → K) (pc : Fin r → ℕ),
      IsFrobeniusBasisAfterInverting Q y m (p ^ e) ν b ∧ (∀ i, pc i ∈ s) ∧ ∀ i, b i * ed (pc i) = b i := by
  have hyD : ∀ D ∈ s, ∃ yD ∉ Q.baseIdeal, ∀ ν ∈ S, ∃ (r : ℕ) (b : Fin r → K ⧸ idempotentQuotientIdeal (ed D)),
      IsFrobeniusBasisAfterInverting (quotientByIdempotent Q (ed D)) yD m (p ^ e) ν b := by
    intro D _
    exact exists_frobenius_bases_after_inverting k p (quotientByIdempotent Q (ed D)) e m hP
      (fun ν => by rw [quotientByIdempotent_piece]; exact (hM ν).map _) hm S
  choose! yD hyDn hyDb using hyD
  refine ⟨∏ D ∈ s, yD D, ?_, ?_⟩
  · intro hmem
    obtain ⟨D, hD, hDm⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hP)).mp hmem
    exact hyDn D hD hDm
  · intro ν hν
    have hb : ∀ D ∈ s, ∃ (r : ℕ) (b : Fin r → K), (∀ i, b i * ed D = b i) ∧ (∀ i, b i ∈ Q.piece ν) ∧
        (∀ a : Fin r → A, ∑ i, a i ^ (p ^ e) • b i ∈ Q.baseIdeal ^ m • Q.piece ν → ∀ i, a i ∈ Q.baseIdeal) ∧
        (∀ x ∈ Q.piece ν, ∃ (t : ℕ) (a : Fin r → A),
          ((∏ D ∈ s, yD D) ^ t) ^ (p ^ e) • (x * ed D) - ∑ i, a i ^ (p ^ e) • b i ∈ Q.baseIdeal ^ m • Q.piece ν) := by
      intro D hD
      obtain ⟨r, b2, hb2⟩ := hyDb D hD ν hν
      have hb2' := isFrobeniusBasisAfterInverting_mul _ (yD D) (∏ D' ∈ s.erase D, yD D') m (p ^ e) ν b2 hb2
      rw [Finset.mul_prod_erase s yD hD] at hb2'
      exact ⟨r, isFrobeniusBasisAfterInverting_pull Q (ed D) (hed D hD).1 (hed D hD).2 _ m (p ^ e) ν b2 hb2'⟩
    choose! r b hbe hbm hind hsp using hb
    have hc := isFrobeniusBasisAfterInverting_combine Q s ed (fun D hD => (hed D hD).1) horth hsum
      (∏ D ∈ s, yD D) m (p ^ e) ν (fun D => r D) (fun D => b D) (fun D i => hbe D D.2 i)
      (fun D i => hbm D D.2 i) (fun D a => hind D D.2 a) (fun D x hx => hsp D D.2 x hx)
    let eqv := (Fintype.equivFin (Σ D : s, Fin (r D))).symm
    refine ⟨Fintype.card (Σ D : s, Fin (r D)), fun i => b (eqv i).1 (eqv i).2, fun i => (eqv i).1, ?_,
      fun i => (eqv i).1.2, fun i => hbe _ (eqv i).1.2 _⟩
    exact isFrobeniusBasisAfterInverting_reindex Q _ m (p ^ e) ν eqv _ hc

end

section

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]

private lemma jet_coeff_compose (Q : BigradedData A K) (q m n₁ r : ℕ)
    (κ : powerSubalgebra k Q.baseIdeal q →ₐ[k] A ⧸ Q.baseIdeal ^ m)
    (deg : Fin r → ℕ × ℕ) (w : Fin r → K) (hwν : ∀ (ν : ℕ × ℕ) (i : {i // deg i = ν}), w i ∈ Q.piece ν)
    (C : ℕ × ℕ → K → Fin r → powerSubalgebra k Q.baseIdeal q)
    (hC0 : ∀ (ν : ℕ × ℕ) (x : K) (i : Fin r), deg i ≠ ν → C ν x i = 0)
    (hCtr : ∀ (ν : ℕ × ℕ) (x : K) (_ : ν.1 + ν.2 ≤ n₁) (hx : x ∈ Q.piece ν),
      truncatedMk Q m hx = ∑ i : {i // deg i = ν}, κ (C ν x i) • truncatedMk Q m (hwν ν i))
    {σ τ : ℕ × ℕ} (F : TruncatedGradedPiece Q m σ →ₗ[A] TruncatedGradedPiece Q m τ)
    (a : Fin r → Fin r → powerSubalgebra k Q.baseIdeal q)
    (hF : ∀ l : {l // deg l = σ}, F (truncatedMk Q m (hwν σ l))
      = ∑ s : {s // deg s = τ}, κ (a l s) • truncatedMk Q m (hwν τ s))
    {x : K} (hσ : σ.1 + σ.2 ≤ n₁) (hx : x ∈ Q.piece σ) :
    F (truncatedMk Q m hx) = ∑ s : {s // deg s = τ}, κ (∑ l, C σ x l * a l s) • truncatedMk Q m (hwν τ s) := by
  rw [hCtr σ x hσ hx, map_sum]
  simp_rw [linearMap_quotient_smul Q m F, hF, Finset.smul_sum, smul_smul, ← map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_smul, ← map_sum, sum_subtype_eq_sum_of_eq_zero (fun l => deg l = σ)
    (fun l => C σ x l * a l s) (fun l hl => by rw [hC0 _ _ l hl, zero_mul])]

private lemma jet_levelMap_mulCoeff (Q : BigradedData A K) (q m n₁ r : ℕ)
    (κ : powerSubalgebra k Q.baseIdeal q →ₐ[k] A ⧸ Q.baseIdeal ^ m)
    (deg : Fin r → ℕ × ℕ) (w : Fin r → K) (hdeg : ∀ i, (deg i).1 + (deg i).2 ≤ n₁)
    (hw : ∀ i, w i ∈ Q.piece (deg i)) (hwν : ∀ (ν : ℕ × ℕ) (i : {i // deg i = ν}), w i ∈ Q.piece ν)
    (C : ℕ × ℕ → K → Fin r → powerSubalgebra k Q.baseIdeal q)
    (hC0 : ∀ (ν : ℕ × ℕ) (x : K) (i : Fin r), deg i ≠ ν → C ν x i = 0)
    (hCtr : ∀ (ν : ℕ × ℕ) (x : K) (_ : ν.1 + ν.2 ≤ n₁) (hx : x ∈ Q.piece ν),
      truncatedMk Q m hx = ∑ i : {i // deg i = ν}, κ (C ν x i) • truncatedMk Q m (hwν ν i))
    (hCuniq : ∀ (ν : ℕ × ℕ) (x : K) (_ : ν.1 + ν.2 ≤ n₁) (hx : x ∈ Q.piece ν)
      (c' : Fin r → powerSubalgebra k Q.baseIdeal q),
      truncatedMk Q m hx = ∑ i : {i // deg i = ν}, κ (c' i) • truncatedMk Q m (hwν ν i) →
      ∀ i, deg i = ν → c' i = C ν x i)
    (mulC : Fin r → Fin r → Fin r → powerSubalgebra k Q.baseIdeal q)
    (hmulC : ∀ i j l, mulC i j l = C (deg i + deg j) (w i * w j) l)
    (levC : Fin r → Fin r → powerSubalgebra k Q.baseIdeal q)
    (hlevC : ∀ i l, levC i l = if 0 < (deg i).2 then C ((deg i).1 + 1, (deg i).2 - 1) (w i) l else 0)
    (i j : Fin r) (n n' : ℕ) (hi : deg i = (n, n' + 1))
    (hij : (deg i + deg j).1 + (deg i + deg j).2 ≤ n₁) (s : Fin r) :
    ∑ l, levC i l * mulC l j s = ∑ l, mulC i j l * levC l s := by
  have hpos : 0 < (deg i).2 := by rw [hi]; exact Nat.succ_pos _
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ × ℕ, σ = (n + 1, n') := ⟨_, rfl⟩
  obtain ⟨τ, hτ'⟩ : ∃ τ : ℕ × ℕ, τ = σ + deg j := ⟨_, rfl⟩
  have hlev_i : ∀ l, levC i l = C σ (w i) l := by
    intro l
    rw [hlevC, if_pos hpos, hi, hσ]
    rfl
  have hρ : deg i + deg j = (n + (deg j).1, (n' + (deg j).2) + 1) := by
    rw [hi]; ext <;> simp <;> omega
  have hτ : τ = (n + (deg j).1 + 1, n' + (deg j).2) := by
    rw [hτ', hσ]; ext <;> simp <;> omega
  have htot : τ.1 + τ.2 ≤ n₁ := by
    rw [hτ]; rw [hρ] at hij; simp only at hij ⊢; omega
  have hσtot : σ.1 + σ.2 ≤ n₁ := by
    have := hdeg i; rw [hi] at this; rw [hσ]; simp only at this ⊢; omega
  have hρτ : Q.piece (deg i + deg j) ≤ Q.piece τ := by
    rw [hρ, hτ]; exact Q.piece_step _ _
  have hwiσ : w i ∈ Q.piece σ := by
    rw [hσ]; exact Q.piece_step n n' (by rw [← hi]; exact hw i)
  have hXρ : w i * w j ∈ Q.piece (deg i + deg j) := Q.mul_mem_piece _ _ _ _ (hw i) (hw j)
  have hXτ : w i * w j ∈ Q.piece τ := hρτ hXρ
  have hlevρ : ∀ l, deg l = deg i + deg j → ∀ s, levC l s = C τ (w l) s := by
    intro l hl s
    rw [hlevC, if_pos (by rw [hl, hρ]; exact Nat.succ_pos _), hl, hρ, hτ]
    rfl
  by_cases hs : deg s = τ
  · have claimL : truncatedMk Q m hXτ = ∑ s' : {s // deg s = τ},
        κ (∑ l, C σ (w i) l * mulC l j s') • truncatedMk Q m (hwν τ s') := by
      rw [← truncatedMul_mk Q m hτ'.symm (hw j) hwiσ hXτ]
      refine jet_coeff_compose Q q m n₁ r κ deg w hwν C hC0 hCtr _ (fun l s => mulC l j s) (fun l => ?_) hσtot hwiσ
      have hlj : w l * w j ∈ Q.piece τ := by
        rw [hτ']; exact Q.mul_mem_piece _ (deg j) _ _ (hwν σ l) (hw j)
      rw [truncatedMul_mk Q m hτ'.symm (hw j) (hwν σ l) hlj, hCtr τ _ htot hlj]
      refine Finset.sum_congr rfl fun s' _ => ?_
      rw [hmulC, l.2, ← hτ']
    have claimR : truncatedMk Q m hXτ = ∑ s' : {s // deg s = τ},
        κ (∑ l, C (deg i + deg j) (w i * w j) l * levC l s') • truncatedMk Q m (hwν τ s') := by
      rw [← truncatedInclusion_mk Q m hρτ hXρ hXτ]
      refine jet_coeff_compose Q q m n₁ r κ deg w hwν C hC0 hCtr _ levC (fun l => ?_) hij hXρ
      have hlτ : w l ∈ Q.piece τ := hρτ (hwν _ l)
      rw [truncatedInclusion_mk Q m hρτ (hwν _ l) hlτ, hCtr τ _ htot hlτ]
      refine Finset.sum_congr rfl fun s' _ => ?_
      rw [hlevρ l l.2]
    have eL := hCuniq τ (w i * w j) htot hXτ (fun s' => ∑ l, C σ (w i) l * mulC l j s') claimL s hs
    have eR := hCuniq τ (w i * w j) htot hXτ (fun s' => ∑ l, C (deg i + deg j) (w i * w j) l * levC l s') claimR s hs
    have e1 : ∑ l, levC i l * mulC l j s = ∑ l, C σ (w i) l * mulC l j s :=
      Finset.sum_congr rfl fun l _ => by rw [hlev_i]
    have e2 : ∑ l, mulC i j l * levC l s = ∑ l, C (deg i + deg j) (w i * w j) l * levC l s :=
      Finset.sum_congr rfl fun l _ => by rw [hmulC]
    rw [e1, e2]
    exact eL.trans eR.symm
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro l _
      by_cases hl : deg l = deg i + deg j
      · rw [hlevρ l hl, hC0 _ _ s hs, mul_zero]
      · rw [hmulC, hC0 _ _ l hl, zero_mul]
    · intro l _
      by_cases hl : deg l = σ
      · rw [hmulC, hC0 _ _ s (by rw [hl, ← hτ']; exact hs), mul_zero]
      · rw [hlev_i, hC0 _ _ l hl, zero_mul]

theorem exists_jet_of_unique_coordinates (Q : BigradedData A K) (q m n₁ r : ℕ) (κ : powerSubalgebra k Q.baseIdeal q →ₐ[k] A ⧸ Q.baseIdeal ^ m)
    (deg : Fin r → ℕ × ℕ) (w : Fin r → K) (hdeg : ∀ i, (deg i).1 + (deg i).2 ≤ n₁)
    (hw : ∀ i, w i ∈ Q.piece (deg i))
    (hco : ∀ ν : ℕ × ℕ, ν.1 + ν.2 ≤ n₁ → ∀ x ∈ Q.piece ν, ∃! c : {i // deg i = ν} → powerSubalgebra k Q.baseIdeal q,
      x - ∑ i, Rees.quotientLift _ (κ (c i)) • w i.1 ∈ Q.baseIdeal ^ m • Q.piece ν) :
    ∃ (J : JetPresentation (powerSubalgebra k Q.baseIdeal q)) (w' : Fin J.rank → K), J.degreeBound = n₁ ∧ Q.IsJetBasis q m κ J w' ∧
      ∃ f : Fin J.rank → Fin r, ∀ i, w' i = w (f i) := by
  classical
  have hC : ∀ (ν : ℕ × ℕ) (x : K), ∃ c : Fin r → powerSubalgebra k Q.baseIdeal q, (∀ i, deg i ≠ ν → c i = 0) ∧
      ∀ (_ : ν.1 + ν.2 ≤ n₁) (_ : x ∈ Q.piece ν),
        x - ∑ i : {i // deg i = ν}, Rees.quotientLift _ (κ (c i)) • w i ∈ Q.baseIdeal ^ m • Q.piece ν := by
    intro ν x
    by_cases h : ν.1 + ν.2 ≤ n₁ ∧ x ∈ Q.piece ν
    · obtain ⟨c, hc, -⟩ := hco ν h.1 x h.2
      refine ⟨fun i => if hi : deg i = ν then c ⟨i, hi⟩ else 0, fun i hi => dif_neg hi, fun _ _ => ?_⟩
      have e1 : ∀ i : {i // deg i = ν}, (if hi : deg i.1 = ν then c ⟨i.1, hi⟩ else 0) = c i :=
        fun i => dif_pos i.2
      simp only [e1]
      exact hc
    · exact ⟨0, fun _ _ => rfl, fun hν hx => absurd ⟨hν, hx⟩ h⟩
  choose C hC0 hCspec using hC
  have hwν : ∀ (ν : ℕ × ℕ) (i : {i // deg i = ν}), w i ∈ Q.piece ν := by
    intro ν i
    obtain ⟨i, hi⟩ := i
    subst hi
    exact hw i
  have htr : ∀ (ν : ℕ × ℕ) (x : K) (hx : x ∈ Q.piece ν) (c' : Fin r → powerSubalgebra k Q.baseIdeal q),
      (x - ∑ i : {i // deg i = ν}, Rees.quotientLift _ (κ (c' i)) • w i ∈ Q.baseIdeal ^ m • Q.piece ν ↔
        truncatedMk Q m hx = ∑ i : {i // deg i = ν}, κ (c' i) • truncatedMk Q m (hwν ν i)) :=
    fun ν x hx c' => sub_sum_mem_iff_truncatedMk_eq Q q m κ hx (fun i : {i // deg i = ν} => w i) (hwν ν)
      (fun i => c' i)
  have hCtr : ∀ (ν : ℕ × ℕ) (x : K) (_ : ν.1 + ν.2 ≤ n₁) (hx : x ∈ Q.piece ν),
      truncatedMk Q m hx = ∑ i : {i // deg i = ν}, κ (C ν x i) • truncatedMk Q m (hwν ν i) :=
    fun ν x hν hx => (htr ν x hx (C ν x)).mp (hCspec ν x hν hx)
  have hCuniq : ∀ (ν : ℕ × ℕ) (x : K) (_ : ν.1 + ν.2 ≤ n₁) (hx : x ∈ Q.piece ν)
      (c' : Fin r → powerSubalgebra k Q.baseIdeal q),
      truncatedMk Q m hx = ∑ i : {i // deg i = ν}, κ (c' i) • truncatedMk Q m (hwν ν i) →
      ∀ i, deg i = ν → c' i = C ν x i := by
    intro ν x hν hx c' hc' i hi
    have := (hco ν hν x hx).unique (y₁ := fun j => c' j) (y₂ := fun j => C ν x j)
      ((htr ν x hx c').mpr hc') (hCspec ν x hν hx)
    exact congrFun this ⟨i, hi⟩
  obtain ⟨mulC, hmulC⟩ : ∃ f : Fin r → Fin r → Fin r → powerSubalgebra k Q.baseIdeal q,
      ∀ i j l, f i j l = C (deg i + deg j) (w i * w j) l := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨levC, hlevC⟩ : ∃ f : Fin r → Fin r → powerSubalgebra k Q.baseIdeal q,
      ∀ i l, f i l = if 0 < (deg i).2 then C ((deg i).1 + 1, (deg i).2 - 1) (w i) l else 0 :=
    ⟨_, fun _ _ => rfl⟩
  have hmulC_deg : ∀ i j l, mulC i j l ≠ 0 → deg l = deg i + deg j := fun i j l h => by
    by_contra hne
    exact h (by rw [hmulC, hC0 _ _ l hne])
  have hunit_deg : ∀ l, C 0 1 l ≠ 0 → deg l = 0 := fun l h => by
    by_contra hne
    exact h (hC0 _ _ l hne)
  have hlev_deg : ∀ i l, levC i l ≠ 0 → ∃ n n', deg i = (n, n' + 1) ∧ deg l = (n + 1, n') := by
    intro i l h
    rw [hlevC] at h
    by_cases hpos : 0 < (deg i).2
    · rw [if_pos hpos] at h
      have hl : deg l = ((deg i).1 + 1, (deg i).2 - 1) := by
        by_contra hne
        exact h (hC0 _ _ l hne)
      refine ⟨(deg i).1, (deg i).2 - 1, ?_, hl⟩
      ext
      · rfl
      · show (deg i).2 = (deg i).2 - 1 + 1
        omega
    · rw [if_neg hpos] at h
      exact absurd rfl h
  let J : JetPresentation (powerSubalgebra k Q.baseIdeal q) :=
    { rank := r, degree := deg, degreeBound := n₁, degree_le := hdeg,
      mulCoeff := mulC, mulCoeff_degree := hmulC_deg,
      unitCoeff := C 0 1, unitCoeff_degree := hunit_deg,
      levelMap := levC, levelMap_degree := hlev_deg,
      levelMap_mulCoeff := fun i j ⟨n, n', hi⟩ hij s =>
        jet_levelMap_mulCoeff Q q m n₁ r κ deg w hdeg hw hwν C hC0 hCtr hCuniq mulC hmulC levC hlevC
          i j n n' hi hij s }
  refine ⟨J, w, rfl, ?_, id, fun _ => rfl⟩
  unfold BigradedData.IsJetBasis
  refine ⟨hw, hco, ?_, ?_, ?_⟩
  · intro i j hij
    have := hCspec (deg i + deg j) (w i * w j) hij (Q.mul_mem_piece _ _ _ _ (hw i) (hw j))
    dsimp only [J]
    simp only [hmulC]
    exact this
  · exact hCspec 0 1 (by simp) Q.one_mem_piece
  · intro i n n' hi
    change deg i = (n, n' + 1) at hi
    have hmem : w i ∈ Q.piece (n + 1, n') := Q.piece_step n n' (by rw [← hi]; exact hw i)
    have htot : (n + 1, n').1 + (n + 1, n').2 ≤ n₁ := by
      have := hdeg i; rw [hi] at this; simp only at this ⊢; omega
    have := hCspec (n + 1, n') (w i) htot hmem
    have e : ∀ l, levC i l = C (n + 1, n') (w i) l := fun l => by
      rw [hlevC, if_pos (by rw [hi]; exact Nat.succ_pos _), hi]
      rfl
    dsimp only [J]
    simp only [e]
    exact this

end

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.AdaptedJets

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

open Desingularization.FunctorialResolution.GroupoidSmoothness

theorem exists_adapted_jet_after_localization : Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.AdaptedJetExists := by
  unfold AdaptedJetExists
  intro k _ _ p _ _ A K _ _ _ _ _ _ _ Q e m n₁ hP _ hM hm s ed hed horth hsum
  classical
  set S : Finset (ℕ × ℕ) := (Finset.range (n₁ + 1) ×ˢ Finset.range (n₁ + 1)).filter (fun ν => ν.1 + ν.2 ≤ n₁)
    with hSdef
  have hSmem : ∀ ν : ℕ × ℕ, ν.1 + ν.2 ≤ n₁ → ν ∈ S := fun ν h => by
    simp only [hSdef, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  have hStot : ∀ ν ∈ S, ν.1 + ν.2 ≤ n₁ := fun ν h => (Finset.mem_filter.mp h).2
  obtain ⟨y, hy, hbases⟩ := AdaptedJets.exists_adapted_frobenius_bases k p Q e m hP hM hm S s ed hed horth hsum
  refine ⟨y, hy, fun Q' hQ'b hQ'p κ' hκ' => ?_⟩
  letI := (Localization.awayMap (algebraMap A K) y).toAlgebra
  have hc : ∀ a : A, algebraMap (Localization.Away y) (Localization.Away (algebraMap A K y)) (algebraMap A _ a)
      = algebraMap K _ (algebraMap A K a) := by
    intro a
    rw [RingHom.algebraMap_toAlgebra]
    exact IsLocalization.map_eq _ _
  have hq : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  choose! r b pc hbasis hpc hbpc using hbases
  let T := Σ ν : S, Fin (r ν)
  let eqv := (Fintype.equivFin T).symm
  let deg : Fin (Fintype.card T) → ℕ × ℕ := fun i => ((eqv i).1 : ℕ × ℕ)
  let wK : Fin (Fintype.card T) → K := fun i => b (eqv i).1 (eqv i).2
  have hfib : ∀ (ν : ℕ × ℕ) (hν : ν ∈ S),
      IsFrobeniusBasisAfterInverting Q y m (p ^ e) ν (fun i : {i // deg i = ν} => wK i) := by
    intro ν hν
    let E : {i // deg i = ν} ≃ Fin (r ν) :=
      (eqv.subtypeEquiv (p := fun i => deg i = ν) (q := fun x : T => x.1 = ⟨ν, hν⟩)
        (fun i => (Subtype.ext_iff (a1 := (eqv i).1) (a2 := ⟨ν, hν⟩)).symm)).trans (Equiv.sigmaSubtype (⟨ν, hν⟩ : S))
    have hgen : ∀ (x : T) (hx : x.1 = ⟨ν, hν⟩),
        b ν (Equiv.sigmaSubtype (⟨ν, hν⟩ : S) ⟨x, hx⟩) = b x.1 x.2 := by
      rintro ⟨⟨ν', hν'⟩, t⟩ hx
      simp only [Subtype.mk.injEq] at hx
      subst hx
      rfl
    have hE : ∀ i : {i // deg i = ν}, b ν (E i) = wK i := fun i => hgen (eqv i.1) _
    have := isFrobeniusBasisAfterInverting_reindex Q y m (p ^ e) ν E (b ν) (hbasis ν hν)
    simpa only [hE] using this
  have hw' : ∀ i, algebraMap K (Localization.Away (algebraMap A K y)) (wK i) ∈ Q'.piece (deg i) := fun i =>
    (isFrobeniusBasisAfterInverting_of_map hc Q hP hy m (p ^ e) hq Q' hQ'b (deg i) (hQ'p _) _
      (hfib (deg i) (eqv i).1.2)).1 ⟨i, rfl⟩
  have hcoords : ∀ ν : ℕ × ℕ, ν.1 + ν.2 ≤ n₁ → ∀ x ∈ Q'.piece ν,
      ∃! c : {i // deg i = ν} → powerSubalgebra k Q'.baseIdeal (p ^ e),
        x - ∑ i, quotientLift (Q'.baseIdeal ^ m) (κ' (c i))
          • algebraMap K (Localization.Away (algebraMap A K y)) (wK i) ∈ Q'.baseIdeal ^ m • Q'.piece ν := by
    intro ν hνt x hx
    obtain ⟨h1, h2, h3⟩ := isFrobeniusBasisAfterInverting_of_map hc Q hP hy m (p ^ e) hq Q' hQ'b ν (hQ'p ν) _
      (hfib ν (hSmem ν hνt))
    exact frobenius_coordinates k p Q' e m κ' hκ' ν
      (fun i : {i // deg i = ν} => algebraMap K (Localization.Away (algebraMap A K y)) (wK i)) h1 h2 h3 x hx
  obtain ⟨J, w'', hJ, hjet, f, hf⟩ := AdaptedJets.exists_jet_of_unique_coordinates Q' (p ^ e) m n₁
    (Fintype.card T) κ' deg (fun i => algebraMap K (Localization.Away (algebraMap A K y)) (wK i))
    (fun i => hStot _ (eqv i).1.2) hw' hcoords
  refine ⟨J, w'', fun i => pc (eqv (f i)).1 (eqv (f i)).2, hJ, hjet, fun i => hpc _ (eqv (f i)).1.2 _, fun i => ?_⟩
  rw [hf i, ← map_mul]
  congr 1
  exact hbpc _ (eqv (f i)).1.2 _

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

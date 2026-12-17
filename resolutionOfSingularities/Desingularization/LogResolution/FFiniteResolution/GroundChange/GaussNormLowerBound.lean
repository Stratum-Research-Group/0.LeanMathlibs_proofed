import Desingularization.LogResolution.FFiniteResolution.GroundChange.BigFieldGaussExtension
import Desingularization.LogResolution.FFiniteResolution.PBasis.PDegreeTranscendenceDegree
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisOfFields
universe u

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IndicatorExponent
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.PBasisDegree.PDegree

variable (p : ℕ) [hp : Fact p.Prime]

def indicatorExponent {ι : Type} [DecidableEq ι] (m : ι) : ι → Fin p := fun a => if a = m then ⟨1, hp.out.one_lt⟩ else ⟨0, hp.out.pos⟩

lemma pMonomial_indicatorExponent {R : Type*} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → R) (m : ι) :
    pMonomial p t (indicatorExponent p m) = t m := by
  unfold pMonomial indicatorExponent
  rw [Finset.prod_eq_single m]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ m) h

lemma indicatorExponent_injective {ι : Type} [DecidableEq ι] {m m' : ι} (h : indicatorExponent p m = indicatorExponent p m') : m = m' := by
  by_contra hne
  have := congrArg (fun f => (f m : ℕ)) h
  simp [indicatorExponent, hne] at this

lemma injective_of_isPBasis {K : Type*} [Field K] [CharP K p] {ι : Type} [Fintype ι] [DecidableEq ι] {t : ι → K}
    (ht : IsPBasis p t) : Function.Injective t := by
  intro m m' h
  have hli := (linearIndependent_pMonomial_iff p t).2 (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.isPIndependent_of_isPBasis p ht)
  apply indicatorExponent_injective p
  apply hli.injective
  rw [pMonomial_indicatorExponent, pMonomial_indicatorExponent, h]

lemma apply_not_mem_of_isPBasis_subfield {K : Type*} [Field K] [CharP K p] (kap : Subfield K) [CharP kap p] {n e : ℕ}
    {t : Fin n → K} (ht : IsPBasis p t) (gs : Fin e → kap) (hgs : IsPBasis p gs) (idx : Fin e → Fin n)
    (hidx : Function.Injective idx) (hg : ∀ i, (gs i : K) = t (idx i)) (m : Fin n) (hm : ∀ i, idx i ≠ m) :
    t m ∉ kap := by
  classical
  intro hmem
  have hli := (linearIndependent_pMonomial_iff p t).2 (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.isPIndependent_of_isPBasis p ht)
  obtain ⟨d, hd, -⟩ := hgs ⟨t m, hmem⟩
  let J : (Fin e → Fin p) → (Fin n → Fin p) := fun I a =>
    if h : ∃ i, idx i = a then I h.choose else ⟨0, hp.out.pos⟩
  have hJ : ∀ I, pMonomial p t (J I) = ((pMonomial p gs I : kap) : K) := by
    intro I
    unfold pMonomial
    push_cast
    have h1 : ∏ a, t a ^ (J I a : ℕ) = ∏ a ∈ Finset.univ.image idx, t a ^ (J I a : ℕ) := by
      symm
      apply Finset.prod_subset (Finset.subset_univ _)
      intro a _ ha
      have : ¬ ∃ i, idx i = a := fun ⟨i, hi⟩ => ha (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)
      simp [J, this]
    rw [h1, Finset.prod_image (fun x _ y _ h => hidx h)]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hex : ∃ i', idx i' = idx i := ⟨i, rfl⟩
    have hJi : J I (idx i) = I i := by
      simp only [J, dif_pos hex]
      rw [hidx hex.choose_spec]
    rw [hJi, hg]
  have hJm : ∀ I, J I m = ⟨0, hp.out.pos⟩ := by
    intro I
    have : ¬ ∃ i, idx i = m := fun ⟨i, hi⟩ => hm i hi
    simp [J, this]
  have hspan : t m ∈ Submodule.span (frobeniusFieldRange p K) (pMonomial p t '' {J' | J' m = ⟨0, hp.out.pos⟩}) := by
    have : t m = ∑ I, pMonomial p t (J I) * ((d I : kap) : K) ^ p := by
      have := congrArg Subtype.val hd
      push_cast at this
      rw [this]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [hJ]
    rw [this]
    refine Submodule.sum_mem _ fun I _ => ?_
    have : pMonomial p t (J I) * ((d I : kap) : K) ^ p =
        (⟨((d I : kap) : K) ^ p, pow_mem_frobeniusFieldRange p _⟩ : frobeniusFieldRange p K) • pMonomial p t (J I) := by
      rw [mul_comm]; rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨J I, hJm I, rfl⟩)
  rw [← pMonomial_indicatorExponent p t m] at hspan
  refine hli.notMem_span_image ?_ hspan
  simp [indicatorExponent]

lemma card_isPBasis_eq_of_pow_mem_of_le {K : Type*} [Field K] [CharP K p] (kst kap : Subfield K) (hle : kst ≤ kap) (a : ℕ)
    (hq : ∀ c ∈ kap, c ^ p ^ a ∈ kst) {e f : ℕ} (gs : Fin e → kap) (hgs : IsPBasis p gs) (ts : Fin f → kst)
    (hts : IsPBasis p ts) : f = e := by
  classical
  have : CharP kap p := (RingHom.charP_iff_charP kap.subtype p).2 inferInstance
  have : CharP kst p := (RingHom.charP_iff_charP kst.subtype p).2 inferInstance
  letI : Algebra kst kap := (Subfield.inclusion hle).toAlgebra
  have hR : ∀ (m : ℕ) (c : kap), c ∈ Subring.closure (Set.range (fun x : kap => x ^ p ^ m) ∪ Set.range gs) := by
    intro m
    induction m with
    | zero => intro c; exact Subring.subset_closure (Or.inl ⟨c, by simp⟩)
    | succ m ih =>
      intro c
      have hF : Subring.closure (Set.range (fun x : kap => x ^ p ^ m) ∪ Set.range gs) ≤
          (Subring.closure (Set.range (fun x : kap => x ^ p ^ (m + 1)) ∪ Set.range gs)).comap (frobenius kap p) := by
        rw [Subring.closure_le]
        rintro _ (⟨x, rfl⟩ | ⟨i, rfl⟩)
        · refine Subring.subset_closure (Or.inl ⟨x, ?_⟩)
          simp only [frobenius_def]; rw [← pow_mul, pow_succ]
        · rw [SetLike.mem_coe, Subring.mem_comap, frobenius_def]
          exact _root_.pow_mem (Subring.subset_closure (Set.mem_union_right (Set.range fun x : kap => x ^ p ^ (m + 1)) (Set.mem_range_self (f := gs) i))) _
      obtain ⟨d, hd, -⟩ := hgs c
      rw [hd]
      refine sum_mem fun I _ => mul_mem ?_ ?_
      · unfold pMonomial
        exact prod_mem fun i _ => _root_.pow_mem (Subring.subset_closure (Set.mem_union_right (Set.range fun x : kap => x ^ p ^ (m + 1)) (Set.mem_range_self (f := gs) i))) _
      · have := hF (ih (d I))
        rw [Subring.mem_comap, frobenius_def] at this
        exact this
  have htop : Algebra.adjoin kst (Set.range gs) = ⊤ := by
    rw [eq_top_iff]
    intro c _
    have hc := hR a c
    have hle2 : Subring.closure (Set.range (fun x : kap => x ^ p ^ a) ∪ Set.range gs) ≤
        (Algebra.adjoin kst (Set.range gs)).toSubring := by
      rw [Subring.closure_le]
      rintro _ (⟨x, rfl⟩ | ⟨i, rfl⟩)
      · have hx : (x ^ p ^ a : kap) = algebraMap kst kap ⟨(x : K) ^ p ^ a, hq _ x.2⟩ := Subtype.ext (by push_cast; rfl)
        show x ^ p ^ a ∈ _
        rw [hx]
        exact Subalgebra.algebraMap_mem _ _
      · exact Algebra.subset_adjoin ⟨i, rfl⟩
    exact hle2 hc
  haveI : Algebra.FiniteType kst kap := ⟨⟨Finset.univ.image gs, by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact htop⟩⟩
  haveI : Algebra.IsIntegral kst kap := ⟨fun c => ⟨Polynomial.X ^ p ^ a - Polynomial.C ⟨(c : K) ^ p ^ a, hq _ c.2⟩,
    Polynomial.monic_X_pow_sub_C _ (pow_pos hp.out.pos _).ne', by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero]
      exact Subtype.ext (by push_cast; rfl)⟩⟩
  haveI : Module.Finite kst kap := Algebra.IsIntegral.finite
  obtain ⟨t', ht'⟩ := hasPDegree_of_finiteDimensional p (K := kst) (M := kap) f ⟨ts, hts⟩
  have h1 := (finrank_frobeniusFieldRange_of_isPBasis p t' ht').2
  have h2 := (finrank_frobeniusFieldRange_of_isPBasis p gs hgs).2
  rw [h1, Fintype.card_fin, Fintype.card_fin] at h2
  exact Nat.pow_right_injective hp.out.two_le h2

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IndicatorExponent

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IndicatorExponent

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

set_option maxHeartbeats 600000 in
theorem gaussNormLowerBoundOverSubground [CharP k p] : GaussNormLowerBoundOverSubground k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hv hF hsj Y _he' hjs _hjn Q hQ I hI
  have : CharP K p := (RingHom.charP_iff_charP (algebraMap k K) p).1 inferInstance
  have : CharP Y.T.an.kst p := (RingHom.charP_iff_charP Y.T.an.kst.subtype p).2 inferInstance
  have : CharP G.kap p := (RingHom.charP_iff_charP G.kap.subtype p).2 inferInstance
  let tbj : Fin j → K := fun a => Y.T.tb (Fin.cast Y.T.l_eqj.symm a)
  have htbj : ∀ a, tbj a = t (Fin.castLE hj a) := fun a => Y.tb_eq a
  have hkst : Y.T.an.kst ≤ G.kap := by rw [← Y.T.kapG]; exact Y.T.an.kst_le_kap
  have hkapq : ∀ c ∈ G.kap, c ^ p ^ Y.T.an.a ∈ Y.T.an.kst := by rw [← Y.T.kapG]; exact Y.T.an.kapq_le
  change ‖I.prod fun a e => η (tbj a) ^ e‖ ≤ ‖MvPolynomial.eval₂ ((η : K →+* P).comp Y.T.an.kst.subtype) (fun a => η (tbj a)) Q‖
  replace hQ : ∀ I ∈ Q.support, ∀ a, (∃ i, (Y.T.an.s0 i : K) = tbj a) → I a = 0 := hQ
  subst hjs
  obtain ⟨e0, d0, r, he, hs, hsn, hGs, hgauss⟩ := hF.lay
  have hcount : Y.T.an.e0 = e0 := by
    have h1 := card_isPBasis_eq_of_pow_mem_of_le p Y.T.an.kst G.kap hkst Y.T.an.a hkapq G.s G.pb
      (Sum.elim Y.T.an.s0 Y.T.an.ss ∘ finSumFinEquiv.symm) (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.isPBasis_comp_equiv_symm p finSumFinEquiv Y.T.an.pbst)
    have h2 := Y.e''_eq
    rw [max_self] at h2
    omega
  have hs0inj : Function.Injective Y.T.an.s0 :=
    (injective_of_isPBasis p Y.T.an.pbst).comp Sum.inl_injective
  have hbelow : ∀ i, ∃ a : Fin j, (Y.T.an.s0 i : K) = tbj a ∧ (a : ℕ) < e0 := by
    intro i
    obtain ⟨a', ha'⟩ := Y.T.s0_mem i
    set a : Fin j := Fin.cast Y.T.l_eqj a' with ha_def
    have ha : (Y.T.an.s0 i : K) = tbj a := ha'
    refine ⟨a, ha, ?_⟩
    by_contra hlt
    rw [not_lt] at hlt
    have hmem : t (Fin.castLE hj a) ∈ G.kap := by
      rw [← htbj, ← ha]; exact hkst (Y.T.an.s0 i).2
    let idx : Fin G.e → Fin n := fun i => ⟨if (i : ℕ) < e0 then i else j + ((i : ℕ) - e0), by
      have := i.2; split_ifs <;> omega⟩
    refine apply_not_mem_of_isPBasis_subfield p G.kap hF.pb G.s G.pb idx ?_ ?_ (Fin.castLE hj a) ?_ hmem
    · intro x y hxy
      have := congrArg Fin.val hxy
      simp only [idx] at this
      apply Fin.ext
      split_ifs at this <;> omega
    · intro x
      rw [hGs x]
      by_cases hx : (x : ℕ) < e0
      · have : (x : ℕ) < n := by omega
        simp only [hx, if_true, extendByZero, this, dif_pos, idx]
      · have : j + ((x : ℕ) - e0) < n := by have := x.2; omega
        simp only [hx, if_false, extendByZero, this, dif_pos, idx]
    · intro x hx
      have hx2 := x.2
      have hv2 := congrArg Fin.val hx
      simp only [idx, Fin.val_castLE] at hv2
      split_ifs at hv2 <;> omega
  choose f hf using hbelow
  have hcover : ∀ a : Fin j, (a : ℕ) < e0 → ∃ i, (Y.T.an.s0 i : K) = tbj a := by
    intro a ha
    let g : Fin Y.T.an.e0 → Fin e0 := fun i => ⟨f i, (hf i).2⟩
    have hginj : Function.Injective g := by
      intro x y hxy
      apply hs0inj
      apply Subtype.ext
      have h' := congrArg Fin.val hxy
      have : f x = f y := Fin.ext h'
      rw [(hf x).1, (hf y).1, this]
    obtain ⟨i, hi⟩ := ((Fintype.bijective_iff_injective_and_card g).2 ⟨hginj, by simp [hcount]⟩).2 ⟨a, ha⟩
    refine ⟨i, ?_⟩
    rw [(hf i).1]
    congr 1
    have h' := congrArg Fin.val hi
    exact Fin.ext h'
  have hsupp : ∀ I' ∈ Q.support, ∀ a : Fin j, (a : ℕ) < e0 → I' a = 0 :=
    fun I' hI' a ha => hQ I' hI' a (hcover a ha)
  clear hcover hf f hQ
  subst hs
  let ψ : (Fin (e0 + d0 + r) →₀ ℕ) → (Fin d0 →₀ ℕ) × (Fin r →₀ ℕ) := fun I' =>
    (Finsupp.equivFunOnFinite.symm fun i : Fin d0 => I' ⟨e0 + i, by omega⟩,
     Finsupp.equivFunOnFinite.symm fun i : Fin r => I' ⟨e0 + d0 + i, by omega⟩)
  have hψ1 : ∀ I' (i : Fin d0), (ψ I').1 i = I' ⟨e0 + i, by omega⟩ := fun _ _ => rfl
  have hψ2 : ∀ I' (i : Fin r), (ψ I').2 i = I' ⟨e0 + d0 + i, by omega⟩ := fun _ _ => rfl
  let S : Set (Fin (e0 + d0 + r) →₀ ℕ) := {I' | ∀ a : Fin (e0 + d0 + r), (a : ℕ) < e0 → I' a = 0}
  have hQS : (↑Q.support : Set _) ⊆ S := fun I' hI' => hsupp I' hI'
  have hψ : Set.InjOn ψ S := by
    intro x hx y hy hxy
    ext a
    by_cases ha : (a : ℕ) < e0
    · rw [hx a ha, hy a ha]
    · by_cases hb : (a : ℕ) < e0 + d0
      · have h' := congrArg (fun z => z.1 ⟨(a : ℕ) - e0, by omega⟩) hxy
        simp only [hψ1] at h'
        have ha' : (⟨e0 + ((a : ℕ) - e0), by omega⟩ : Fin (e0 + d0 + r)) = a := Fin.ext (by simp; omega)
        rwa [ha'] at h'
      · have h' := congrArg (fun z => z.2 ⟨(a : ℕ) - e0 - d0, by omega⟩) hxy
        simp only [hψ2] at h'
        have ha' : (⟨e0 + d0 + ((a : ℕ) - e0 - d0), by omega⟩ : Fin (e0 + d0 + r)) = a := Fin.ext (by simp; omega)
        rwa [ha'] at h'
  have hkey : ∀ I' ∈ S, (∏ i : Fin d0, extendByZero t (e0 + (i : ℕ)) ^ (ψ I').1 i) *
      ∏ i : Fin r, extendByZero t (e0 + d0 + (i : ℕ)) ^ (ψ I').2 i = I'.prod fun a e => tbj a ^ e := by
    intro I' hI'
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_add, Fin.prod_univ_add]
    have h0 : ∏ i : Fin e0, tbj (Fin.castAdd r (Fin.castAdd d0 i)) ^ I' (Fin.castAdd r (Fin.castAdd d0 i)) = 1 :=
      Finset.prod_eq_one (fun i _ => by rw [hI' _ (by simp), pow_zero])
    rw [h0, one_mul]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      have hlt : e0 + (i : ℕ) < n := by omega
      rw [hψ1, htbj]
      simp only [extendByZero, dif_pos hlt]
      congr 2
    · refine Finset.prod_congr rfl fun i _ => ?_
      have hlt : e0 + d0 + (i : ℕ) < n := by omega
      rw [hψ2, htbj]
      simp only [extendByZero, dif_pos hlt]
      congr 2
  let Qf : (Fin (e0 + d0 + r) →₀ ℕ) →₀ Y.T.an.kst := AddMonoidAlgebra.coeff Q
  have hQS' : (↑Qf.support : Set _) ⊆ S := hQS
  let c' : (Fin d0 →₀ ℕ) × (Fin r →₀ ℕ) →₀ Y.T.an.kst := Finsupp.mapDomain ψ Qf
  let c : (Fin d0 →₀ ℕ) × (Fin r →₀ ℕ) →₀ K := c'.mapRange (fun x : Y.T.an.kst => (x : K)) rfl
  have hcI : c (ψ I) = ((Q.coeff I : Y.T.an.kst) : K) := by
    simp only [c, Finsupp.mapRange_apply]
    rw [Finsupp.mapDomain_apply' S _ hQS' hψ (hQS hI)]
  have hc0 : c ≠ 0 := by
    intro h
    apply MvPolynomial.mem_support_iff.1 hI
    have := hcI
    rw [h, Finsupp.coe_zero, Pi.zero_apply] at this
    exact_mod_cast this.symm
  have hcm : ∀ ab, c ab ∈ G.kap := fun ab => hkst (c' ab).2
  have hsum : (c.sum fun ab x => (x * ∏ i : Fin d0, extendByZero t (e0 + (i : ℕ)) ^ ab.1 i) *
      ∏ i : Fin r, extendByZero t (e0 + d0 + (i : ℕ)) ^ ab.2 i) = MvPolynomial.eval₂ Y.T.an.kst.subtype tbj Q := by
    rw [Finsupp.sum_mapRange_index (fun _ => by simp)]
    rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by push_cast; ring)]
    unfold MvPolynomial.eval₂
    refine Finsupp.sum_congr fun I' hI' => ?_
    rw [mul_assoc, hkey I' (hQS hI')]
    rfl
  have hG := hgauss c hcm hc0
  rw [hsum] at hG
  have h1 := hgauss (Finsupp.single (ψ I) 1) (fun ab => by
      rw [Finsupp.single_apply]; split_ifs
      · exact one_mem _
      · exact zero_mem _) (Finsupp.single_ne_zero.2 one_ne_zero)
  rw [Finsupp.sum_single_index (by simp), one_mul, hkey I (hQS hI)] at h1
  have hmemψ : ψ I ∈ c.support := Finsupp.mem_support_iff.2 (by
    rw [hcI]; exact_mod_cast MvPolynomial.mem_support_iff.1 hI)
  have hle : v (I.prod fun a e => tbj a ^ e) ≤ v (MvPolynomial.eval₂ Y.T.an.kst.subtype tbj Q) := by
    rw [h1, hG]
    refine Finset.sup'_le _ _ fun b hb => ?_
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hb)]
    exact Finset.le_sup' (s := c.support)
      (fun ab => v (∏ i : Fin r, extendByZero t (e0 + d0 + (i : ℕ)) ^ ab.2 i)) hmemψ
  have hL : (I.prod fun a e => η (tbj a) ^ e) = η (I.prod fun a e => tbj a ^ e) := by
    simp [Finsupp.prod, map_prod, map_pow]
  have hR : MvPolynomial.eval₂ ((η : K →+* P).comp Y.T.an.kst.subtype) (fun a => η (tbj a)) Q =
      η (MvPolynomial.eval₂ Y.T.an.kst.subtype tbj Q) :=
    (MvPolynomial.eval₂_comp_left (η : K →+* P) _ _ Q).symm
  rw [hL, hR, hv, hv]
  exact_mod_cast hle

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

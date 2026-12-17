import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib
import Foliation.AllRanks.Local.GoodLocus.StronglyGoodGeneralizationStatements

universe u

namespace Foliation.AllRanks.Local.GoodLocus.IdealHeight

open Polynomial

theorem height_eq_of_isMaximal_mvPolynomial (k : Type*) [Field k] :
    ∀ (n : ℕ) (M : Ideal (MvPolynomial (Fin n) k)), M.IsMaximal → M.height = n
  | 0, M, hM => by
    have hb : M = ⊥ := by
      rw [eq_bot_iff]
      intro f hf
      rw [Ideal.mem_bot]
      by_contra h0
      have hc : MvPolynomial.coeff 0 f ≠ 0 := by
        intro hc; apply h0; rw [MvPolynomial.eq_C_of_isEmpty f, hc, _root_.map_zero]
      have hu : IsUnit f := by
        rw [MvPolynomial.eq_C_of_isEmpty f]; exact (isUnit_iff_ne_zero.2 hc).map MvPolynomial.C
      exact hM.ne_top (Ideal.eq_top_of_isUnit_mem _ hf hu)
    rw [hb, Ideal.height_bot]; simp
  | n+1, M, hM => by
    let e := (MvPolynomial.finSuccEquiv k n).toRingEquiv
    let M' : Ideal (MvPolynomial (Fin n) k)[X] := M.map e
    haveI : M'.IsMaximal := Ideal.map_isMaximal_of_equiv e
    haveI hC : (M'.under (MvPolynomial (Fin n) k)).IsMaximal :=
      Polynomial.isMaximal_comap_C_of_isJacobsonRing M'
    haveI : M'.LiesOver (M'.under (MvPolynomial (Fin n) k)) := ⟨rfl⟩
    have h1 := Polynomial.height_eq_height_add_one (M'.under (MvPolynomial (Fin n) k)) M'
    rw [Foliation.AllRanks.Local.GoodLocus.IdealHeight.height_eq_of_isMaximal_mvPolynomial k n _ hC] at h1
    rw [← RingEquiv.height_map e M]
    change M'.height = _
    rw [h1]; push_cast; rfl

theorem comap_map_mk {R : Type*} [CommRing R] (I J : Ideal R) (h : I ≤ J) :
    (J.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = J := by
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
    sup_eq_left.2 h]

theorem exists_height_eq_of_isMaximal (k : Type*) [Field k] (D : Type*) [CommRing D] [IsDomain D] [Algebra k D]
    [Algebra.FiniteType k D] : ∃ s : ℕ, ∀ (m : Ideal D), m.IsMaximal → m.height = s := by
  obtain ⟨s, φ, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k D
  letI : Algebra (MvPolynomial (Fin s) k) D := φ.toRingHom.toAlgebra
  haveI : Algebra.IsIntegral (MvPolynomial (Fin s) k) D := ⟨fun x => hint x⟩
  haveI : FaithfulSMul (MvPolynomial (Fin s) k) D := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  haveI : IsNoetherianRing D := Algebra.FiniteType.isNoetherianRing k D
  refine ⟨s, fun m hm => ?_⟩
  let n := m.under (MvPolynomial (Fin s) k)
  haveI : n.IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal m
  haveI : m.LiesOver n := ⟨rfl⟩
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown n m, Foliation.AllRanks.Local.GoodLocus.IdealHeight.height_eq_of_isMaximal_mvPolynomial k s n ‹_›]
  suffices hf : (Ideal.map (Ideal.Quotient.mk (Ideal.map (algebraMap (MvPolynomial (Fin s) k) D) n)) m).height = 0 by
    rw [hf, add_zero]
  set I := Ideal.map (algebraMap (MvPolynomial (Fin s) k) D) n
  have hIm : I ≤ m := Ideal.map_le_iff_le_comap.2 le_rfl
  haveI hmb : (m.map (Ideal.Quotient.mk I)).IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hIm)
  rw [Ideal.height_eq_zero_iff]
  refine ⟨⟨hmb.isPrime, bot_le⟩, fun q hq hqm => ?_⟩
  haveI : q.IsPrime := hq.1
  let q' := q.comap (Ideal.Quotient.mk I)
  have hq'm : q' ≤ m := by
    rw [← Foliation.AllRanks.Local.GoodLocus.IdealHeight.comap_map_mk I m hIm]; exact Ideal.comap_mono hqm
  have hIq' : I ≤ q' := by
    intro x hx
    change Ideal.Quotient.mk I x ∈ q
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hx]; exact q.zero_mem
  have hun : q'.under (MvPolynomial (Fin s) k) = n := by
    apply (‹n.IsMaximal›.eq_of_le (Ideal.IsPrime.ne_top inferInstance) ?_).symm
    exact (Ideal.map_le_iff_le_comap.1 hIq')
  have hq'max : q'.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_under q' (by
    change (q'.under (MvPolynomial (Fin s) k)).IsMaximal; rw [hun]; infer_instance)
  have hq'eq : q' = m := hq'max.eq_of_le hm.ne_top hq'm
  have : q = m.map (Ideal.Quotient.mk I) := by
    rw [← hq'eq]; exact (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective q).symm
  exact this ▸ le_rfl

theorem height_le_one_of_avoid (R : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (p : Ideal R) [hp : p.IsMaximal] (g : R) (hg : g ≠ 0)
    (H : ∀ q : Ideal R, q.IsPrime → q ≠ ⊥ → q ≤ p → q ≠ p → g ∈ q) : p.height ≤ 1 := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  have hpbot : p ≠ ⊥ := by
    intro h; rw [h, Ideal.height_bot] at hlt; exact absurd hlt (by simp)
  have hfin : (Ideal.span {g}).minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing R _
  have hnot : ∀ q ∈ (Ideal.span {g}).minimalPrimes, ¬ p ≤ q := by
    intro q hq hpq
    have hqp : q = p := (hp.eq_of_le hq.1.1.ne_top hpq).symm
    have := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {g}) q hq
    rw [hqp] at this; exact absurd this (not_le.2 hlt)
  let s : Finset (Ideal R) := insert ⊥ hfin.toFinset
  have hav : ¬ ((p : Set R) ⊆ ⋃ i ∈ (s : Set (Ideal R)), ((id i : Ideal R) : Set R)) := by
    rw [Ideal.subset_union_prime (f := id) ⊥ ⊥ (fun i hi hi1 _ => by
      simp only [s, Finset.mem_insert, Set.Finite.mem_toFinset] at hi
      rcases hi with hi | hi
      · exact absurd hi hi1
      · exact hi.1.1)]
    rintro ⟨i, hi, hpi⟩
    simp only [s, Finset.mem_insert, Set.Finite.mem_toFinset] at hi
    rcases hi with hi | hi
    · exact hpbot (le_bot_iff.1 (hi ▸ hpi))
    · exact hnot i hi hpi
  obtain ⟨x, hxp, hxU⟩ := Set.not_subset.1 hav
  simp only [s, Finset.coe_insert, Set.Finite.coe_toFinset, Set.mem_insert_iff, Set.mem_iUnion, id,
    SetLike.mem_coe, exists_prop, not_exists, not_and] at hxU
  have hx0 : x ≠ 0 := fun h => hxU ⊥ (Or.inl rfl) (h ▸ (⊥ : Ideal R).zero_mem)
  have hxM : ∀ q ∈ (Ideal.span {g}).minimalPrimes, x ∉ q := fun q hq => hxU q (Or.inr hq)
  obtain ⟨q1, hq1, hq1p⟩ := Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem _).2 hxp)
  haveI : q1.IsPrime := hq1.1.1
  have hxq1 : x ∈ q1 := hq1.1.2 (Ideal.mem_span_singleton_self x)
  have hq1le : q1.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ q1 hq1
  have hq1b : q1 ≠ ⊥ := fun h => hx0 (by rw [h] at hxq1; exact hxq1)
  have hq1ne : q1 ≠ p := fun h => absurd (h ▸ hq1le) (not_le.2 hlt)
  have hgq1 : g ∈ q1 := H q1 inferInstance hq1b hq1p hq1ne
  obtain ⟨q0, hq0, hq0q1⟩ := Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem _).2 hgq1)
  haveI : q0.IsPrime := hq0.1.1
  have hgq0 : g ∈ q0 := hq0.1.2 (Ideal.mem_span_singleton_self g)
  have hq0b : q0 ≠ ⊥ := fun h => hg (by rw [h] at hgq0; exact hgq0)
  have hq0eq : q0 = q1 := by
    by_contra hne
    have hadd := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne hq0q1 hne)
    have h0 : q0.height ≠ 0 := fun h0 => hq0b (Ideal.height_eq_zero_iff_eq_bot.1 h0)
    have h1 : (1 : ℕ∞) ≤ q0.height := ENat.one_le_iff_ne_zero.2 h0
    have : (1 : ℕ∞) + 1 ≤ 1 := le_trans (add_le_add h1 le_rfl) (le_trans hadd hq1le)
    exact absurd this (by norm_num)
  exact hxM q0 hq0 (hq0eq ▸ hxq1)

theorem isMaximal_of_ne_bot (k : Type*) [Field k] (D : Type*) [CommRing D] [IsDomain D] [Algebra k D]
    [Algebra.FiniteType k D] (p : Ideal D) [p.IsMaximal] (hp : p.height ≤ 1) (q : Ideal D) [q.IsPrime]
    (hq : q ≠ ⊥) : q.IsMaximal := by
  obtain ⟨s, hs⟩ := Foliation.AllRanks.Local.GoodLocus.IdealHeight.exists_height_eq_of_isMaximal k D
  obtain ⟨m, hm, hqm⟩ := Ideal.exists_le_maximal q (Ideal.IsPrime.ne_top ‹_›)
  haveI := hm.isPrime
  by_cases h : q = m
  · exact h ▸ hm
  · exfalso
    have h1 := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne hqm h)
    have h2 : m.height ≤ 1 := by rw [hs m hm, ← hs p ‹_›]; exact hp
    have h3 : q.height ≠ 0 := fun h0 => hq (Ideal.height_eq_zero_iff_eq_bot.1 h0)
    have h4 : (1 : ℕ∞) ≤ q.height := ENat.one_le_iff_ne_zero.2 h3
    have : (1 : ℕ∞) + 1 ≤ 1 := le_trans (add_le_add h4 le_rfl) (le_trans h1 h2)
    exact absurd this (by norm_num)

end Foliation.AllRanks.Local.GoodLocus.IdealHeight

namespace Foliation.AllRanks.Local.GoodLocus

open Foliation.AllRanks.Local.GoodLocus.IdealHeight

theorem curveSelection : Foliation.AllRanks.Local.GoodLocus.CurveSelection.{u} := by
  intro k _ B _ _ _ _ P p _ _ hPp hne g hg
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  let S : Set (Ideal B) := {Q | Q.IsPrime ∧ P ≤ Q ∧ Q ≤ p ∧ Q ≠ p ∧ g ∉ Q}
  obtain ⟨Q, ⟨hQp, hPQ, hQle, hQne, hgQ⟩, hmax⟩ : ∃ Q : Ideal B, Q ∈ S ∧ ∀ I ∈ S, ¬ Q < I :=
    set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherian B B) S ⟨P, ‹P.IsPrime›, le_rfl, hPp, hne, hg⟩
  refine ⟨Q, hQp, hPQ, hQle, hQne, hgQ, fun Q' _ hQQ' => ?_⟩
  haveI := hQp
  let π := Ideal.Quotient.mk Q
  haveI : IsNoetherianRing (B ⧸ Q) := Algebra.FiniteType.isNoetherianRing k (B ⧸ Q)
  let pD : Ideal (B ⧸ Q) := p.map π
  haveI : pD.IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hQle)
  have hgD : π g ≠ 0 := fun h => hgQ (Ideal.Quotient.eq_zero_iff_mem.1 h)
  have hkerbot : Q.map π = ⊥ := (Ideal.map_eq_bot_iff_le_ker _).2 (by rw [Ideal.mk_ker])
  have H : ∀ q : Ideal (B ⧸ Q), q.IsPrime → q ≠ ⊥ → q ≤ pD → q ≠ pD → π g ∈ q := by
    intro q hq hqb hqp hqne
    by_contra hgq
    let Q1 := q.comap π
    haveI : Q1.IsPrime := Ideal.comap_isPrime π q
    have hQQ1 : Q ≤ Q1 := by
      intro x hx
      change π x ∈ q
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hx]; exact q.zero_mem
    have hmapQ1 : Q1.map π = q := Ideal.map_comap_of_surjective π Ideal.Quotient.mk_surjective q
    have hQ1p : Q1 ≤ p := by rw [← Foliation.AllRanks.Local.GoodLocus.IdealHeight.comap_map_mk Q p hQle]; exact Ideal.comap_mono hqp
    have hQ1ne : Q1 ≠ p := fun h => hqne (by rw [← hmapQ1, h])
    have hgQ1 : g ∉ Q1 := hgq
    apply hmax Q1 ⟨inferInstance, hPQ.trans hQQ1, hQ1p, hQ1ne, hgQ1⟩ (lt_of_le_of_ne hQQ1 ?_)
    intro hEq; apply hqb; rw [← hmapQ1, ← hEq]; exact hkerbot
  have hht := Foliation.AllRanks.Local.GoodLocus.IdealHeight.height_le_one_of_avoid (B ⧸ Q) pD (π g) hgD H
  by_cases hQ'Q : Q' = Q
  · exact Or.inl hQ'Q
  · right
    haveI : (Q'.map π).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hQQ')
    have hne' : Q'.map π ≠ ⊥ := by
      intro h; apply hQ'Q
      rw [← Foliation.AllRanks.Local.GoodLocus.IdealHeight.comap_map_mk Q Q' hQQ', h, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
    haveI := Foliation.AllRanks.Local.GoodLocus.IdealHeight.isMaximal_of_ne_bot k (B ⧸ Q) pD hht (Q'.map π) hne'
    rw [← Foliation.AllRanks.Local.GoodLocus.IdealHeight.comap_map_mk Q Q' hQQ']
    exact Ideal.comap_isMaximal_of_surjective π Ideal.Quotient.mk_surjective

end Foliation.AllRanks.Local.GoodLocus

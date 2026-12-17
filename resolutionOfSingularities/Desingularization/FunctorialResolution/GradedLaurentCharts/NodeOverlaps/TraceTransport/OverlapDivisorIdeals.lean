import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.LocalizationAndBaseChange
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.EvenPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildInclusion
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.IsZeroPartInversion.OverlapSetting
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapRatios
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.MonomialPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.ContractionSpans
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapDivisorIdeals
universe u

section

open AddMonoidAlgebra

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.piInverted_mono {R S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cπ cπ' : K} {nπ nπ' : Fin r → ℤ} (hRS : R ≤ S)
    (hi : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted S cπ' nπ') : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted S cπ' nπ' :=
  Algebra.adjoin_le (Set.union_subset (fun _ hx => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.le_piInverted (hRS hx)) (Set.singleton_subset_iff.2 hi))

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.monomialInverse_mul (c1 c2 : K) (n1 n2 : Fin r → ℤ) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (c1 * c2) (n1 + n2) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c1 n1 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c2 n2 := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, single_mul_single, neg_add, mul_inv]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.monomialInverse_eq_single_mul {c2 : K} (hc2 : c2 ≠ 0) (c1 : K) (n1 n2 : Fin r → ℤ) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c1 n1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = single n2 c2 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (c1 * c2) (n1 + n2) := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.monomialInverse_mul, ← mul_assoc, mul_comm (single n2 c2), mul_assoc, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_mul_monomialInverse c2 n2 hc2, mul_one]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.piInverted_monomialInverted_le {B : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {Q cπ : K} {nπ : Fin r → ℤ} (hQ : (single 0 Q : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ B) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted B Q 0) cπ nπ ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted B cπ nπ) Q 0 := by
  refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
  · refine Algebra.adjoin_le (Set.union_subset (fun x hx => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.le_piInverted hx)) ?_)
    exact Set.singleton_subset_iff.2 (Algebra.subset_adjoin (Or.inr rfl))
  · exact Set.singleton_subset_iff.2 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.monomialInverse_mem_piInverted)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.divisorIdeal_clears_denominators {B B' V : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {Q : K} (hQ : Q ≠ 0) (hQB : (single 0 Q : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ B')
    (hV : V = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted B' Q 0) (hBV : B ≤ V) {D' : Fin r} {cπ cπ' : K} {nπ nπ' : Fin r → ℤ}
    (hoff : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted B cπ nπ ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted V cπ' nπ') (y : B) (hy : y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D' B cπ nπ) :
    ∃ M0 : ℕ, ∀ M, M0 ≤ M → ∃ h : (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single 0 Q ^ M ∈ B',
      (⟨_, h⟩ : B') ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D' B' cπ' nπ' := by
  have hQo : (single 0 Q : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted B' cπ' nπ' := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.le_piInverted hQB
  have hVB : ∀ x ∈ V, ∃ M0 : ℕ, ∀ M, M0 ≤ M → x * single 0 Q ^ M ∈ B' := fun x hx =>
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.exists_mul_pow_mem hQ hQB (hV ▸ hx)
  induction hy using Submodule.span_induction with
  | mem g hg =>
    refine hg.elim fun N hN => hN.elim fun h hh => ?_
    have hh2 : h ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted B' cπ' nπ') Q 0 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.piInverted_monomialInverted_le hQB (hV ▸ hoff hh.1)
    refine (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.exists_mul_pow_mem hQ hQo hh2).elim fun M1 hM1 => (hVB _ (hBV g.2)).elim fun M2 hM2 => ?_
    refine ⟨max M1 M2, fun M hM => ⟨hM2 M (le_of_max_le_right hM), Ideal.subset_span ?_⟩⟩
    refine ⟨N, h * single 0 Q ^ (M * N), hM1 _ ?_, ?_, hh.2.2⟩
    · have : M ≤ M * N := Nat.le_mul_of_pos_right M hh.2.2
      omega
    · show ((g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single 0 Q ^ M) ^ N = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D' * (h * single 0 Q ^ (M * N))
      rw [mul_pow, hh.2.1, ← pow_mul, mul_assoc]
  | zero =>
    refine ⟨0, fun M _ => ⟨by simp, ?_⟩⟩
    have e : (⟨((0 : B) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single 0 Q ^ M, by simp⟩ : B') = 0 := Subtype.ext (by simp)
    rw [e]; exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    refine ha.elim fun M1 h1 => hb.elim fun M2 h2 => ⟨max M1 M2, fun M hM => ?_⟩
    have k1 := h1 M (le_of_max_le_left hM)
    have k2 := h2 M (le_of_max_le_right hM)
    have hs : ((a + b : B) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single 0 Q ^ M ∈ B' := by
      rw [Subalgebra.coe_add, add_mul]; exact B'.add_mem k1.choose k2.choose
    refine ⟨hs, ?_⟩
    have e : (⟨_, hs⟩ : B') = ⟨_, k1.choose⟩ + ⟨_, k2.choose⟩ := Subtype.ext (by simp [add_mul])
    rw [e]; exact Submodule.add_mem _ k1.choose_spec k2.choose_spec
  | smul s a _ ha =>
    refine ha.elim fun M1 h1 => (hVB _ (hBV s.2)).elim fun N hN => ⟨N + M1, fun M hM => ?_⟩
    have k1 := h1 (M - N) (by omega)
    have hsN := hN N le_rfl
    have e0 : ((s • a : B) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single 0 Q ^ M =
        ((s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single 0 Q ^ N) * ((a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single 0 Q ^ (M - N)) := by
      rw [smul_eq_mul, Subalgebra.coe_mul, mul_mul_mul_comm, ← pow_add, Nat.add_sub_cancel' (by omega)]
    have hs : ((s • a : B) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single 0 Q ^ M ∈ B' := by
      rw [e0]; exact B'.mul_mem hsN k1.choose
    refine ⟨hs, ?_⟩
    have e : (⟨_, hs⟩ : B') = ⟨_, hsN⟩ * ⟨_, k1.choose⟩ := Subtype.ext e0
    rw [e]; exact Ideal.mul_mem_left _ _ k1.choose_spec

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.divisorIdeal_span_le {B B' U : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {Q : K} (hQ : Q ≠ 0) (hQB : (single 0 Q : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ B')
    (hU : U = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted B' Q 0) (hBU : B ≤ U) {D' : Fin r} {cπ cπ' : K} {nπ nπ' : Fin r → ℤ}
    (hoff : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted B cπ nπ ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted U cπ' nπ') :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet U ((fun x : B => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D' B cπ nπ : Set B)) ≤
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet U ((fun x : B' => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D' B' cπ' nπ' : Set B')) := by
  refine Ideal.span_le.2 fun x hx => ?_
  refine hx.elim fun y hy => ?_
  have H := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.divisorIdeal_clears_denominators hQ hQB hU hBU hoff y hy.1
  refine H.elim fun M0 hM0 => ?_
  have k := hM0 M0 le_rfl
  have hiQ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse Q 0 ∈ U := hU ▸ Algebra.subset_adjoin (Or.inr rfl)
  have hB'U : B' ≤ U := hU ▸ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted
  have hx2 : (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single 0 Q ^ M0 ∈ (fun x : B' => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D' B' cπ' nπ' : Set B') := by
    rw [← hy.2]; exact ⟨_, k.choose_spec, rfl⟩
  have := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.mem_idealOfSet_of_pow_mul_mem hQ hiQ x.2 M0 hx2 (by rw [← hy.2]; exact hB'U k.choose)
  exact this

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.IsZeroPartInversion.mem_span_divisorContraction {D : Fin r} {X X' U V : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {Q : K} (hS : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.IsZeroPartInversion D X' U V Q)
    (hXV : X ≤ V) {cπ cπ' : K} {nπ nπ' : Fin r → ℤ} (hoff : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted X cπ nπ ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted V cπ' nπ')
    {y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hyU : y ∈ U) (hy : y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorContraction D X cπ nπ) :
    (⟨y, hyU⟩ : U) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet U (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorContraction D X' cπ' nπ') := by
  have hy0 := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D X y).1 hy.1
  have H := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.divisorIdeal_clears_denominators hS.ne_zero hS.single_mem hS.ambient_eq hXV hoff ⟨y, hy.2.choose⟩ hy.2.choose_spec
  refine H.elim fun M1 hM1 => (hS.exists_pow_mul_mem_zeroPart (hXV hy0.1) hy0.2).elim fun M2 hM2 => ?_
  have k := hM1 (max M1 M2) (le_max_left _ _)
  have hz0 := hM2 (max M1 M2) (le_max_right _ _)
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.mem_idealOfSet_of_pow_mul_mem hS.ne_zero hS.monomialInverse_mem hyU _ ⟨hz0, k.choose, k.choose_spec⟩ (hS.zeroPart_le hz0)

end

section

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.exists_pow_eq_mul_of_same_vanishing {C C' : Subalgebra A (FractionRing A)} {Sj : Ideal A} (p : C)
    (hp : ∀ (Q : Ideal C) [Q.IsPrime], Sj.map (algebraMap A C) ≤ Q ↔ p ∈ Q) (p' : C')
    (hp' : ∀ (Q : Ideal C') [Q.IsPrime], Sj.map (algebraMap A C') ≤ Q ↔ p' ∈ Q) :
    ∃ (n : ℕ) (t : FractionRing A), t ∈ Algebra.adjoin A ((C : Set (FractionRing A)) ∪ C') ∧
      (p' : FractionRing A) ^ n = t * p := by
  set S := Algebra.adjoin A ((C : Set (FractionRing A)) ∪ C')
  have hCS : C ≤ S := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hC'S : C' ≤ S := fun x hx => Algebra.subset_adjoin (Or.inr hx)
  have hrad : Subalgebra.inclusion hC'S p' ∈ (Ideal.span {Subalgebra.inclusion hCS p}).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro J0 ⟨hJ, hJp⟩
    let J : Ideal S := J0
    have h1 : p ∈ Ideal.comap (Subalgebra.inclusion hCS : C →+* S) J := by
      rw [Ideal.mem_comap]
      exact hJ (Ideal.mem_span_singleton_self (Subalgebra.inclusion hCS p))
    haveI : J.IsPrime := hJp
    have h2 := (hp (Ideal.comap (Subalgebra.inclusion hCS : C →+* S) J)).2 h1
    rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.map_le_iff_le_comap_inclusion] at h2
    have h3 := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.map_le_iff_le_comap_inclusion hC'S Sj J).1 h2
    exact Ideal.mem_comap.1 ((hp' _).1 h3)
  refine hrad.elim fun n hn => ?_
  refine (Ideal.mem_span_singleton'.1 hn).elim fun t ht => ⟨n, t, t.2, ?_⟩
  have := congrArg Subtype.val ht
  simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow, Subalgebra.coe_inclusion] at this
  exact this.symm

end

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapDivisorIdeals

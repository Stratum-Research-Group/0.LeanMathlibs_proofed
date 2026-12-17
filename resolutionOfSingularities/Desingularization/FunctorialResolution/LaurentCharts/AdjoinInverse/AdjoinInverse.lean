import Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.LocalEmbeddings
import Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.FirstChartGenerators
import Desingularization.FunctorialResolution.LocalCanonicalChains
namespace Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.AdjoinInverse
universe u

section

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.exists_finset_span_eq_top_of_forall_prime {R : Type*} [CommRing R] (Adm : R → Prop)
    (h : ∀ P : Ideal R, P.IsPrime → ∃ f, f ∉ P ∧ Adm f) :
    ∃ s : Finset R, Ideal.span (s : Set R) = ⊤ ∧ ∀ f ∈ s, Adm f := by
  have htop : Ideal.span {f | Adm f} = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨f, hfM, hf⟩ := h M hM.isPrime
    exact hfM (hle (Ideal.subset_span hf))
  obtain ⟨s, hs, hspan⟩ := (Ideal.span_eq_top_iff_finite _).1 htop
  exact ⟨s, hspan, fun f hf => hs hf⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.exists_mem_span_eq_span_singleton {B : Type*} [CommRing B] [IsLocalRing B] [IsDomain B] (S : Set B) (hS : S.Nonempty)
    (t : B) (h : Ideal.span S = Ideal.span {t}) : ∃ x ∈ S, Ideal.span S = Ideal.span {x} := by
  by_cases ht : t = 0
  · obtain ⟨x, hx⟩ := hS
    refine ⟨x, hx, ?_⟩
    have hx0 : x = 0 := by
      have : x ∈ Ideal.span {t} := h ▸ Ideal.subset_span hx
      rw [ht, Ideal.span_singleton_eq_bot.2 rfl] at this
      exact (Submodule.mem_bot B).1 this
    rw [h, ht, hx0]
  · have htm : t ∈ Ideal.span S := h ▸ Ideal.mem_span_singleton_self t
    obtain ⟨n, f, g, hsum⟩ := (Submodule.mem_span_set' (R := B)).1 htm
    have hr : ∀ i, ∃ r : B, (g i : B) = r * t := fun i => by
      have : (g i : B) ∈ Ideal.span {t} := h ▸ Ideal.subset_span (g i).2
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 this
      exact ⟨r, hr.symm⟩
    choose r hr using hr
    have h1 : (∑ i, f i * r i) * t = 1 * t := by
      rw [one_mul, Finset.sum_mul]
      conv_rhs => rw [← hsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_eq_mul, hr i, mul_assoc]
    have h2 : ∑ i, f i * r i = 1 := mul_right_cancel₀ ht h1
    have h3 : ∃ i, f i * r i ∉ IsLocalRing.maximalIdeal B := by
      by_contra hall
      push Not at hall
      have : ∑ i, f i * r i ∈ IsLocalRing.maximalIdeal B := Ideal.sum_mem _ fun i _ => hall i
      rw [h2] at this
      exact (IsLocalRing.maximalIdeal B).ne_top_iff_one.1 (IsLocalRing.maximalIdeal.isMaximal B).ne_top this
    obtain ⟨i, hi⟩ := h3
    have hu : IsUnit (r i) := by
      by_contra hnu
      exact hi (Ideal.mul_mem_left _ _ ((IsLocalRing.mem_maximalIdeal _).2 hnu))
    refine ⟨g i, (g i).2, ?_⟩
    rw [h, hr i]
    exact (Ideal.span_singleton_mul_left_unit hu t).symm

end

section

variable {A : Type*} [CommRing A] [IsDomain A]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.exists_generator_near_prime (O : Subalgebra A (FractionRing A)) (P : Ideal O) [P.IsPrime] (L : Finset A)
    (hL : ∃ z ∈ L, z ≠ 0)
    (hpr : ∃ t : Localization.AtPrime P,
      (Ideal.span (L : Set A)).map (algebraMap A (Localization.AtPrime P)) = Ideal.span {t}) :
    ∃ x ∈ L, x ≠ 0 ∧ ∃ f : O, f ∉ P ∧ ∀ y ∈ L, ∃ o : O, algebraMap A O y * f = algebraMap A O x * o := by
  classical
  obtain ⟨t, ht⟩ := hpr
  have hinjAO : Function.Injective (algebraMap A O) := by
    intro a b hab
    have : algebraMap A (FractionRing A) a = algebraMap A (FractionRing A) b := by
      have := congrArg (fun z : O => (z : FractionRing A)) hab
      simpa using this
    exact IsFractionRing.injective A (FractionRing A) this
  have hinjOP : Function.Injective (algebraMap O (Localization.AtPrime P)) :=
    IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors
  set ι : A →+* Localization.AtPrime P := algebraMap A (Localization.AtPrime P) with hι
  have hιeq : ∀ a, ι a = algebraMap O (Localization.AtPrime P) (algebraMap A O a) := fun a =>
    IsScalarTower.algebraMap_apply A O (Localization.AtPrime P) a
  have hinj : Function.Injective ι := by
    intro a b hab
    rw [hιeq, hιeq] at hab
    exact hinjAO (hinjOP hab)
  have hspan : Ideal.span (ι '' (L : Set A)) = Ideal.span {t} := by
    rw [← Ideal.map_span]; exact ht
  obtain ⟨z, hz, hz0⟩ := hL
  obtain ⟨xb, hxb, hgen⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.exists_mem_span_eq_span_singleton (ι '' (L : Set A)) ⟨ι z, z, hz, rfl⟩ t hspan
  obtain ⟨x, hx, rfl⟩ := hxb
  have hx0 : x ≠ 0 := by
    intro h0
    have : ι z ∈ Ideal.span {ι x} := hgen ▸ Ideal.subset_span ⟨z, hz, rfl⟩
    rw [h0, map_zero, Ideal.span_singleton_eq_bot.2 rfl, Submodule.mem_bot] at this
    exact hz0 (hinj (this.trans (map_zero ι).symm))
  have hy : ∀ y ∈ L, ∃ s : O, s ∉ P ∧ ∃ o : O, algebraMap A O y * s = algebraMap A O x * o := by
    intro y hyL
    have : ι y ∈ Ideal.span {ι x} := hgen ▸ Ideal.subset_span ⟨y, hyL, rfl⟩
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 this
    obtain ⟨⟨o, s⟩, hos⟩ := IsLocalization.mk'_surjective P.primeCompl r
    refine ⟨s, s.2, o, hinjOP ?_⟩
    rw [map_mul, map_mul, ← hιeq, ← hιeq, ← hr, ← hos, mul_comm (IsLocalization.mk' _ o s) (ι x), mul_assoc,
      IsLocalization.mk'_spec_mk]
  choose s hsP o ho using hy
  refine ⟨x, hx, hx0, ∏ y ∈ L.attach, s y.1 y.2, ?_, ?_⟩
  · rw [Ideal.IsPrime.prod_mem_iff]
    push Not
    exact fun y _ => hsP y.1 y.2
  · intro y hyL
    refine ⟨o y hyL * ∏ y' ∈ L.attach.erase ⟨y, hyL⟩, s y'.1 y'.2, ?_⟩
    rw [← Finset.mul_prod_erase L.attach (fun y' => s y'.1 y'.2) (Finset.mem_attach _ ⟨y, hyL⟩), ← mul_assoc,
      ho y hyL, mul_assoc]

end

section

variable {B K : Type*} [CommRing B] [Field K] [Algebra B K]

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (R : Subalgebra B K) (f : K) : Subalgebra B K := Algebra.adjoin B ((R : Set K) ∪ {f⁻¹})

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv (R : Subalgebra B K) (f : K) : R ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R f :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_adjoinInv (R : Subalgebra B K) (f : K) : f⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R f :=
  Algebra.subset_adjoin (Or.inr rfl)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv_le {R S : Subalgebra B K} {f : K} (hR : R ≤ S) (hf : f⁻¹ ∈ S) : _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R f ≤ S :=
  Algebra.adjoin_le (Set.union_subset hR (Set.singleton_subset_iff.2 hf))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_of_inv_mul_mem {S : Subalgebra B K} {x y : K} (hy0 : y ≠ 0) (hy : y ∈ S) (hxy : (x * y)⁻¹ ∈ S) :
    x⁻¹ ∈ S := by
  have e : x⁻¹ = (x * y)⁻¹ * y := by rw [mul_inv, mul_assoc, inv_mul_cancel₀ hy0, mul_one]
  rw [e]; exact S.mul_mem hxy hy

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv_eq_of_mutual (O Z : Subalgebra B K) (f0 u s0 v : K) (n m : ℕ) (hf0 : f0 ≠ 0) (hs0 : s0 ≠ 0)
    (hf0O : f0 ∈ O) (huO : u ∈ O) (hs0Z : s0 ∈ Z) (hvZ : v ∈ Z)
    (hu : s0 * f0 ^ n = u) (hv : f0 * s0 ^ m = v) (hZO : Z ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv O f0) (hOZ : O ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv Z s0) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv O (f0 * u) = _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv Z (s0 * v) := by
  have hu0 : u ≠ 0 := hu ▸ mul_ne_zero hs0 (pow_ne_zero _ hf0)
  have hv0 : v ≠ 0 := hv ▸ mul_ne_zero hf0 (pow_ne_zero _ hs0)
  apply le_antisymm
  · set S := _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv Z (s0 * v)
    have hZS : Z ≤ S := _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv _ _
    have hs : s0⁻¹ ∈ S := _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_of_inv_mul_mem hv0 (hZS hvZ) (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_adjoinInv _ _)
    have hf : f0⁻¹ ∈ S := by
      have e : f0⁻¹ = v⁻¹ * s0 ^ m := by rw [← hv]; field_simp
      have hvi : v⁻¹ ∈ S := by
        have : v⁻¹ = (s0 * v)⁻¹ * s0 := by field_simp
        rw [this]; exact S.mul_mem (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_adjoinInv _ _) (hZS hs0Z)
      rw [e]; exact S.mul_mem hvi (S.pow_mem (hZS hs0Z) _)
    have hOS : O ≤ S := hOZ.trans (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv_le hZS hs)
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv_le hOS ?_
    have e : (f0 * u)⁻¹ = f0⁻¹ * (s0⁻¹ * (f0⁻¹) ^ n) := by rw [← hu, mul_inv, mul_inv, inv_pow]
    rw [e]; exact S.mul_mem hf (S.mul_mem hs (S.pow_mem hf _))
  · set S := _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv O (f0 * u)
    have hOS : O ≤ S := _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv _ _
    have hf : f0⁻¹ ∈ S := _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_of_inv_mul_mem hu0 (hOS huO) (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_adjoinInv _ _)
    have hui : u⁻¹ ∈ S := by
      have : u⁻¹ = (f0 * u)⁻¹ * f0 := by field_simp
      rw [this]; exact S.mul_mem (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_adjoinInv _ _) (hOS hf0O)
    have hs : s0⁻¹ ∈ S := by
      have e : s0⁻¹ = u⁻¹ * f0 ^ n := by rw [← hu]; field_simp
      rw [e]; exact S.mul_mem hui (S.pow_mem (hOS hf0O) _)
    have hZS : Z ≤ S := hZO.trans (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv_le hOS hf)
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv_le hZS ?_
    have e : (s0 * v)⁻¹ = s0⁻¹ * (f0⁻¹ * (s0⁻¹) ^ m) := by rw [← hv, mul_inv, mul_inv, inv_pow]
    rw [e]; exact S.mul_mem hs (S.mul_mem hf (S.pow_mem hs _))

end

section

open Polynomial

variable {B K : Type*} [CommRing B] [Field K] [Algebra B K]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_adjoinInv_iff {R : Subalgebra B K} {f : K} (hfR : f ∈ R) (hf : f ≠ 0) {x : K} :
    x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R f ↔ ∃ y ∈ R, ∃ n : ℕ, x = y * f⁻¹ ^ n := by
  constructor
  · intro hx
    refine Algebra.adjoin_induction (hx := hx) (fun z hz => ?_) (fun b => ?_) (fun a b _ _ ha hb => ?_)
      (fun a b _ _ ha hb => ?_)
    · rcases hz with hz | hz
      · exact ⟨z, hz, 0, by rw [pow_zero, mul_one]⟩
      · exact ⟨1, R.one_mem, 1, by rw [Set.mem_singleton_iff.1 hz, pow_one, one_mul]⟩
    · exact ⟨algebraMap B K b, R.algebraMap_mem b, 0, by rw [pow_zero, mul_one]⟩
    · obtain ⟨y1, hy1, n1, rfl⟩ := ha
      obtain ⟨y2, hy2, n2, rfl⟩ := hb
      refine ⟨y1 * f ^ n2 + y2 * f ^ n1, R.add_mem (R.mul_mem hy1 (R.pow_mem hfR _))
        (R.mul_mem hy2 (R.pow_mem hfR _)), n1 + n2, ?_⟩
      rw [inv_pow, inv_pow, inv_pow]
      field_simp
      ring
    · obtain ⟨y1, hy1, n1, rfl⟩ := ha
      obtain ⟨y2, hy2, n2, rfl⟩ := hb
      exact ⟨y1 * y2, R.mul_mem hy1 hy2, n1 + n2, by ring⟩
  · rintro ⟨y, hy, n, rfl⟩
    exact Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv R f hy) (Subalgebra.pow_mem _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_adjoinInv R f) _)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_adjoinInv_of_isIntegral {T : Subalgebra B K} (hT : ∀ x : K, IsIntegral T x → x ∈ T) {f : K} (hfT : f ∈ T) (hf : f ≠ 0)
    (x : K) (hx : IsIntegral (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv T f) x) : x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv T f := by
  classical
  set L := _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv T f
  have hTL : T ≤ L := _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv T f
  obtain ⟨p, hp, hpx⟩ := hx
  have hc : ∀ i, ∃ n : ℕ, ((p.coeff i : L) : K) * f ^ n ∈ T := fun i => by
    obtain ⟨y, hy, n, hyn⟩ := (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_adjoinInv_iff hfT hf).1 (p.coeff i).2
    refine ⟨n, ?_⟩
    rw [hyn, mul_assoc, ← mul_pow, inv_mul_cancel₀ hf, one_pow, mul_one]
    exact hy
  choose nf hnf using hc
  set N := (Finset.range (p.natDegree + 1)).sup nf
  have hfN : ∀ i, i ≤ p.natDegree → ((p.coeff i : L) : K) * f ^ N ∈ T := fun i hi => by
    have hle : nf i ≤ N := Finset.le_sup (f := nf) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    rw [hk, pow_add, ← mul_assoc]
    exact T.mul_mem (hnf i) (T.pow_mem hfT _)
  let t : L := ⟨f ^ N, hTL (T.pow_mem hfT _)⟩
  let ι : T →+* L := (Subalgebra.inclusion hTL : T →ₐ[B] L).toRingHom
  have hrange : ∀ z : L, (z : K) ∈ T → z ∈ Set.range ι := fun z hz => ⟨⟨z, hz⟩, rfl⟩
  have hq : ∀ i, (p.scaleRoots t).coeff i ∈ Set.range ι := fun i => by
    rw [coeff_scaleRoots]
    apply hrange
    by_cases hi : i < p.natDegree
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hi
      have he : p.natDegree - i = k + 1 := by omega
      rw [he, pow_succ', ← mul_assoc]
      exact T.mul_mem (hfN i hi.le) (T.pow_mem (T.pow_mem hfT _) _)
    · have he : p.natDegree - i = 0 := by omega
      rw [he, pow_zero, mul_one]
      rcases (not_lt.1 hi).eq_or_lt with h | h
      · rw [← h, hp.coeff_natDegree]; exact T.one_mem
      · rw [coeff_eq_zero_of_natDegree_lt h]; exact T.zero_mem
  have hqm : (p.scaleRoots t).Monic := by
    rw [Monic, leadingCoeff, natDegree_scaleRoots, coeff_scaleRoots_natDegree]
    exact hp
  have hlift : p.scaleRoots t ∈ lifts ι := (lifts_iff_coeff_lifts _).2 hq
  have hint : IsIntegral T (f ^ N * x) := by
    obtain ⟨q, hqmap, -, hqmon⟩ := lifts_and_natDegree_eq_and_monic hlift hqm
    refine ⟨q, hqmon, ?_⟩
    have h1 : eval₂ (algebraMap L K) (algebraMap L K t * x) (p.scaleRoots t) = 0 :=
      scaleRoots_eval₂_eq_zero _ hpx
    rw [← hqmap, eval₂_map] at h1
    exact h1
  have hmem := hT _ hint
  have e : x = (f ^ N * x) * f⁻¹ ^ N := by
    rw [mul_comm (f ^ N) x, mul_assoc, ← mul_pow, mul_inv_cancel₀ hf, one_pow, mul_one]
  rw [e]
  exact L.mul_mem (hTL hmem) (L.pow_mem (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_adjoinInv T f) _)

end

section

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.normalizedBlowupSubalgebra_le {A : Type u} [CommRing A] [IsDomain A] {X G : Set (FractionRing A)} {g : FractionRing A}
    {T : Subalgebra A (FractionRing A)} (hT : ∀ x : FractionRing A, IsIntegral T x → x ∈ T) (hX : X ⊆ T)
    (hG : ∀ x ∈ G, x * g⁻¹ ∈ T) : _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra X G g ≤ T := by
  intro z hz
  unfold _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra _root_.Desingularization.FunctorialResolution.integralClosureSubalgebra at hz
  rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff] at hz
  have hle : Algebra.adjoin A (X ∪ (fun n => n * Ring.inverse g) '' G) ≤ T :=
    Algebra.adjoin_le (Set.union_subset hX (by
      rintro _ ⟨x, hx, rfl⟩
      show x * Ring.inverse g ∈ T
      rw [Ring.inverse_eq_inv]
      exact hG x hx))
  exact hT z (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.isIntegral_of_le hle hz)

end

section

variable {B K : Type*} [CommRing B] [Field K] [Algebra B K]

def _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.extendIdeal (R : Subalgebra B K) {f : K} (hf : f ∈ R) (hf0 : f ≠ 0) (P : Ideal R) : Ideal (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R f) where
  carrier := {x | ∃ o : R, o ∈ P ∧ ∃ n : ℕ, (x : K) * f ^ n = (o : K)}
  add_mem' := by
    rintro x y ⟨o, ho, n, hn⟩ ⟨o', ho', m, hm⟩
    refine ⟨o * ⟨f, hf⟩ ^ m + o' * ⟨f, hf⟩ ^ n, P.add_mem (P.mul_mem_right _ ho) (P.mul_mem_right _ ho'),
      n + m, ?_⟩
    simp only [Subalgebra.coe_add, Subalgebra.coe_mul, SubmonoidClass.coe_pow, add_mul, pow_add]
    rw [← hn, ← hm]; ring
  zero_mem' := ⟨0, P.zero_mem, 0, by simp⟩
  smul_mem' := by
    rintro c x ⟨o, ho, n, hn⟩
    obtain ⟨y, hy, k, hk⟩ := (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_adjoinInv_iff hf hf0).1 c.2
    refine ⟨⟨y, hy⟩ * o, P.mul_mem_left _ ho, k + n, ?_⟩
    simp only [smul_eq_mul, Subalgebra.coe_mul, pow_add]
    rw [hk, ← hn, inv_pow]
    field_simp

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.coe_mem_extendIdeal_iff {R : Subalgebra B K} {f : K} (hf : f ∈ R) (hf0 : f ≠ 0) {P : Ideal R} [hP : P.IsPrime]
    (hfP : (⟨f, hf⟩ : R) ∉ P) (o : R) :
    (⟨o, _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv R f o.2⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R f) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.extendIdeal R hf hf0 P ↔ o ∈ P := by
  constructor
  · rintro ⟨o', ho', n, hn⟩
    have e : o * ⟨f, hf⟩ ^ n = o' := Subtype.ext (by simpa using hn)
    rcases hP.mem_or_mem (e ▸ ho' : o * ⟨f, hf⟩ ^ n ∈ P) with h | h
    · exact h
    · exact absurd (hP.mem_of_pow_mem n h) hfP
  · intro ho; exact ⟨o, ho, 0, by simp⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.extendIdeal_isPrime {R : Subalgebra B K} {f : K} (hf : f ∈ R) (hf0 : f ≠ 0) {P : Ideal R} [hP : P.IsPrime]
    (hfP : (⟨f, hf⟩ : R) ∉ P) : (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.extendIdeal R hf hf0 P).IsPrime := by
  refine ⟨fun htop => ?_, fun {x y} hxy => ?_⟩
  · have h1 : (1 : _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R f) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.extendIdeal R hf hf0 P := htop ▸ Submodule.mem_top
    have : (⟨(1 : R), _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv R f (1 : R).2⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R f) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.extendIdeal R hf hf0 P := h1
    exact hP.ne_top ((Ideal.eq_top_iff_one P).2 ((_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.coe_mem_extendIdeal_iff hf hf0 hfP 1).1 this))
  · obtain ⟨o, ho, n, hn⟩ := hxy
    obtain ⟨y1, hy1, a, ha⟩ := (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_adjoinInv_iff hf hf0).1 x.2
    obtain ⟨y2, hy2, b, hb⟩ := (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_adjoinInv_iff hf hf0).1 y.2
    have e : (⟨y1, hy1⟩ : R) * ⟨y2, hy2⟩ * ⟨f, hf⟩ ^ n = o * ⟨f, hf⟩ ^ (a + b) := by
      apply Subtype.ext
      simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow]
      have : (x : K) * y * f ^ n = o := by simpa using hn
      rw [← this, ha, hb, inv_pow, inv_pow, pow_add]
      field_simp
    have hmem : (⟨y1, hy1⟩ : R) * ⟨y2, hy2⟩ * ⟨f, hf⟩ ^ n ∈ P := e ▸ P.mul_mem_right _ ho
    rcases hP.mem_or_mem hmem with h | h
    · rcases hP.mem_or_mem h with h1 | h2
      · left
        exact ⟨_, h1, a, by rw [ha, inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hf0), mul_one]⟩
      · right
        exact ⟨_, h2, b, by rw [hb, inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hf0), mul_one]⟩
    · exact absurd (hP.mem_of_pow_mem n h) hfP

end

section

variable {A k K : Type*} [CommRing A] [Field k] [Field K] [Algebra A K] [Algebra k K]

def _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.toFieldSubalgebra (O : Subalgebra A K) (hk : ∀ c : k, algebraMap k K c ∈ O) : Subalgebra k K :=
  { O.toSubsemiring with algebraMap_mem' := hk }

@[simp] theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_toFieldSubalgebra {O : Subalgebra A K} {hk : ∀ c : k, algebraMap k K c ∈ O} {x : K} :
    x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.toFieldSubalgebra O hk ↔ x ∈ O := Iff.rfl

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.coe_toFieldSubalgebra {O : Subalgebra A K} {hk : ∀ c : k, algebraMap k K c ∈ O} :
    ((_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.toFieldSubalgebra O hk : Subalgebra k K) : Set K) = (O : Set K) := rfl

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.coe_adjoin_field_eq_adjoin_base (hk : ∀ c : k, ∃ a : A, algebraMap k K c = algebraMap A K a) (S T : Set K)
    (hS : ∀ a : A, algebraMap A K a ∈ S) :
    ((Algebra.adjoin k (S ∪ T) : Subalgebra k K) : Set K) = (Algebra.adjoin A (S ∪ T) : Set K) := by
  apply le_antisymm
  · have hk' : ∀ c : k, algebraMap k K c ∈ Algebra.adjoin A (S ∪ T) := fun c => by
      obtain ⟨a, ha⟩ := hk c; rw [ha]; exact Subalgebra.algebraMap_mem _ a
    intro x hx
    exact Algebra.adjoin_induction (hx := hx) (fun y hy => Algebra.subset_adjoin hy) (fun c => hk' c)
      (fun _ _ _ _ h1 h2 => Subalgebra.add_mem _ h1 h2) (fun _ _ _ _ h1 h2 => Subalgebra.mul_mem _ h1 h2)
  · have hA' : ∀ a : A, algebraMap A K a ∈ Algebra.adjoin k (S ∪ T) := fun a =>
      Algebra.subset_adjoin (Or.inl (hS a))
    intro x hx
    exact Algebra.adjoin_induction (hx := hx) (fun y hy => Algebra.subset_adjoin hy) (fun a => hA' a)
      (fun _ _ _ _ h1 h2 => Subalgebra.add_mem _ h1 h2) (fun _ _ _ _ h1 h2 => Subalgebra.mul_mem _ h1 h2)

end

end Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.AdjoinInverse

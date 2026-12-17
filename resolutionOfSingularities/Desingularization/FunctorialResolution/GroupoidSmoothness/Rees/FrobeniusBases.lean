import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FrobeniusTruncationAndPresentation
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsAfterLocalization
import Desingularization.FunctorialResolution.GroupoidSmoothness.GenericFreeness.GenericFreeness
universe u

open scoped Pointwise

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

open Desingularization.FunctorialResolution.GroupoidSmoothness

section

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]

lemma frobenius_pow_add {S : Type*} [CommRing S] [Algebra k S] (e : ℕ) (a b : S) :
    (a + b) ^ (p ^ e) = a ^ (p ^ e) + b ^ (p ^ e) := by
  rcases subsingleton_or_nontrivial S with h | h
  · exact Subsingleton.elim _ _
  · have := charP_of_injective_algebraMap (algebraMap k S).injective p
    exact add_pow_char_pow a b p e

lemma frobenius_pow_sub {S : Type*} [CommRing S] [Algebra k S] (e : ℕ) (a b : S) :
    (a - b) ^ (p ^ e) = a ^ (p ^ e) - b ^ (p ^ e) := by
  rcases subsingleton_or_nontrivial S with h | h
  · exact Subsingleton.elim _ _
  · have := charP_of_injective_algebraMap (algebraMap k S).injective p
    exact sub_pow_char_pow a b e

def frobeniusPowHom (S : Type*) [CommRing S] [Algebra k S] (e : ℕ) : S →+* S where
  toFun x := x ^ (p ^ e)
  map_one' := one_pow _
  map_mul' x y := mul_pow x y _
  map_zero' := zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  map_add' x y := frobenius_pow_add k p e x y

lemma exists_root_of_perfectField [PerfectField k] (e : ℕ) (c : k) : ∃ d : k, d ^ (p ^ e) = c := by
  induction e generalizing c with
  | zero => exact ⟨c, by simp⟩
  | succ e ih =>
    obtain ⟨d, hd⟩ := ih c
    obtain ⟨d', hd'⟩ := surjective_frobenius k p d
    refine ⟨d', ?_⟩
    rw [frobenius_def] at hd'
    rw [pow_succ', pow_mul, hd', hd]

lemma exists_mk_pow_eq_of_mem_frobeniusImage [PerfectField k] {S : Type u} [CommRing S] [Algebra k S] (I : Ideal S) (e : ℕ)
    (c : S ⧸ I) (hc : c ∈ powerSubalgebra k I (p ^ e)) : ∃ x : S, c = (Ideal.Quotient.mk I x) ^ (p ^ e) := by
  induction hc using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨z, rfl⟩ := hz
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨x, rfl⟩
  | algebraMap r =>
    obtain ⟨d, rfl⟩ := exists_root_of_perfectField k p e r
    refine ⟨algebraMap k S d, ?_⟩
    rw [map_pow, Ideal.Quotient.mk_algebraMap]
  | add a b _ _ ha hb =>
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    exact ⟨x + y, by rw [map_add, frobenius_pow_add k p]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    exact ⟨x * y, by rw [map_mul, mul_pow]⟩

end

section

open TensorProduct

lemma exists_basis_after_inverting {R N : Type u} [CommRing R] [IsDomain R] [AddCommGroup N] [Module R N] [Module.Finite R N]
    (s : R) (hs : s ≠ 0) (h : GenericFreeness.IsFreeAway s N) :
    ∃ (r : ℕ) (b : Fin r → N), (∀ c : Fin r → R, ∑ i, c i • b i = 0 → ∀ i, c i = 0) ∧
      (∀ x : N, ∃ (t : ℕ) (c : Fin r → R), s ^ t • x = ∑ i, c i • b i) := by
  classical
  have hS : Submonoid.powers s ≤ nonZeroDivisors R := powers_le_nonZeroDivisors_of_noZeroDivisors hs
  let f : N →ₗ[R] Localization.Away s ⊗[R] N := TensorProduct.mk R (Localization.Away s) N 1
  have hloc : IsLocalizedModule (Submonoid.powers s) f :=
    (isLocalizedModule_iff_isBaseChange (Submonoid.powers s) (Localization.Away s) f).mpr
      (TensorProduct.isBaseChange _ _ _)
  have : Module.Free (Localization.Away s) (Localization.Away s ⊗[R] N) := h
  let e := (Module.Free.chooseBasis (Localization.Away s) (Localization.Away s ⊗[R] N)).reindex
    (Fintype.equivFin _)
  choose bt hbt using fun i => IsLocalizedModule.surj (Submonoid.powers s) f (e i)
  let u : Fin _ → (Localization.Away s)ˣ := fun i => (IsLocalization.map_units _ (bt i).2).unit
  let e' := e.unitsSMul u
  have he' : ∀ i, e' i = f (bt i).1 := by
    intro i
    rw [Module.Basis.unitsSMul_apply, ← hbt i, Submonoid.smul_def, ← algebraMap_smul (Localization.Away s)]
    rfl
  refine ⟨_, fun i => (bt i).1, ?_, ?_⟩
  · intro c hc i
    have h1 : ∑ j, algebraMap R (Localization.Away s) (c j) • e' j = 0 := by
      simp_rw [he', algebraMap_smul, ← map_smul, ← map_sum, hc, map_zero]
    have := (Fintype.linearIndependent_iff.mp e'.linearIndependent) _ h1 i
    exact IsLocalization.injective (Localization.Away s) hS (by rw [this, map_zero])
  · intro x
    have hx := e'.sum_repr (f x)
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsLocalization.exist_integer_multiples_of_finset (Submonoid.powers s)
      (Finset.univ.image fun i => e'.repr (f x) i)
    choose a ha using fun i => hn _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have h2 : f (s ^ n • x) = f (∑ i, a i • (bt i).1) := by
      rw [map_smul, ← hx, Finset.smul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, ← he', ← algebraMap_smul (Localization.Away s) (a i), ha i, smul_assoc]
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers s) (f := f) h2
    refine ⟨m + n, fun i => s ^ m * a i, ?_⟩
    rw [Submonoid.smul_def, Submonoid.smul_def] at hm
    rw [pow_add, mul_smul, hm, Finset.smul_sum]
    simp_rw [mul_smul]

lemma mem_smul_top_iff_coe_mem_smul {A K : Type*} [CommRing A] [AddCommGroup K] [Module A K] (I : Ideal A)
    (N : Submodule A K) (z : N) : z ∈ I • (⊤ : Submodule A N) ↔ (z : K) ∈ I • N := by
  have h := Submodule.map_smul'' (I := I) (N := (⊤ : Submodule A N)) N.subtype
  rw [Submodule.map_subtype_top] at h
  constructor
  · intro hz
    rw [← h]
    exact Submodule.mem_map_of_mem hz
  · intro hz
    rw [← h] at hz
    obtain ⟨w, hw, hwe⟩ := hz
    rwa [← Subtype.ext hwe]

lemma quotient_mk_finset_sum {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (P : Submodule R M) {ι : Type*}
    (s : Finset ι) (f : ι → M) :
    Submodule.Quotient.mk (p := P) (∑ i ∈ s, f i) = ∑ i ∈ s, Submodule.Quotient.mk (f i) :=
  map_sum P.mkQ f s

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

def IsFrobeniusBasisAfterInverting (Q : BigradedData A K) (y : A) (m q : ℕ) (ν : ℕ × ℕ) {ι : Type} [Fintype ι] (b : ι → K) : Prop :=
  (∀ i, b i ∈ Q.piece ν) ∧ (∀ a : ι → A, ∑ i, a i ^ q • b i ∈ Q.baseIdeal ^ m • Q.piece ν → ∀ i, a i ∈ Q.baseIdeal) ∧
  (∀ x ∈ Q.piece ν, ∃ (t : ℕ) (a : ι → A), (y ^ t) ^ q • x - ∑ i, a i ^ q • b i ∈ Q.baseIdeal ^ m • Q.piece ν)

theorem exists_frobenius_bases_after_inverting (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    [Algebra k A] [Algebra.FiniteType k A] (Q : BigradedData A K) (e m : ℕ) (hP : Q.baseIdeal.IsPrime)
    (hM : ∀ ν, (Q.piece ν).FG) (hm : m ≤ p ^ e) (S : Finset (ℕ × ℕ)) :
    ∃ y : A, y ∉ Q.baseIdeal ∧ ∀ ν ∈ S, ∃ (r : ℕ) (b : Fin r → K), IsFrobeniusBasisAfterInverting Q y m (p ^ e) ν b := by
  classical
  have hq : Q.baseIdeal ^ (p ^ e) ≤ Q.baseIdeal ^ m := Ideal.pow_le_pow_right hm
  let φ : A ⧸ Q.baseIdeal →+* A ⧸ Q.baseIdeal ^ m := Ideal.Quotient.lift Q.baseIdeal
    ((Ideal.Quotient.mk (Q.baseIdeal ^ m)).comp (frobeniusPowHom k p A e)) (fun a ha => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact hq (Ideal.pow_mem_pow ha _))
  have hφ : ∀ a : A, φ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (a ^ (p ^ e)) := fun a => rfl
  let : Algebra (A ⧸ Q.baseIdeal) (A ⧸ Q.baseIdeal ^ m) := φ.toAlgebra
  have hint : Algebra.IsIntegral (A ⧸ Q.baseIdeal) (A ⧸ Q.baseIdeal ^ m) := ⟨fun z => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨Polynomial.X ^ (p ^ e) - Polynomial.C (Ideal.Quotient.mk Q.baseIdeal a),
      Polynomial.monic_X_pow_sub_C _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, RingHom.algebraMap_toAlgebra,
      hφ, map_pow, sub_self]⟩
  have hft : Algebra.FiniteType (A ⧸ Q.baseIdeal) (A ⧸ Q.baseIdeal ^ m) := by
    obtain ⟨s, hs⟩ := (‹Algebra.FiniteType k A›).out
    refine ⟨⟨s.image (Ideal.Quotient.mk (Q.baseIdeal ^ m)), ?_⟩⟩
    rw [eq_top_iff]
    rintro z -
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    have ha : a ∈ Algebra.adjoin k (s : Set A) := hs ▸ Algebra.mem_top
    rw [Finset.coe_image]
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    | algebraMap c =>
      obtain ⟨d, rfl⟩ := exists_root_of_perfectField k p e c
      have : Ideal.Quotient.mk (Q.baseIdeal ^ m) (algebraMap k A (d ^ (p ^ e))) =
          algebraMap (A ⧸ Q.baseIdeal) (A ⧸ Q.baseIdeal ^ m) (Ideal.Quotient.mk Q.baseIdeal (algebraMap k A d)) := by
        rw [RingHom.algebraMap_toAlgebra, hφ, map_pow]
      rw [this]
      exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  have hfin : Module.Finite (A ⧸ Q.baseIdeal) (A ⧸ Q.baseIdeal ^ m) := Algebra.IsIntegral.finite
  have hGF : ∀ ν, ∃ f : A ⧸ Q.baseIdeal, f ≠ 0 ∧ ∀ y : A, f ∣ Ideal.Quotient.mk Q.baseIdeal y → Ideal.Quotient.mk Q.baseIdeal y ≠ 0 →
      ∃ (r : ℕ) (b : Fin r → K), IsFrobeniusBasisAfterInverting Q y m (p ^ e) ν b := by
    intro ν
    have : Module.Finite A (Q.piece ν) := Module.Finite.iff_fg.mpr (hM ν)
    have : Module.Finite (A ⧸ Q.baseIdeal ^ m) (Q.piece ν ⧸ (Q.baseIdeal ^ m • (⊤ : Submodule A (Q.piece ν)))) :=
      Module.Finite.of_restrictScalars_finite A _ _
    let : Module (A ⧸ Q.baseIdeal) (Q.piece ν ⧸ (Q.baseIdeal ^ m • (⊤ : Submodule A (Q.piece ν)))) :=
      Module.compHom _ (algebraMap (A ⧸ Q.baseIdeal) (A ⧸ Q.baseIdeal ^ m))
    have : IsScalarTower (A ⧸ Q.baseIdeal) (A ⧸ Q.baseIdeal ^ m) (Q.piece ν ⧸ (Q.baseIdeal ^ m • (⊤ : Submodule A (Q.piece ν)))) :=
      ⟨fun r b n => by
        show (algebraMap (A ⧸ Q.baseIdeal) (A ⧸ Q.baseIdeal ^ m) r * b) • n = algebraMap _ (A ⧸ Q.baseIdeal ^ m) r • (b • n)
        rw [mul_smul]⟩
    have : Module.Finite (A ⧸ Q.baseIdeal) (Q.piece ν ⧸ (Q.baseIdeal ^ m • (⊤ : Submodule A (Q.piece ν)))) :=
      Module.Finite.trans (A ⧸ Q.baseIdeal ^ m) _
    obtain ⟨f, hf0, hf⟩ := GenericFreeness.isGenericallyFree_of_finite (R := A ⧸ Q.baseIdeal)
      (Q.piece ν ⧸ (Q.baseIdeal ^ m • (⊤ : Submodule A (Q.piece ν))))
    refine ⟨f, hf0, fun y hy hy0 => ?_⟩
    obtain ⟨r, b, hind, hspan⟩ := exists_basis_after_inverting _ hy0 (hf _ hy)
    choose bb hbb using fun i => Submodule.Quotient.mk_surjective _ (b i)
    have hsm : ∀ (a : A) (z : Q.piece ν), (Ideal.Quotient.mk Q.baseIdeal a) •
        (Submodule.Quotient.mk z : Q.piece ν ⧸ (Q.baseIdeal ^ m • (⊤ : Submodule A (Q.piece ν)))) =
        Submodule.Quotient.mk (a ^ (p ^ e) • z) := fun a z => rfl
    refine ⟨r, fun i => (bb i : K), fun i => (bb i).2, ?_, ?_⟩
    · intro a ha i
      have : ∑ i, (Ideal.Quotient.mk Q.baseIdeal (a i)) • b i = 0 := by
        simp_rw [← hbb, hsm, ← quotient_mk_finset_sum]
        rw [Submodule.Quotient.mk_eq_zero, mem_smul_top_iff_coe_mem_smul]
        simpa using ha
      exact Ideal.Quotient.eq_zero_iff_mem.mp (hind _ this i)
    · intro x hx
      obtain ⟨t, c, htc⟩ := hspan (Submodule.Quotient.mk ⟨x, hx⟩)
      choose a ha using fun i => Ideal.Quotient.mk_surjective (c i)
      refine ⟨t, a, ?_⟩
      rw [← map_pow, hsm] at htc
      simp_rw [← ha, ← hbb, hsm, ← quotient_mk_finset_sum, Submodule.Quotient.eq,
        mem_smul_top_iff_coe_mem_smul] at htc
      simpa using htc
  choose f hf0 hf using hGF
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (∏ ν ∈ S, f ν)
  have hne : Ideal.Quotient.mk Q.baseIdeal y ≠ 0 := hy ▸ Finset.prod_ne_zero_iff.mpr fun ν _ => hf0 ν
  refine ⟨y, fun h => hne (Ideal.Quotient.eq_zero_iff_mem.mpr h),
    fun ν hν => hf ν y (hy ▸ Finset.dvd_prod_of_mem f hν) hne⟩

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {y : A}
  {A' K' : Type u} [CommRing A'] [CommRing K'] [Algebra A A'] [IsLocalization.Away y A']
  [Algebra K K'] [IsLocalization.Away (algebraMap A K y) K'] [Algebra A' K']

omit [IsLocalization.Away (algebraMap A K y) K'] in
lemma map_smul_of_compatible (hc : ∀ a : A, algebraMap A' K' (algebraMap A A' a) = algebraMap K K' (algebraMap A K a))
    (a : A) (z : K) : algebraMap K K' (a • z) = algebraMap A A' a • algebraMap K K' z := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, hc]

omit [IsLocalization.Away (algebraMap A K y) K'] in
lemma pow_smul_smul_eq_map (hc : ∀ a : A, algebraMap A' K' (algebraMap A A' a) = algebraMap K K' (algebraMap A K a))
    (a' : A') (a : A) (n' : ℕ) (ha : a' * algebraMap A A' y ^ n' = algebraMap A A' a)
    (z : K') (x : K) (n : ℕ) (e : algebraMap A A' y ^ n • z = algebraMap K K' x) :
    algebraMap A A' y ^ (n + n') • (a' • z) = algebraMap K K' (a • x) := by
  rw [map_smul_of_compatible hc, ← e, smul_smul, smul_smul, ← ha, pow_add]
  congr 1
  ring

omit [IsLocalization.Away (algebraMap A K y) K'] in
lemma pow_smul_add_eq_map (hc : ∀ a : A, algebraMap A' K' (algebraMap A A' a) = algebraMap K K' (algebraMap A K a))
    (z1 z2 : K') (x1 x2 : K) (n1 n2 : ℕ) (e1 : algebraMap A A' y ^ n1 • z1 = algebraMap K K' x1)
    (e2 : algebraMap A A' y ^ n2 • z2 = algebraMap K K' x2) :
    algebraMap A A' y ^ (n1 + n2) • (z1 + z2) = algebraMap K K' (y ^ n2 • x1 + y ^ n1 • x2) := by
  rw [smul_add, map_add, map_smul_of_compatible hc, map_smul_of_compatible hc, map_pow, map_pow, ← e1, ← e2, smul_smul, smul_smul,
    ← pow_add, ← pow_add, add_comm n2 n1]

omit [IsLocalization.Away (algebraMap A K y) K'] in
lemma exists_pow_smul_eq_map_of_mem_span (hc : ∀ a : A, algebraMap A' K' (algebraMap A A' a) = algebraMap K K' (algebraMap A K a))
    (N : Submodule A K) (z : K') (hz : z ∈ Submodule.span A' (algebraMap K K' '' (N : Set K))) :
    ∃ x ∈ N, ∃ n : ℕ, algebraMap A A' y ^ n • z = algebraMap K K' x := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, hx, rfl⟩ := hz
    exact ⟨x, hx, 0, by simp⟩
  | zero => exact ⟨0, N.zero_mem, 0, by simp⟩
  | add z1 z2 _ _ h1 h2 =>
    obtain ⟨x1, hx1, n1, e1⟩ := h1
    obtain ⟨x2, hx2, n2, e2⟩ := h2
    exact ⟨_, N.add_mem (N.smul_mem _ hx1) (N.smul_mem _ hx2), _, pow_smul_add_eq_map hc z1 z2 x1 x2 n1 n2 e1 e2⟩
  | smul a' z _ h =>
    obtain ⟨x, hx, n, e⟩ := h
    obtain ⟨⟨a, ⟨_, n', rfl⟩⟩, ha⟩ := IsLocalization.surj (Submonoid.powers y) a'
    refine ⟨a • x, N.smul_mem _ hx, n + n', pow_smul_smul_eq_map hc a' a n' ?_ z x n e⟩
    simpa using ha

omit [IsLocalization.Away (algebraMap A K y) K'] in
lemma exists_pow_smul_eq_map_of_mem_smul_span (hc : ∀ a : A, algebraMap A' K' (algebraMap A A' a) = algebraMap K K' (algebraMap A K a))
    (I : Ideal A) (N : Submodule A K) (z : K')
    (hz : z ∈ I.map (algebraMap A A') • Submodule.span A' (algebraMap K K' '' (N : Set K))) :
    ∃ x ∈ I • N, ∃ n : ℕ, algebraMap A A' y ^ n • z = algebraMap K K' x := by
  refine Submodule.smul_induction_on
    (p := fun z => ∃ x ∈ I • N, ∃ n : ℕ, algebraMap A A' y ^ n • z = algebraMap K K' x) hz ?_ ?_
  · intro i hi w hw
    obtain ⟨x, hx, n, e⟩ := exists_pow_smul_eq_map_of_mem_span (y := y) hc N w hw
    obtain ⟨⟨a, ⟨_, n', rfl⟩⟩, ha⟩ :=
      (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers y) A').mp hi
    refine ⟨a • x, Submodule.smul_mem_smul a.2 hx, n + n', pow_smul_smul_eq_map hc i a n' ?_ w x n e⟩
    simpa using ha
  · intro z1 z2 h1 h2
    obtain ⟨x1, hx1, n1, e1⟩ := h1
    obtain ⟨x2, hx2, n2, e2⟩ := h2
    exact ⟨_, add_mem (Submodule.smul_mem _ _ hx1) (Submodule.smul_mem _ _ hx2), _,
      pow_smul_add_eq_map hc z1 z2 x1 x2 n1 n2 e1 e2⟩

omit [IsLocalization.Away (algebraMap A K y) K'] [IsLocalization.Away y A'] in
lemma map_mem_smul_span_of_mem_smul (hc : ∀ a : A, algebraMap A' K' (algebraMap A A' a) = algebraMap K K' (algebraMap A K a))
    (I : Ideal A) (N : Submodule A K) (x : K) (hx : x ∈ I • N) :
    algebraMap K K' x ∈ I.map (algebraMap A A') • Submodule.span A' (algebraMap K K' '' (N : Set K)) := by
  refine Submodule.smul_induction_on (p := fun x => algebraMap K K' x ∈
    I.map (algebraMap A A') • Submodule.span A' (algebraMap K K' '' (N : Set K))) hx ?_ ?_
  · intro a ha w hw
    rw [map_smul_of_compatible hc]
    exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ ha) (Submodule.subset_span ⟨w, hw, rfl⟩)
  · intro x1 x2 h1 h2
    rw [map_add]
    exact add_mem h1 h2

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {y : A}
  {A' K' : Type u} [CommRing A'] [CommRing K'] [Algebra A A'] [IsLocalization.Away y A']
  [Algebra K K'] [IsLocalization.Away (algebraMap A K y) K'] [Algebra A' K']

theorem isFrobeniusBasisAfterInverting_of_map (hc : ∀ a : A, algebraMap A' K' (algebraMap A A' a) = algebraMap K K' (algebraMap A K a))
    (Q : BigradedData A K) (hP : Q.baseIdeal.IsPrime) (hy : y ∉ Q.baseIdeal) (m q : ℕ) (hq : 0 < q)
    (Q' : BigradedData A' K') (hIS : Q'.baseIdeal = Q.baseIdeal.map (algebraMap A A')) (ν : ℕ × ℕ)
    (hMν : Q'.piece ν = Submodule.span A' (algebraMap K K' '' (Q.piece ν : Set K)))
    {ι : Type} [Fintype ι] (b : ι → K) (hb : IsFrobeniusBasisAfterInverting Q y m q ν b) :
    (∀ i, algebraMap K K' (b i) ∈ Q'.piece ν) ∧
    (∀ a : ι → A', ∑ i, a i ^ q • algebraMap K K' (b i) ∈ Q'.baseIdeal ^ m • Q'.piece ν → ∀ i, a i ∈ Q'.baseIdeal) ∧
    (∀ x ∈ Q'.piece ν, ∃ a : ι → A', x - ∑ i, a i ^ q • algebraMap K K' (b i) ∈ Q'.baseIdeal ^ m • Q'.piece ν) := by
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  obtain ⟨hbm, hIA, hSA⟩ := hb
  have hP' : Q'.baseIdeal ^ m • Q'.piece ν = (Q.baseIdeal ^ m).map (algebraMap A A') •
      Submodule.span A' (algebraMap K K' '' (Q.piece ν : Set K)) := by rw [hIS, hMν, Ideal.map_pow]
  have hu : IsUnit (algebraMap A A' y) := IsLocalization.Away.algebraMap_isUnit y
  refine ⟨fun i => hMν ▸ Submodule.subset_span ⟨b i, hbm i, rfl⟩, ?_, ?_⟩
  · intro a ha
    obtain ⟨⟨_, N, rfl⟩, hN⟩ := IsLocalization.exist_integer_multiples (Submonoid.powers y) Finset.univ a
    choose c hcN using fun i => hN i (Finset.mem_univ i)
    have hcN' : ∀ i, algebraMap A A' (c i) = algebraMap A A' y ^ N * a i := fun i => by
      rw [hcN i, Algebra.smul_def, map_pow]
    have h1 : algebraMap K K' (∑ i, c i ^ (q + 1) • b i) ∈ Q'.baseIdeal ^ m • Q'.piece ν := by
      have h0 := Submodule.smul_mem _ ((algebraMap A A' y ^ N) ^ (q + 1)) ha
      convert h0 using 1
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul_of_compatible hc, smul_smul, map_pow, hcN', mul_pow]
    rw [hP'] at h1
    obtain ⟨x, hx, n, e⟩ := exists_pow_smul_eq_map_of_mem_smul_span (y := y) hc _ _ _ h1
    rw [← map_pow, ← map_smul_of_compatible hc] at e
    obtain ⟨⟨_, t, rfl⟩, ht⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers (algebraMap A K y)) e
    have h2 : y ^ (t + n) • ∑ i, c i ^ (q + 1) • b i ∈ Q.baseIdeal ^ m • Q.piece ν := by
      have h0 : (algebraMap A K y) ^ t * (y ^ n • ∑ i, c i ^ (q + 1) • b i) =
          y ^ (t + n) • ∑ i, c i ^ (q + 1) • b i := by
        rw [← map_pow, ← Algebra.smul_def, smul_smul, ← pow_add]
      rw [← h0]
      simp only at ht
      rw [ht, ← map_pow, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ hx
    have h3 : ∑ i, (y ^ (t + n) * c i) ^ (q + 1) • b i ∈ Q.baseIdeal ^ m • Q.piece ν := by
      have h0 := Submodule.smul_mem _ ((y ^ (t + n)) ^ q) h2
      convert h0 using 1
      rw [smul_smul, ← pow_succ, Finset.smul_sum]
      simp_rw [smul_smul, mul_pow]
    intro i
    have hci : c i ∈ Q.baseIdeal := by
      rcases hP.mem_or_mem (hIA _ h3 i) with h | h
      · exact absurd (hP.mem_of_pow_mem _ h) hy
      · exact h
    have hci' : algebraMap A A' (c i) ∈ Q'.baseIdeal := hIS ▸ Ideal.mem_map_of_mem _ hci
    rw [hcN'] at hci'
    have hu' := hu.pow N
    have hai : a i = ↑hu'.unit⁻¹ * (algebraMap A A' y ^ N * a i) := by
      rw [← mul_assoc, IsUnit.val_inv_mul, one_mul]
    rw [hai]
    exact Ideal.mul_mem_left _ _ hci'
  · intro x hx
    rw [hMν] at hx
    obtain ⟨x0, hx0, n, e⟩ := exists_pow_smul_eq_map_of_mem_span (y := y) hc _ x hx
    obtain ⟨t, a, hta⟩ := hSA _ ((Q.piece ν).smul_mem (y ^ (n * q)) hx0)
    have hm := map_mem_smul_span_of_mem_smul hc _ _ _ hta
    rw [← hP'] at hm
    have hx' : algebraMap K K' ((y ^ t) ^ (q + 1) • y ^ (n * q) • x0) =
        (algebraMap A A' y ^ (t + n)) ^ (q + 1) • x := by
      rw [map_smul_of_compatible hc, map_smul_of_compatible hc, ← e, smul_smul, smul_smul]
      simp only [map_pow]
      congr 1
      ring
    rw [map_sub, hx', map_sum] at hm
    have hw := hu.pow (t + n)
    refine ⟨fun i => ↑hw.unit⁻¹ * algebraMap A A' (a i), ?_⟩
    have h0 := Submodule.smul_mem _ ((↑hw.unit⁻¹ : A') ^ (q + 1)) hm
    convert h0 using 1
    rw [smul_sub, smul_smul, ← mul_pow, IsUnit.val_inv_mul, one_pow, one_smul, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul_of_compatible hc, smul_smul, map_pow, mul_pow]

end

section

variable (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]

omit [PerfectField k] [Fact p.Prime] [CharP k p] in
lemma mk_quotientLift {I : Ideal A} (z : A ⧸ I) : Ideal.Quotient.mk I (Rees.quotientLift I z) = z :=
  Function.surjInv_eq _ z

omit [PerfectField k] [Fact p.Prime] [CharP k p] in
lemma lift_frobeniusSection_sub_pow_mem (Q : BigradedData A K) (e m : ℕ) (κ : powerSubalgebra k Q.baseIdeal (p ^ e) →ₐ[k] A ⧸ Q.baseIdeal ^ m)
    (hκ : ∀ x, κ ⟨_, Rees.pow_mem_frobeniusPowerSubalgebra k Q.baseIdeal (p ^ e) x⟩ = Ideal.Quotient.mk _ (x ^ (p ^ e))) (x : A) :
    Rees.quotientLift _ (κ ⟨_, Rees.pow_mem_frobeniusPowerSubalgebra k Q.baseIdeal (p ^ e) x⟩) - x ^ (p ^ e) ∈ Q.baseIdeal ^ m := by
  rw [← Ideal.Quotient.eq, mk_quotientLift, hκ]

theorem frobenius_coordinates (Q : BigradedData A K) (e m : ℕ) (κ : powerSubalgebra k Q.baseIdeal (p ^ e) →ₐ[k] A ⧸ Q.baseIdeal ^ m)
    (hκ : ∀ x, κ ⟨_, Rees.pow_mem_frobeniusPowerSubalgebra k Q.baseIdeal (p ^ e) x⟩ = Ideal.Quotient.mk _ (x ^ (p ^ e)))
    (ν : ℕ × ℕ) {ι : Type} [Fintype ι] (w : ι → K) (hw : ∀ i, w i ∈ Q.piece ν)
    (hIA : ∀ a : ι → A, ∑ i, a i ^ (p ^ e) • w i ∈ Q.baseIdeal ^ m • Q.piece ν → ∀ i, a i ∈ Q.baseIdeal)
    (hSA : ∀ x ∈ Q.piece ν, ∃ a : ι → A, x - ∑ i, a i ^ (p ^ e) • w i ∈ Q.baseIdeal ^ m • Q.piece ν) :
    ∀ x ∈ Q.piece ν, ∃! c : ι → powerSubalgebra k Q.baseIdeal (p ^ e),
      x - ∑ i, Rees.quotientLift _ (κ (c i)) • w i ∈ Q.baseIdeal ^ m • Q.piece ν := by
  have key : ∀ a : ι → A, (∑ i, Rees.quotientLift _ (κ ⟨_, Rees.pow_mem_frobeniusPowerSubalgebra k Q.baseIdeal (p ^ e) (a i)⟩) • w i) -
      ∑ i, a i ^ (p ^ e) • w i ∈ Q.baseIdeal ^ m • Q.piece ν := by
    intro a
    rw [← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [← sub_smul]
    exact Submodule.smul_mem_smul (lift_frobeniusSection_sub_pow_mem k p Q e m κ hκ (a i)) (hw i)
  intro x hx
  obtain ⟨a, ha⟩ := hSA x hx
  refine ⟨fun i => ⟨_, Rees.pow_mem_frobeniusPowerSubalgebra k Q.baseIdeal (p ^ e) (a i)⟩, ?_, ?_⟩
  · have h0 := sub_mem ha (key a)
    convert h0 using 1
    abel
  · intro c hcx
    choose d hd using fun j => exists_mk_pow_eq_of_mem_frobeniusImage k p Q.baseIdeal e (c j).1 (c j).2
    have hc' : c = fun j => ⟨_, Rees.pow_mem_frobeniusPowerSubalgebra k Q.baseIdeal (p ^ e) (d j)⟩ := funext fun j => Subtype.ext (hd j)
    subst hc'
    have h1 : x - ∑ j, d j ^ (p ^ e) • w j ∈ Q.baseIdeal ^ m • Q.piece ν := by
      have h0 := add_mem hcx (key d)
      convert h0 using 1
      abel
    have h2 : ∑ j, (a j - d j) ^ (p ^ e) • w j ∈ Q.baseIdeal ^ m • Q.piece ν := by
      have h0 := sub_mem h1 ha
      convert h0 using 1
      simp_rw [frobenius_pow_sub k p, sub_smul, Finset.sum_sub_distrib]
      abel
    funext i
    refine Subtype.ext ?_
    show (Ideal.Quotient.mk Q.baseIdeal (d i)) ^ (p ^ e) = (Ideal.Quotient.mk Q.baseIdeal (a i)) ^ (p ^ e)
    rw [(Ideal.Quotient.eq.mpr (hIA _ h2 i) : Ideal.Quotient.mk Q.baseIdeal (a i) = _)]

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

abbrev TruncatedGradedPiece (Q : BigradedData A K) (m : ℕ) (ν : ℕ × ℕ) : Type u :=
  Q.piece ν ⧸ (Q.baseIdeal ^ m • (⊤ : Submodule A (Q.piece ν)))

def truncatedMk (Q : BigradedData A K) (m : ℕ) {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) : TruncatedGradedPiece Q m ν :=
  Submodule.Quotient.mk ⟨x, hx⟩

lemma quotient_mk_smul_eq_smul (Q : BigradedData A K) (m : ℕ) (ν : ℕ × ℕ) (a : A) (n : TruncatedGradedPiece Q m ν) :
    (Ideal.Quotient.mk (Q.baseIdeal ^ m) a) • n = a • n := by
  induction n using Submodule.Quotient.induction_on with
  | H z => rfl

lemma linearMap_quotient_smul (Q : BigradedData A K) (m : ℕ) {ν ν' : ℕ × ℕ} (f : TruncatedGradedPiece Q m ν →ₗ[A] TruncatedGradedPiece Q m ν')
    (z : A ⧸ Q.baseIdeal ^ m) (n : TruncatedGradedPiece Q m ν) : f (z • n) = z • f n := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [quotient_mk_smul_eq_smul, map_smul, quotient_mk_smul_eq_smul]

def truncatedMul (Q : BigradedData A K) (m : ℕ) {ν ν' ν'' : ℕ × ℕ} (h : ν + ν' = ν'') {z : K} (hz : z ∈ Q.piece ν') :
    TruncatedGradedPiece Q m ν →ₗ[A] TruncatedGradedPiece Q m ν'' :=
  Submodule.mapQ _ _
    { toFun := fun x => ⟨x * z, h ▸ Q.mul_mem_piece ν ν' x z x.2 hz⟩
      map_add' := fun x y => Subtype.ext (add_mul _ _ _)
      map_smul' := fun a x => Subtype.ext (smul_mul_assoc _ _ _) }
    (Submodule.smul_le.mpr fun a ha n _ => by
      rw [Submodule.mem_comap, map_smul]
      exact Submodule.smul_mem_smul ha Submodule.mem_top)

lemma truncatedMul_mk (Q : BigradedData A K) (m : ℕ) {ν ν' ν'' : ℕ × ℕ} (h : ν + ν' = ν'') {z : K} (hz : z ∈ Q.piece ν')
    {x : K} (hx : x ∈ Q.piece ν) (hxz : x * z ∈ Q.piece ν'') : truncatedMul Q m h hz (truncatedMk Q m hx) = truncatedMk Q m hxz := rfl

def truncatedInclusion (Q : BigradedData A K) (m : ℕ) {ν ν' : ℕ × ℕ} (h : Q.piece ν ≤ Q.piece ν') : TruncatedGradedPiece Q m ν →ₗ[A] TruncatedGradedPiece Q m ν' :=
  Submodule.mapQ _ _ (Submodule.inclusion h)
    (Submodule.smul_le.mpr fun a ha n _ => by
      rw [Submodule.mem_comap, map_smul]
      exact Submodule.smul_mem_smul ha Submodule.mem_top)

lemma truncatedInclusion_mk (Q : BigradedData A K) (m : ℕ) {ν ν' : ℕ × ℕ} (h : Q.piece ν ≤ Q.piece ν') {x : K} (hx : x ∈ Q.piece ν)
    (hx' : x ∈ Q.piece ν') : truncatedInclusion Q m h (truncatedMk Q m hx) = truncatedMk Q m hx' := rfl

lemma sub_sum_mem_iff_truncatedMk_eq {k : Type u} [Field k] [Algebra k A] (Q : BigradedData A K) (q m : ℕ)
    (κ : powerSubalgebra k Q.baseIdeal q →ₐ[k] A ⧸ Q.baseIdeal ^ m) {ν : ℕ × ℕ} {ι : Type} [Fintype ι] {x : K} (hx : x ∈ Q.piece ν)
    (w : ι → K) (hw : ∀ i, w i ∈ Q.piece ν) (c : ι → powerSubalgebra k Q.baseIdeal q) :
    x - ∑ i, Rees.quotientLift _ (κ (c i)) • w i ∈ Q.baseIdeal ^ m • Q.piece ν ↔
      truncatedMk Q m hx = ∑ i, κ (c i) • truncatedMk Q m (hw i) := by
  have h1 : ∀ i, κ (c i) • truncatedMk Q m (hw i) =
      Submodule.Quotient.mk (Rees.quotientLift _ (κ (c i)) • (⟨w i, hw i⟩ : Q.piece ν)) := by
    intro i
    conv_lhs => rw [← mk_quotientLift (κ (c i))]
    rfl
  simp_rw [h1, ← quotient_mk_finset_sum]
  rw [truncatedMk, Submodule.Quotient.eq, mem_smul_top_iff_coe_mem_smul]
  simp

end

section

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]

def shiftBidegree (ν : ℕ × ℕ) : ℕ × ℕ := (ν.1 + 1, ν.2 - 1)

lemma piece_le_shiftBidegree (Q : BigradedData A K) (ν : ℕ × ℕ) (h : 0 < ν.2) : Q.piece ν ≤ Q.piece (shiftBidegree ν) := by
  have h1 := Q.piece_step ν.1 (ν.2 - 1)
  rwa [show (ν.1, ν.2 - 1 + 1) = ν from Prod.ext rfl (by simp; omega)] at h1

lemma sum_subtype_eq_sum_of_eq_zero {R : Type*} [AddCommMonoid R] {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P]
    (f : ι → R) (h : ∀ i, ¬ P i → f i = 0) : ∑ i : {i // P i}, f i = ∑ i, f i := by
  have h0 : ∑ i : {i // ¬ P i}, f i = 0 := Finset.sum_eq_zero fun i _ => h i.1 i.2
  rw [← Fintype.sum_subtype_add_sum_subtype P f, h0, add_zero]

theorem exists_jet_of_unique_coordinates (Q : BigradedData A K) (q m n₁ r : ℕ) (κ : powerSubalgebra k Q.baseIdeal q →ₐ[k] A ⧸ Q.baseIdeal ^ m)
    (deg : Fin r → ℕ × ℕ) (w : Fin r → K) (hdeg : ∀ i, (deg i).1 + (deg i).2 ≤ n₁)
    (hw : ∀ i, w i ∈ Q.piece (deg i))
    (hco : ∀ ν : ℕ × ℕ, ν.1 + ν.2 ≤ n₁ → ∀ x ∈ Q.piece ν, ∃! c : {i // deg i = ν} → powerSubalgebra k Q.baseIdeal q,
      x - ∑ i, Rees.quotientLift _ (κ (c i)) • w i.1 ∈ Q.baseIdeal ^ m • Q.piece ν) :
    ∃ (J : JetPresentation (powerSubalgebra k Q.baseIdeal q)) (w' : Fin J.rank → K), J.degreeBound = n₁ ∧ Q.IsJetBasis q m κ J w' := by
  classical
  have hwS : ∀ ν (s : {s // deg s = ν}), w s.1 ∈ Q.piece ν := by
    rintro ν ⟨s, rfl⟩
    exact hw s
  let co : (ν : ℕ × ℕ) → K → ({i // deg i = ν} → powerSubalgebra k Q.baseIdeal q) := fun ν x =>
    if h : ν.1 + ν.2 ≤ n₁ ∧ x ∈ Q.piece ν then (hco ν h.1 x h.2).exists.choose else 0
  have hco_spec : ∀ ν x (h1 : ν.1 + ν.2 ≤ n₁) (h2 : x ∈ Q.piece ν),
      truncatedMk Q m h2 = ∑ i, κ (co ν x i) • truncatedMk Q m (hwS ν i) := by
    intro ν x h1 h2
    rw [← sub_sum_mem_iff_truncatedMk_eq Q q m κ h2 (fun i : {i // deg i = ν} => w i.1) (hwS ν)]
    simp only [co, dif_pos (And.intro h1 h2)]
    exact (hco ν h1 x h2).exists.choose_spec
  have huniq : ∀ ν x (h1 : ν.1 + ν.2 ≤ n₁) (h2 : x ∈ Q.piece ν) (c c' : {i // deg i = ν} → powerSubalgebra k Q.baseIdeal q),
      truncatedMk Q m h2 = ∑ i, κ (c i) • truncatedMk Q m (hwS ν i) →
      truncatedMk Q m h2 = ∑ i, κ (c' i) • truncatedMk Q m (hwS ν i) → c = c' := by
    intro ν x h1 h2 c c' e e'
    exact (hco ν h1 x h2).unique
      ((sub_sum_mem_iff_truncatedMk_eq Q q m κ h2 (fun i : {i // deg i = ν} => w i.1) (hwS ν) c).mpr e)
      ((sub_sum_mem_iff_truncatedMk_eq Q q m κ h2 (fun i : {i // deg i = ν} => w i.1) (hwS ν) c').mpr e')
  let cc : Fin r → Fin r → Fin r → powerSubalgebra k Q.baseIdeal q := fun i j l =>
    if (deg i + deg j).1 + (deg i + deg j).2 ≤ n₁ then
      (if hl : deg l = deg i + deg j then co (deg i + deg j) (w i * w j) ⟨l, hl⟩ else 0) else 0
  let un : Fin r → powerSubalgebra k Q.baseIdeal q := fun l => if hl : deg l = 0 then co 0 1 ⟨l, hl⟩ else 0
  let fm : Fin r → Fin r → powerSubalgebra k Q.baseIdeal q := fun i l =>
    if 0 < (deg i).2 then
      (if hl : deg l = shiftBidegree (deg i) then co (shiftBidegree (deg i)) (w i) ⟨l, hl⟩ else 0) else 0
  have cc_ne : ∀ i j l, cc i j l ≠ 0 → deg l = deg i + deg j := by
    intro i j l h
    simp only [cc] at h
    split_ifs at h with h1 h2
    · exact h2
    · exact absurd rfl h
    · exact absurd rfl h
  have fm_ne : ∀ i l, fm i l ≠ 0 → 0 < (deg i).2 ∧ deg l = shiftBidegree (deg i) := by
    intro i l h
    simp only [fm] at h
    split_ifs at h with h1 h2
    · exact ⟨h1, h2⟩
    · exact absurd rfl h
    · exact absurd rfl h
  have cc_eq : ∀ i j, (deg i + deg j).1 + (deg i + deg j).2 ≤ n₁ →
      ∀ l : {l // deg l = deg i + deg j}, cc i j l = co (deg i + deg j) (w i * w j) l := by
    intro i j h l
    simp only [cc, if_pos h, dif_pos l.2]
  have fm_eq : ∀ i, 0 < (deg i).2 → ∀ l : {l // deg l = shiftBidegree (deg i)}, fm i l = co (shiftBidegree (deg i)) (w i) l := by
    intro i h l
    simp only [fm, if_pos h, dif_pos l.2]
  have key3 : ∀ i j τ (hτ : deg i + deg j = τ), τ.1 + τ.2 ≤ n₁ → ∀ (hx : w i * w j ∈ Q.piece τ),
      truncatedMk Q m hx = ∑ l : {l // deg l = τ}, κ (cc i j l) • truncatedMk Q m (hwS τ l) := by
    intro i j τ hτ hle hx
    subst hτ
    rw [hco_spec _ _ hle hx]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [cc_eq i j hle l]
  have key5 : ∀ i, 0 < (deg i).2 → ∀ σ (hσ : σ = shiftBidegree (deg i)) (hx : w i ∈ Q.piece σ),
      truncatedMk Q m hx = ∑ l : {l // deg l = σ}, κ (fm i l) • truncatedMk Q m (hwS σ l) := by
    intro i hi σ hσ hx
    subst hσ
    have hle : (shiftBidegree (deg i)).1 + (shiftBidegree (deg i)).2 ≤ n₁ := by
      have := hdeg i; simp only [shiftBidegree]; omega
    rw [hco_spec _ _ hle hx]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [fm_eq i hi l]
  have flm_c : ∀ i j, (∃ n n', deg i = (n, n' + 1)) → (deg i + deg j).1 + (deg i + deg j).2 ≤ n₁ →
      ∀ s, ∑ l, fm i l * cc l j s = ∑ l, cc i j l * fm l s := by
    rintro i j ⟨n, n', hi⟩ hR s
    have hi2 : 0 < (deg i).2 := by rw [hi]; omega
    have hν2 : 0 < (deg i + deg j).2 := by simp only [Prod.snd_add]; omega
    have hστ : ∀ l, deg l = shiftBidegree (deg i) → deg l + deg j = shiftBidegree (deg i + deg j) := by
      intro l hl
      rw [hl]
      ext <;> simp only [shiftBidegree, Prod.fst_add, Prod.snd_add] <;> omega
    have hτle : (shiftBidegree (deg i + deg j)).1 + (shiftBidegree (deg i + deg j)).2 ≤ n₁ := by
      simp only [shiftBidegree, Prod.fst_add, Prod.snd_add] at hR ⊢
      omega
    by_cases hs : deg s = shiftBidegree (deg i + deg j)
    · have hX : w i * w j ∈ Q.piece (shiftBidegree (deg i + deg j)) := piece_le_shiftBidegree Q _ hν2 (Q.mul_mem_piece _ _ _ _ (hw i) (hw j))
      let C1 : {s // deg s = shiftBidegree (deg i + deg j)} → powerSubalgebra k Q.baseIdeal q := fun s => ∑ l, fm i l * cc l j s
      let C2 : {s // deg s = shiftBidegree (deg i + deg j)} → powerSubalgebra k Q.baseIdeal q := fun s => ∑ l, cc i j l * fm l s
      have e1 : truncatedMk Q m hX = ∑ s, κ (C1 s) • truncatedMk Q m (hwS _ s) := by
        have hwi : w i ∈ Q.piece (shiftBidegree (deg i)) := piece_le_shiftBidegree Q _ hi2 (hw i)
        have hσj : shiftBidegree (deg i) + deg j = shiftBidegree (deg i + deg j) := by
          ext <;> simp only [shiftBidegree, Prod.fst_add, Prod.snd_add] <;> omega
        rw [← truncatedMul_mk Q m hσj (hw j) hwi hX, key5 i hi2 _ rfl hwi, map_sum]
        have h2 : ∀ l : {l // deg l = shiftBidegree (deg i)},
            truncatedMul Q m hσj (hw j) (κ (fm i l) • truncatedMk Q m (hwS _ l)) =
            κ (fm i l) • ∑ s : {s // deg s = shiftBidegree (deg i + deg j)}, κ (cc l j s) • truncatedMk Q m (hwS _ s) := by
          intro l
          have hm : w l.1 * w j ∈ Q.piece (shiftBidegree (deg i + deg j)) := by
            rw [← hσj]; exact Q.mul_mem_piece _ _ _ _ (hwS _ l) (hw j)
          rw [linearMap_quotient_smul, truncatedMul_mk Q m hσj (hw j) (hwS _ l) hm, key3 l.1 j _ (hστ l.1 l.2) hτle hm]
        rw [Finset.sum_congr rfl fun l _ => h2 l]
        simp only [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.sum_smul]
        congr 1
        simp only [C1]
        rw [map_sum, ← sum_subtype_eq_sum_of_eq_zero (fun l => deg l = shiftBidegree (deg i)) (fun l => κ (fm i l * cc l j s))]
        · simp only [map_mul]
        · intro l hl
          have h0 : fm i l = 0 := by
            by_contra h
            exact hl (fm_ne i l h).2
          simp only [h0, zero_mul, map_zero]
      have e2 : truncatedMk Q m hX = ∑ s, κ (C2 s) • truncatedMk Q m (hwS _ s) := by
        have hx0 : w i * w j ∈ Q.piece (deg i + deg j) := Q.mul_mem_piece _ _ _ _ (hw i) (hw j)
        rw [← truncatedInclusion_mk Q m (piece_le_shiftBidegree Q _ hν2) hx0 hX, key3 i j _ rfl hR hx0, map_sum]
        have h2 : ∀ l : {l // deg l = deg i + deg j},
            truncatedInclusion Q m (piece_le_shiftBidegree Q _ hν2) (κ (cc i j l) • truncatedMk Q m (hwS _ l)) =
            κ (cc i j l) • ∑ s : {s // deg s = shiftBidegree (deg i + deg j)}, κ (fm l s) • truncatedMk Q m (hwS _ s) := by
          intro l
          have hl2 : 0 < (deg l.1).2 := by rw [l.2]; exact hν2
          have hlm : w l.1 ∈ Q.piece (shiftBidegree (deg i + deg j)) := piece_le_shiftBidegree Q _ hν2 (hwS _ l)
          rw [linearMap_quotient_smul, truncatedInclusion_mk Q m _ (hwS _ l) hlm, key5 l.1 hl2 _ (by rw [l.2]) hlm]
        rw [Finset.sum_congr rfl fun l _ => h2 l]
        simp only [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.sum_smul]
        congr 1
        simp only [C2]
        rw [map_sum, ← sum_subtype_eq_sum_of_eq_zero (fun l => deg l = deg i + deg j) (fun l => κ (cc i j l * fm l s))]
        · simp only [map_mul]
        · intro l hl
          have h0 : cc i j l = 0 := by
            by_contra h
            exact hl (cc_ne i j l h)
          simp only [h0, zero_mul, map_zero]
      have hC := huniq _ _ hτle hX C1 C2 e1 e2
      exact congr_fun hC ⟨s, hs⟩
    · refine (Finset.sum_eq_zero ?_).trans (Finset.sum_eq_zero ?_).symm
      · intro l _
        by_cases h : fm i l = 0
        · rw [h, zero_mul]
        · have h' : cc l j s = 0 := by
            by_contra h''
            apply hs
            rw [cc_ne l j s h'', hστ l (fm_ne i l h).2]
          rw [h', mul_zero]
      · intro l _
        by_cases h : cc i j l = 0
        · rw [h, zero_mul]
        · have h' : fm l s = 0 := by
            by_contra h''
            apply hs
            rw [(fm_ne l s h'').2, cc_ne i j l h]
          rw [h', mul_zero]
  refine ⟨⟨r, deg, n₁, hdeg, cc, cc_ne, un, ?_, fm, ?_, flm_c⟩, w, rfl, ?_⟩
  · intro l h
    simp only [un] at h
    split_ifs at h with h1
    · exact h1
    · exact absurd rfl h
  · intro i l h
    obtain ⟨h1, h2⟩ := fm_ne i l h
    exact ⟨(deg i).1, (deg i).2 - 1, Prod.ext rfl (by simp; omega), h2⟩
  refine ⟨hw, hco, ?_, ?_, ?_⟩
  · intro i j hR
    exact (sub_sum_mem_iff_truncatedMk_eq Q q m κ (Q.mul_mem_piece _ _ _ _ (hw i) (hw j)) (fun l : {l // deg l = deg i + deg j} => w l.1)
      (hwS _) _).mpr (key3 i j _ rfl hR _)
  · refine (sub_sum_mem_iff_truncatedMk_eq Q q m κ Q.one_mem_piece (fun l : {l // deg l = 0} => w l.1) (hwS 0) _).mpr ?_
    rw [hco_spec 0 1 (by simp) Q.one_mem_piece]
    refine Finset.sum_congr rfl fun l _ => ?_
    show κ (co 0 1 l) • _ = κ (un l.1) • _
    simp only [un, dif_pos l.2]
  · intro i n n' h
    change deg i = (n, n' + 1) at h
    have hi : 0 < (deg i).2 := by rw [h]; omega
    have ht : (n + 1, n') = shiftBidegree (deg i) := by rw [h]; simp [shiftBidegree]
    have hx : w i ∈ Q.piece (n + 1, n') := by rw [ht]; exact piece_le_shiftBidegree Q _ hi (hw i)
    exact (sub_sum_mem_iff_truncatedMk_eq Q q m κ hx (fun l : {l // deg l = (n + 1, n')} => w l.1) (hwS _) _).mpr
      (key5 i hi _ ht hx)

end

section

lemma isFrobeniusBasisAfterInverting_reindex {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : BigradedData A K) (y : A)
    (m q : ℕ) (ν : ℕ × ℕ) {ι ι' : Type} [Fintype ι] [Fintype ι'] (eq : ι ≃ ι') (b : ι' → K)
    (h : IsFrobeniusBasisAfterInverting Q y m q ν b) : IsFrobeniusBasisAfterInverting Q y m q ν (fun i => b (eq i)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun i => h1 _, fun a ha i => ?_, fun x hx => ?_⟩
  · have h0 := h2 (fun i' => a (eq.symm i')) (by
      rw [← Equiv.sum_comp eq (fun i' => a (eq.symm i') ^ q • b i')]
      simpa using ha) (eq i)
    simpa using h0
  · obtain ⟨t, a, ha⟩ := h3 x hx
    refine ⟨t, fun i => a (eq i), ?_⟩
    rw [Equiv.sum_comp eq (fun i' => a i' ^ q • b i')]
    exact ha

theorem exists_jet_after_localization : Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ExistsJetAfterLocalization := by
  intro k _ _ p _ _ A K _ _ _ _ _ _ _ Q e m n₁ hP _ hM hm
  classical
  let S : Finset (ℕ × ℕ) :=
    (Finset.range (n₁ + 1) ×ˢ Finset.range (n₁ + 1)).filter (fun ν => ν.1 + ν.2 ≤ n₁)
  have hS : ∀ ν : ℕ × ℕ, ν.1 + ν.2 ≤ n₁ → ν ∈ S := by
    intro ν h
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  have hS' : ∀ ν ∈ S, ν.1 + ν.2 ≤ n₁ := by
    intro ν h
    simp only [S, Finset.mem_filter] at h
    exact h.2
  obtain ⟨y, hy, hAy⟩ := exists_frobenius_bases_after_inverting k p Q e m hP hM hm S
  refine ⟨y, hy, ?_⟩
  let _ : Algebra (Localization.Away y) (Localization.Away (algebraMap A K y)) :=
    (Localization.awayMap (algebraMap A K) y).toAlgebra
  intro Q' hIS hMν κ' hκ'
  have hc : ∀ a : A, algebraMap (Localization.Away y) (Localization.Away (algebraMap A K y))
      (algebraMap A (Localization.Away y) a) =
      algebraMap K (Localization.Away (algebraMap A K y)) (algebraMap A K a) := by
    intro a
    rw [RingHom.algebraMap_toAlgebra]
    exact IsLocalization.map_eq _ _
  have hq : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  choose! r b hb using hAy
  let I : Finset ((ℕ × ℕ) × ℕ) := (S ×ˢ Finset.range (S.sup r)).filter (fun x => x.2 < r x.1)
  have hI : ∀ x, x ∈ I ↔ x.1 ∈ S ∧ x.2 < r x.1 := by
    intro x
    simp only [I, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, lt_of_lt_of_le h2 (Finset.le_sup h1)⟩, h2⟩
  let E : Fin I.card ≃ I := I.equivFin.symm
  let bb : ℕ × ℕ → ℕ → K := fun ν j => if h : j < r ν then b ν ⟨j, h⟩ else 0
  have hbb : ∀ ν ν' j (h : ν' = ν) (hj : j < r ν), bb ν' j = b ν ⟨j, hj⟩ := by
    rintro ν ν' j rfl hj
    simp only [bb, dif_pos hj]
  let deg : Fin I.card → ℕ × ℕ := fun i => (E i).1.1
  let w : Fin I.card → Localization.Away (algebraMap A K y) :=
    fun i => algebraMap K _ (bb (E i).1.1 (E i).1.2)
  have hmemI : ∀ i, (E i).1.1 ∈ S ∧ (E i).1.2 < r (E i).1.1 := fun i => (hI _).mp (E i).2
  have hdeg : ∀ i, (deg i).1 + (deg i).2 ≤ n₁ := fun i => hS' _ (hmemI i).1
  have hfib : ∀ ν ∈ S, ∃ eq : {i // deg i = ν} ≃ Fin (r ν), ∀ i, w i.1 = algebraMap K _ (b ν (eq i)) := by
    intro ν hν
    have hlt : ∀ i : {i // deg i = ν}, (E i.1).1.2 < r ν := by
      intro i
      have h := (hmemI i.1).2
      rw [show (E i.1).1.1 = ν from i.2] at h
      exact h
    refine ⟨{ toFun := fun i => ⟨(E i.1).1.2, hlt i⟩
              invFun := fun j => ⟨E.symm ⟨(ν, j.1), (hI _).mpr ⟨hν, j.2⟩⟩, by simp [deg]⟩
              left_inv := ?_
              right_inv := ?_ }, ?_⟩
    · rintro ⟨i, hi⟩
      refine Subtype.ext (E.symm_apply_eq.mpr (Subtype.ext ?_))
      exact Prod.ext hi.symm rfl
    · intro j
      simp
    · intro i
      show algebraMap K _ (bb (E i.1).1.1 (E i.1).1.2) = algebraMap K _ (b ν ⟨(E i.1).1.2, hlt i⟩)
      rw [hbb ν _ _ i.2 (hlt i)]
  have hw : ∀ i, w i ∈ Q'.piece (deg i) := by
    intro i
    rw [hMν]
    refine Submodule.subset_span ⟨_, ?_, rfl⟩
    rw [hbb _ _ _ rfl (hmemI i).2]
    exact (hb _ (hmemI i).1).1 _
  have hco : ∀ ν : ℕ × ℕ, ν.1 + ν.2 ≤ n₁ → ∀ x ∈ Q'.piece ν, ∃! c : {i // deg i = ν} → powerSubalgebra k Q'.baseIdeal (p ^ e),
      x - ∑ i, Rees.quotientLift _ (κ' (c i)) • w i.1 ∈ Q'.baseIdeal ^ m • Q'.piece ν := by
    intro ν hν
    obtain ⟨eq, heq⟩ := hfib ν (hS ν hν)
    have hA := isFrobeniusBasisAfterInverting_reindex Q y m (p ^ e) ν eq (b ν) (hb ν (hS ν hν))
    obtain ⟨t1, t2, t3⟩ := isFrobeniusBasisAfterInverting_of_map hc Q hP hy m (p ^ e) hq Q' hIS ν (hMν ν) _ hA
    exact frobenius_coordinates k p Q' e m κ' hκ' ν (fun i : {i // deg i = ν} => w i.1) (by simp_rw [heq]; exact t1)
      (by simp_rw [heq]; exact t2) (by simp_rw [heq]; exact t3)
  exact exists_jet_of_unique_coordinates Q' (p ^ e) m n₁ I.card κ' deg w hdeg hw hco

end

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

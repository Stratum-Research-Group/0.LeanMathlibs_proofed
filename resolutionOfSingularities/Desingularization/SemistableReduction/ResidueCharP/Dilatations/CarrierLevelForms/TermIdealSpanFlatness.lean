import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.MonoidIdealTermSpan
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.KrullPropertiesAtPoints
open scoped BigOperators NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.EtaleInclusionFlatness
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts

variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {r s : ℕ}

noncomputable def termIdealSpan (e : Fin r → Kˣ) (𝔞 : Set (k × (Fin r → ℤ))) (S : Subalgebra vk.integer K) : Set K := span S {x | ∃ q ∈ 𝔞, x = monomialTerm e q}

def unitFace (Q : Set (k × (Fin r → ℤ))) (e : Fin r → Kˣ) (S : Subalgebra vk.integer K) : Set (k × (Fin r → ℤ)) := {q | q ∈ nonzeroPairs Q ∧ IsUnitIn S (monomialTerm e q)}

def FlatEquational (P S : Subalgebra vk.integer K) : Prop :=
  ∀ (ι : Type) [Fintype ι] (f x : ι → K), (∀ i, f i ∈ P) → (∀ i, x i ∈ S) → ∑ i, f i * x i = 0 →
    ∃ (m : ℕ) (a : ι → Fin m → K) (y : Fin m → K), (∀ i j, a i j ∈ P) ∧ (∀ j, y j ∈ S) ∧ (∀ i, x i = ∑ j, a i j * y j) ∧ ∀ j, ∑ i, f i * a i j = 0

theorem flat_of_isEtaleInclusion {P A S : Subalgebra vk.integer K} (hPA : P ≤ A) (hEt : IsEtaleInclusion P A hPA) (hS : S ∈ spec A) (hle : P ≤ S) :
    @Module.Flat P S _ _ (Subalgebra.inclusion hle).toRingHom.toAlgebra.toModule := by
  obtain ⟨p, hp, rfl⟩ := hS
  have hle' : A ≤ localizationAt A p := fun _ hx => Algebra.subset_adjoin (Or.inl hx)
  let i1 : Algebra P A := (Subalgebra.inclusion hPA).toRingHom.toAlgebra
  let i2 : Algebra A (localizationAt A p) := (Subalgebra.inclusion hle').toRingHom.toAlgebra
  let i3 : Algebra P (localizationAt A p) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have t1 : IsScalarTower P A (localizationAt A p) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have e1 : Algebra.Etale P A := hEt
  have f1 : Module.Flat P A := inferInstance
  have l1 : IsLocalization p.primeCompl (localizationAt A p) := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.isLocalizationAtPrime_localizationAt hp hle'
  have f2 : Module.Flat A (localizationAt A p) := IsLocalization.flat _ p.primeCompl
  exact Module.Flat.trans P A _

theorem flatEquational_of_isEtaleInclusion {P A S : Subalgebra vk.integer K} (hPA : P ≤ A) (hEt : IsEtaleInclusion P A hPA) (hS : S ∈ spec A) (hle : P ≤ S) : FlatEquational P S := by
  letI i3 : Algebra P S := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  letI : SMul P S := i3.toSMul
  have f3 : Module.Flat P S := flat_of_isEtaleInclusion hPA hEt hS hle
  intro ι _ f x hf hx h
  have hsm : ∀ i, (((⟨f i, hf i⟩ : P) • (⟨x i, hx i⟩ : S) : S) : K) = f i * x i := fun i => rfl
  have hrel : ∑ i, (⟨f i, hf i⟩ : P) • (⟨x i, hx i⟩ : S) = 0 := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    simp only [hsm]
    exact h
  obtain ⟨m, a, y, h1, h2⟩ := @Module.Flat.isTrivialRelation_of_sum_smul_eq_zero P S _ _ Algebra.toModule f3 ι _ _ _ hrel
  refine ⟨m, fun i j => a i j, fun j => y j, fun i j => (a i j).2, fun j => (y j).2, fun i => ?_, fun j => ?_⟩
  · have := congrArg Subtype.val (h1 i)
    rw [AddSubmonoidClass.coe_finsetSum] at this
    exact this
  · have := congrArg Subtype.val (h2 j)
    rw [AddSubmonoidClass.coe_finsetSum] at this
    exact this

variable {Q 𝔞 𝔟 : Set (k × (Fin r → ℤ))} {e : Fin r → Kˣ} {z : Fin s → K} {S : Subalgebra vk.integer K}

theorem termIdealSpan_mono (h : 𝔞 ⊆ 𝔟) : termIdealSpan e 𝔞 S ⊆ termIdealSpan e 𝔟 S :=
  Submodule.span_mono fun _ ⟨q, hq, hx⟩ => ⟨q, h hq, hx⟩

theorem monomialTerm_mem_termIdealSpan {q : k × (Fin r → ℤ)} (h : q ∈ 𝔟) : monomialTerm e q ∈ termIdealSpan e 𝔟 S := Submodule.subset_span ⟨q, h, rfl⟩

theorem add_mem_termIdealSpan {x y : K} (hx : x ∈ termIdealSpan e 𝔟 S) (hy : y ∈ termIdealSpan e 𝔟 S) : x + y ∈ termIdealSpan e 𝔟 S := Submodule.add_mem _ hx hy

theorem sub_mem_termIdealSpan {x y : K} (hx : x ∈ termIdealSpan e 𝔟 S) (hy : y ∈ termIdealSpan e 𝔟 S) : x - y ∈ termIdealSpan e 𝔟 S := Submodule.sub_mem _ hx hy

theorem mul_mem_termIdealSpan {x y : K} (hx : x ∈ S) (hy : y ∈ termIdealSpan e 𝔟 S) : x * y ∈ termIdealSpan e 𝔟 S := Submodule.smul_mem _ (⟨x, hx⟩ : S) hy

theorem sum_mem_termIdealSpan {ι : Type*} (t : Finset ι) (x : ι → K) (h : ∀ i ∈ t, x i ∈ termIdealSpan e 𝔟 S) : ∑ i ∈ t, x i ∈ termIdealSpan e 𝔟 S := Submodule.sum_mem _ h

theorem termIdealSpan_subset (hPS : monoidTermAlgebra (vk := vk) e Q z (Fin.elim0 : Fin 0 → K) ≤ S) (h𝔟 : 𝔟 ⊆ nonzeroPairs Q) : termIdealSpan e 𝔟 S ⊆ S := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x h => obtain ⟨q, hq, rfl⟩ := h; exact hPS (monomialTerm_mem_monoidTermAlgebra (h𝔟 hq).1)
  | zero => exact S.zero_mem
  | add x y _ _ hx hy => exact S.add_mem hx hy
  | smul c x _ hx => exact S.mul_mem c.2 hx

theorem mem_termIdealSpan_of_mem_termSpan (hPS : monoidTermAlgebra (vk := vk) e Q z (Fin.elim0 : Fin 0 → K) ≤ S) {𝔠 : Set (k × (Fin r → ℤ))} {x : K} (hx : x ∈ termSpan vk e z 𝔠) :
    x ∈ termIdealSpan e 𝔠 S := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨q, hq, β, rfl⟩ := h
    rw [mul_comm]
    exact mul_mem_termIdealSpan (hPS (varMonomial_mem_monoidTermAlgebra e Q z β)) (monomialTerm_mem_termIdealSpan hq)
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact add_mem_termIdealSpan hx hy
  | smul c x _ hx => rw [Algebra.smul_def]; exact mul_mem_termIdealSpan (S.algebraMap_mem c) hx

theorem monomialTerm_mem_termSpan {q : k × (Fin r → ℤ)} (h : q ∈ 𝔟) : monomialTerm e q ∈ termSpan vk e z 𝔟 :=
  Submodule.subset_span ⟨q, h, 0, by rw [varMonomial_zero, mul_one]⟩

theorem exists_sum_eq_of_mem_termIdealSpan {x : K} (hx : x ∈ termIdealSpan e 𝔟 S) :
    ∃ (n : ℕ) (c : Fin n → K) (q : Fin n → k × (Fin r → ℤ)), (∀ i, c i ∈ S) ∧ (∀ i, q i ∈ 𝔟) ∧ x = ∑ i, monomialTerm e (q i) * c i := by
  obtain ⟨n, c, g, h⟩ := Submodule.mem_span_set'.1 hx
  choose q hq hg using fun i => (g i).2
  refine ⟨n, fun i => c i, q, fun i => (c i).2, hq, ?_⟩
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hg i, mul_comm]
  rfl

theorem mem_termIdealSpan_colon_of_monomialTerm_mul_mem (hQ : IsValuedMonoid vk Q) (hI : LinearIndependent k (basisElem e z)) (h𝔟 : IsMonoidIdeal Q 𝔟)
    (hPS : monoidTermAlgebra (vk := vk) e Q z (Fin.elim0 : Fin 0 → K) ≤ S) (hF : FlatEquational (monoidTermAlgebra (vk := vk) e Q z (Fin.elim0 : Fin 0 → K)) S)
    {q : k × (Fin r → ℤ)} (hq : q ∈ nonzeroPairs Q) {x : K} (hx : x ∈ S) (h : monomialTerm e q * x ∈ termIdealSpan e 𝔟 S) : x ∈ termIdealSpan e (colon Q 𝔟 q) S := by
  obtain ⟨n, c, p, hc, hp, hsum⟩ := exists_sum_eq_of_mem_termIdealSpan h
  obtain ⟨m, a, y, ha, hy, h1, h2⟩ := hF (Option (Fin n)) (fun o => o.elim (monomialTerm e q) fun i => -monomialTerm e (p i)) (fun o => o.elim x c)
    (by rintro (_ | i)
        · exact monomialTerm_mem_monoidTermAlgebra hq.1
        · exact Subalgebra.neg_mem _ (monomialTerm_mem_monoidTermAlgebra (h𝔟.1 (hp i)).1))
    (by rintro (_ | i)
        · exact hx
        · exact hc i)
    (by rw [Fintype.sum_option]; simp only [Option.elim_none, Option.elim_some, neg_mul, Finset.sum_neg_distrib]; rw [hsum, add_neg_cancel])
  have hx' : x = ∑ j, a none j * y j := h1 none
  rw [hx']
  refine sum_mem_termIdealSpan _ _ fun j _ => ?_
  rw [mul_comm]
  refine mul_mem_termIdealSpan (hy j) (mem_termIdealSpan_of_mem_termSpan hPS (mem_termSpan_colon_of_monomialTerm_mul_mem hQ hI h𝔟 hq.2 (mem_termSpan_nonzeroPairs_of_mem_monoidTermAlgebra hQ (ha none j)) ?_))
  have h3 := h2 j
  rw [Fintype.sum_option] at h3
  simp only [Option.elim_none, Option.elim_some, neg_mul, Finset.sum_neg_distrib] at h3
  rw [add_neg_eq_zero] at h3
  rw [h3]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [mul_comm]
  exact mul_mem_termSpan h𝔟 (mem_termSpan_nonzeroPairs_of_mem_monoidTermAlgebra hQ (ha (some i) j)) (monomialTerm_mem_termSpan (hp i))

theorem mem_termIdealSpan_inter (hQ : IsValuedMonoid vk Q) (hI : LinearIndependent k (basisElem e z)) (h𝔞 : IsMonoidIdeal Q 𝔞) (h𝔟 : IsMonoidIdeal Q 𝔟)
    (hPS : monoidTermAlgebra (vk := vk) e Q z (Fin.elim0 : Fin 0 → K) ≤ S) (hF : FlatEquational (monoidTermAlgebra (vk := vk) e Q z (Fin.elim0 : Fin 0 → K)) S)
    {x : K} (h1 : x ∈ termIdealSpan e 𝔞 S) (h2 : x ∈ termIdealSpan e 𝔟 S) : x ∈ termIdealSpan e (𝔞 ∩ 𝔟) S := by
  obtain ⟨n, c, p, hc, hp, hsum⟩ := exists_sum_eq_of_mem_termIdealSpan h1
  obtain ⟨n', c', p', hc', hp', hsum'⟩ := exists_sum_eq_of_mem_termIdealSpan h2
  obtain ⟨m, a, y, ha, hy, h3, h4⟩ := hF (Fin n ⊕ Fin n') (Sum.elim (fun i => monomialTerm e (p i)) fun i => -monomialTerm e (p' i)) (Sum.elim c c')
    (by rintro (i | i)
        · exact monomialTerm_mem_monoidTermAlgebra (h𝔞.1 (hp i)).1
        · exact Subalgebra.neg_mem _ (monomialTerm_mem_monoidTermAlgebra (h𝔟.1 (hp' i)).1))
    (by rintro (i | i)
        · exact hc i
        · exact hc' i)
    (by rw [Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib]; rw [← hsum, ← hsum', add_neg_cancel])
  have hx' : x = ∑ j, y j * ∑ i, monomialTerm e (p i) * a (Sum.inl i) j := by
    rw [hsum]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := h3 (Sum.inl i)
    simp only [Sum.elim_inl] at this
    rw [this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hx']
  refine sum_mem_termIdealSpan _ _ fun j _ => mul_mem_termIdealSpan (hy j) (mem_termIdealSpan_of_mem_termSpan hPS (mem_termSpan_inter hQ hI h𝔞 h𝔟 ?_ ?_))
  · refine Submodule.sum_mem _ fun i _ => ?_
    rw [mul_comm]
    exact mul_mem_termSpan h𝔞 (mem_termSpan_nonzeroPairs_of_mem_monoidTermAlgebra hQ (ha _ j)) (monomialTerm_mem_termSpan (hp i))
  · have h5 := h4 j
    rw [Fintype.sum_sum_type] at h5
    simp only [Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib] at h5
    rw [add_neg_eq_zero] at h5
    rw [h5]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [mul_comm]
    exact mul_mem_termSpan h𝔟 (mem_termSpan_nonzeroPairs_of_mem_monoidTermAlgebra hQ (ha _ j)) (monomialTerm_mem_termSpan (hp' i))

theorem exists_isUnitIn_monomialTerm_of_one_mem_termIdealSpan (hPS : monoidTermAlgebra (vk := vk) e Q z (Fin.elim0 : Fin 0 → K) ≤ S) (hloc : span S (nonunitsIn S) = nonunitsIn S) (h𝔟 : 𝔟 ⊆ nonzeroPairs Q)
    (h : (1 : K) ∈ termIdealSpan e 𝔟 S) : ∃ u ∈ 𝔟, IsUnitIn S (monomialTerm e u) := by
  by_contra hcon
  push Not at hcon
  have hsub : termIdealSpan e 𝔟 S ⊆ nonunitsIn S := by
    rw [← hloc]
    refine Submodule.span_mono ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨hPS (monomialTerm_mem_monoidTermAlgebra (h𝔟 hq).1), hcon q hq⟩
  exact (hsub h).2 ⟨S.one_mem, one_ne_zero, by rw [inv_one]; exact S.one_mem⟩

theorem exists_unitFace_pairMul_mem_of_monomialTerm_mem (hQ : IsValuedMonoid vk Q) (hI : LinearIndependent k (basisElem e z)) (h𝔟 : IsMonoidIdeal Q 𝔟)
    (hPS : monoidTermAlgebra (vk := vk) e Q z (Fin.elim0 : Fin 0 → K) ≤ S) (hF : FlatEquational (monoidTermAlgebra (vk := vk) e Q z (Fin.elim0 : Fin 0 → K)) S)
    (hloc : span S (nonunitsIn S) = nonunitsIn S) {q : k × (Fin r → ℤ)} (hq : q ∈ nonzeroPairs Q) (h : monomialTerm e q ∈ termIdealSpan e 𝔟 S) : ∃ u ∈ unitFace Q e S, pairMul q u ∈ 𝔟 := by
  have h1 : (1 : K) ∈ termIdealSpan e (colon Q 𝔟 q) S := mem_termIdealSpan_colon_of_monomialTerm_mul_mem hQ hI h𝔟 hPS hF hq S.one_mem (by rwa [mul_one])
  obtain ⟨u, hu, hU⟩ := exists_isUnitIn_monomialTerm_of_one_mem_termIdealSpan hPS hloc (by intro _ h; exact h.1) h1
  exact ⟨u, ⟨hu.1, hU⟩, hu.2⟩

end Desingularization.SemistableReduction.LevelIdeals.EtaleInclusionFlatness

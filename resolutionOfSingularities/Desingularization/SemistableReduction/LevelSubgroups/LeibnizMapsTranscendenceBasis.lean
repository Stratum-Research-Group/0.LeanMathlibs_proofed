import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelSubgroups.AnalyticFrames
import Desingularization.SemistableReduction.TaylorPolydiscs.UniversalPolydiscFiber
import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.AlmostOrthogonalPBasis
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.FiberBlockHomogeneity
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L] {N : Type u} [AddCommGroup N] [Module L N]

structure IsLeibnizMap (k : Type u) [Field k] [Algebra k L] (δ : L → N) : Prop where
  add : ∀ a b, δ (a + b) = δ a + δ b
  mul : ∀ a b, δ (a * b) = a • δ b + b • δ a
  alg : ∀ c : k, δ (algebraMap k L c) = 0

namespace IsLeibnizMap
variable {δ : L → N}

lemma map_zero (hδ : IsLeibnizMap k δ) : δ 0 = 0 := by
  have := hδ.add 0 0; simp only [add_zero] at this; exact left_eq_add.mp this

lemma map_one (hδ : IsLeibnizMap k δ) : δ 1 = 0 := by simpa using hδ.alg 1

lemma map_pow_succ (hδ : IsLeibnizMap k δ) (x : L) (e : ℕ) : δ (x ^ (e + 1)) = (((e + 1 : ℕ) : L) * x ^ e) • δ x := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, hδ.mul, ih, smul_smul, ← add_smul]
    congr 1; push_cast; ring

lemma map_inv_eq_zero (hδ : IsLeibnizMap k δ) {x : L} (hx : δ x = 0) : δ x⁻¹ = 0 := by
  rcases eq_or_ne x 0 with rfl | h0
  · simpa using hδ.map_zero
  have h1 := hδ.mul x x⁻¹
  rw [mul_inv_cancel₀ h0, hδ.map_one, hx, smul_zero, add_zero] at h1
  exact (smul_eq_zero.1 h1.symm).resolve_left h0

def ker (hδ : IsLeibnizMap k δ) : IntermediateField k L where
  carrier := {x | δ x = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [hδ.mul, ha, hb, smul_zero, smul_zero, add_zero]
  add_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [hδ.add, ha, hb, add_zero]
  algebraMap_mem' c := hδ.alg c
  inv_mem' x hx := hδ.map_inv_eq_zero hx

lemma map_aeval_of_forall_mem_eq_zero (hδ : IsLeibnizMap k δ) {F : IntermediateField k L} (hF : ∀ x ∈ F, δ x = 0)
    (f : Polynomial F) (h : L) :
    δ (Polynomial.aeval h f) = Polynomial.aeval h (Polynomial.derivative f) • δ h := by
  induction f using Polynomial.induction_on with
  | C c =>
    rw [Polynomial.aeval_C, Polynomial.derivative_C, _root_.map_zero, zero_smul]
    exact hF _ c.2
  | add f g hf hg => rw [_root_.map_add, hδ.add, hf, hg, Polynomial.derivative_add, _root_.map_add, add_smul]
  | monomial e c _ =>
    have hc : δ (algebraMap F L c) = 0 := hF _ c.2
    rw [_root_.map_mul, _root_.map_pow, Polynomial.aeval_C, Polynomial.aeval_X, hδ.mul, hc, smul_zero,
      add_zero, hδ.map_pow_succ, Polynomial.derivative_C_mul_X_pow, _root_.map_mul, Polynomial.aeval_C,
      _root_.map_pow, Polynomial.aeval_X, smul_smul, _root_.map_mul, map_natCast]
    simp only [Nat.add_sub_cancel]
    congr 1; ring

lemma eq_zero_of_map_basis_eq_zero {n : ℕ} {s : Fin n → L} (hs : IsSeparatingTranscendenceBasis k s) (hδ : IsLeibnizMap k δ)
    (hD : ∀ i, δ (s i) = 0) (h : L) : δ h = 0 := by
  set F := IntermediateField.adjoin k (Set.range s)
  have hF : F ≤ hδ.ker := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩; exact hD i
  have h0 := hδ.map_aeval_of_forall_mem_eq_zero (fun x hx => hF hx) (minpoly F h) h
  rw [minpoly.aeval, hδ.map_zero] at h0
  have hne : Polynomial.aeval h (Polynomial.derivative (minpoly F h)) ≠ 0 :=
    (hs.2 h).aeval_derivative_ne_zero (minpoly.aeval F h)
  exact (smul_eq_zero.1 h0.symm).resolve_left hne

lemma sub {δ' : L → N} (hδ : IsLeibnizMap k δ) (hδ' : IsLeibnizMap k δ') : IsLeibnizMap k (fun x => δ x - δ' x) where
  add a b := by rw [hδ.add, hδ'.add]; abel
  mul a b := by rw [hδ.mul, hδ'.mul, smul_sub, smul_sub]; abel
  alg c := by rw [hδ.alg, hδ'.alg, sub_zero]

lemma sum {ι : Type*} (s : Finset ι) {δs : ι → L → N} (h : ∀ i ∈ s, IsLeibnizMap k (δs i)) :
    IsLeibnizMap k (fun x => ∑ i ∈ s, δs i x) where
  add a b := by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i hi => (h i hi).add a b
  mul a b := by
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => (h i hi).mul a b
  alg c := Finset.sum_eq_zero fun i hi => (h i hi).alg c

lemma of_derivation_smul (d : Derivation k L L) (w : N) : IsLeibnizMap k (fun x => d x • w) where
  add a b := by rw [_root_.map_add, add_smul]
  mul a b := by rw [Derivation.leibniz, add_smul, smul_eq_mul, smul_eq_mul, mul_smul, mul_smul]
  alg c := by rw [Derivation.map_algebraMap, zero_smul]

lemma eq_sum_smul_map_basis {n : ℕ} {s : Fin n → L} (hs : IsSeparatingTranscendenceBasis k s) (d : Fin n → Derivation k L L)
    (hd : ∀ i l, d i (s l) = if l = i then 1 else 0) (hδ : IsLeibnizMap k δ) (h : L) :
    δ h = ∑ i, d i h • δ (s i) := by
  classical
  have H := (hδ.sub (IsLeibnizMap.sum Finset.univ (fun i _ => of_derivation_smul (d i) (δ (s i))))).eq_zero_of_map_basis_eq_zero hs ?_ h
  · exact sub_eq_zero.1 H
  · intro l
    simp only [hd, ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_eq Finset.univ l (fun x => δ (s x)), if_pos (Finset.mem_univ _), sub_self]

end IsLeibnizMap
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

def powPreimage (N : IntermediateField k K) (a : ℕ) : IntermediateField k K where
  carrier := {x | x ^ p ^ a ∈ N}
  mul_mem' {x y} hx hy := by simp only [Set.mem_ofPred_eq, mul_pow] at *; exact N.mul_mem hx hy
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at *; rw [add_pow_char_pow]; exact N.add_mem hx hy
  algebraMap_mem' c := by simp only [Set.mem_ofPred_eq]; rw [← map_pow]; exact N.algebraMap_mem _
  inv_mem' x hx := by simp only [Set.mem_ofPred_eq] at *; rw [inv_pow]; exact N.inv_mem hx

lemma isIntegral_adjoin_range_pow {n : ℕ} {t : Fin n → K} (ht : IsSeparatingTranscendenceBasis k t) (a : ℕ) (g : K) :
    IsIntegral (IntermediateField.adjoin k (Set.range fun i => t i ^ p ^ a)) g := by
  set N := IntermediateField.adjoin k (Set.range fun i => t i ^ p ^ a)
  set F := IntermediateField.adjoin k (Set.range t)
  have hFt : F ≤ powPreimage (p := p) N a := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin k _ ⟨i, rfl⟩
  let φ : F →+* N :=
    { toFun := fun c => ⟨(c : K) ^ p ^ a, hFt c.2⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp [mul_pow]
      map_zero' := by ext; simp [hp.out.ne_zero]
      map_add' := fun x y => by ext; simp [add_pow_char_pow] }
  have hint : IsIntegral F g := (ht.2 g).isIntegral
  have hmon := minpoly.monic hint
  have hcomp : (algebraMap N K).comp φ = (iterateFrobenius K p a).comp (algebraMap F K) := by
    ext c; simp [φ, iterateFrobenius_def]
  have hq : IsIntegral N (g ^ p ^ a) := by
    refine ⟨(minpoly F g).map φ, hmon.map φ, ?_⟩
    rw [Polynomial.eval₂_map, hcomp, show g ^ p ^ a = iterateFrobenius K p a g by
      rw [iterateFrobenius_def], ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
  exact IsIntegral.of_pow (pow_pos hp.out.pos a) hq

theorem essFiniteType_of_pow_mem [Algebra.EssFiniteType k K] {n : ℕ} {t : Fin n → K} (ht : IsSeparatingTranscendenceBasis k t)
    (M : IntermediateField k K) (a : ℕ) (hpow : ∀ g : K, g ^ p ^ a ∈ M) : Algebra.EssFiniteType k M := by
  set N := IntermediateField.adjoin k (Set.range fun i => t i ^ p ^ a)
  have hFieldLe : N ≤ M := by
    rw [IntermediateField.adjoin_le_iff]; rintro _ ⟨i, rfl⟩; exact hpow _
  have : Algebra.IsIntegral N K := ⟨isIntegral_adjoin_range_pow ht a⟩
  have : Algebra.EssFiniteType N K := Algebra.EssFiniteType.of_comp k N K
  have : Module.Finite N K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  obtain ⟨S, hSf, hS⟩ := IntermediateField.fg_def.1 (IntermediateField.fg_of_noetherian
    (IntermediateField.extendScalars hFieldLe))
  have hM : M = N ⊔ IntermediateField.adjoin k S := by
    rw [← IntermediateField.restrictScalars_adjoin_eq_sup, hS, IntermediateField.extendScalars_restrictScalars]
  rw [IntermediateField.essFiniteType_iff, hM]
  exact IntermediateField.fg_sup (IntermediateField.fg_adjoin_of_finite (Set.finite_range _))
    (IntermediateField.fg_adjoin_of_finite hSf)

end

lemma exists_injective_det_submatrix_ne_zero {j n : ℕ} {F : Type u} [Field F] (A : Matrix (Fin j) (Fin n) F)
    (W : Matrix (Fin n) (Fin j) F) (h : A * W = 1) :
    ∃ e : Fin j → Fin n, Function.Injective e ∧ (A.submatrix id e).det ≠ 0 := by
  classical
  let cols : Fin n → (Fin j → F) := fun i m => A m i
  have hsp : Submodule.span F (Set.range cols) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = ∑ i, (∑ l, W i l * v l) • cols i := by
      funext m
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cols, Finset.sum_mul]
      rw [Finset.sum_comm]
      have : ∀ l, ∑ i, W i l * v l * A m i = (A * W) m l * v l := by
        intro l; rw [Matrix.mul_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      simp_rw [this, h, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        if_true]
    rw [hv]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨κ, a, ha, hsp', hli⟩ := exists_linearIndependent'.{0} F cols
  have : Finite κ := Finite.of_injective a ha
  haveI : Fintype κ := Fintype.ofFinite κ
  let b := Module.Basis.mk hli (by rw [hsp', hsp])
  have hcard : Fintype.card κ = j := by
    have := Module.finrank_eq_card_basis b
    simpa using this.symm
  let eq : κ ≃ Fin j := Fintype.equivFinOfCardEq hcard
  refine ⟨a ∘ eq.symm, ha.comp eq.symm.injective, ?_⟩
  have hli2 : LinearIndependent F (A.submatrix id (a ∘ eq.symm)).col := by
    have : (A.submatrix id (a ∘ eq.symm)).col = (cols ∘ a) ∘ eq.symm := by
      funext c m; rfl
    rw [this]; exact hli.comp _ eq.symm.injective
  have hu := Matrix.linearIndependent_cols_iff_isUnit.1 hli2
  exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero

theorem eq_zero_of_det_ne_zero {L N ι : Type*} [Field L] [AddCommGroup N] [Module L N] [Fintype ι] [DecidableEq ι]
    (a : Matrix ι ι L) (hdet : a.det ≠ 0) (m : ι → N) (h : ∀ i, ∑ l, a i l • m l = 0) (j : ι) :
    m j = 0 := by
  have h1 : ∑ i, a.adjugate j i • ∑ l, a i l • m l = a.det • m j := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    have h2 : ∀ l, ∑ i, a.adjugate j i * a i l = (a.adjugate * a) j l := fun l => rfl
    simp_rw [h2, Matrix.adjugate_mul]
    simp [Matrix.one_apply, ite_smul]
  have h3 : a.det • m j = 0 := by
    rw [← h1]; simp [h]
  exact (smul_eq_zero.1 h3).resolve_left hdet

lemma card_frameIndex_eq_sub (n j : ℕ) : Fintype.card (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) = n - j := by
  rw [← Fintype.card_fin (n - j)]
  exact Fintype.card_congr
    { toFun := fun m => ⟨m.1 - j, by have := m.1.2; omega⟩
      invFun := fun i => ⟨⟨i + j, by have := i.2; omega⟩, by simp⟩
      left_inv := fun m => by ext; simp; have := m.2; omega
      right_inv := fun i => by ext; simp }

lemma card_compl_range (n j : ℕ) (e : Fin j → Fin n) (he : Function.Injective e) :
    Fintype.card {i : Fin n // i ∉ Set.range e} = n - j := by
  classical
  rw [Fintype.card_subtype_compl, Fintype.card_fin, ← Fintype.card_congr (Equiv.ofInjective e he),
    Fintype.card_fin]

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {p : ℕ} [hp : Fact p.Prime]

lemma isTranscendenceBasis_of_isSeparatingTranscendenceBasis {n : ℕ} {t : Fin n → K} (ht : IsSeparatingTranscendenceBasis k t) : IsTranscendenceBasis k t := by
  refine ht.1.isTranscendenceBasis_iff_isAlgebraic.2 ?_
  have : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range t)) K :=
    ⟨fun g => (ht.2 g).isIntegral.isAlgebraic⟩
  exact (IntermediateField.isAlgebraic_adjoin_iff_top).1 this

lemma trdeg_eq_of_pow_mem [CharP K p] {n : ℕ} {t : Fin n → K} (ht : IsSeparatingTranscendenceBasis k t)
    (M : IntermediateField k K) (a : ℕ) (hpow : ∀ g : K, g ^ p ^ a ∈ M) :
    Algebra.trdeg k M = n := by
  have hK : Algebra.trdeg k K = n := by
    have := (isTranscendenceBasis_of_isSeparatingTranscendenceBasis ht).lift_cardinalMk_eq_trdeg; simpa using this.symm
  have : Algebra.IsAlgebraic M K := ⟨fun g => (IsIntegral.of_pow (pow_pos hp.out.pos a)
    (isIntegral_algebraMap (R := M) (x := (⟨g ^ p ^ a, hpow g⟩ : M)))).isAlgebraic⟩
  rw [← hK, ← trdeg_add_eq k M (A := K), trdeg_eq_zero (R := M) (A := K), add_zero]

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {p : ℕ} [hp : Fact p.Prime]

lemma exists_derivations_dual_to_basis [Desingularization.PerfectBaseField k] [CharP k p] {L : Type u} [Field L] [Algebra k L] {n : ℕ}
    {s : Fin n → L} (hs : IsSeparatingTranscendenceBasis k s) :
    ∃ d : Fin n → Derivation k L L, ∀ i l, d i (s l) = if l = i then 1 else 0 := by
  obtain ⟨T, hT0, hT1, -⟩ := existsTaylorMapWithHasseBound (k := k) (p := p) L n s hs
  exact ⟨fun i => AlmostOrthogonalPBasis.taylorDerivation T hT0 i, fun i l => AlmostOrthogonalPBasis.taylorDerivation_apply_coord T hT0 s hT1 i l⟩

theorem exists_isSeparatingTranscendenceBasis_of_pow_mem [Desingularization.PerfectBaseField k] [CharP k p] [Algebra.EssFiniteType k K] {n j : ℕ}
    (hj : j ≤ n) {t : Fin n → K} (ht : IsSeparatingTranscendenceBasis k t) (M : IntermediateField k K) (a : ℕ)
    (hpow : ∀ g : K, g ^ p ^ a ∈ M) (hb : ∀ m : Fin j, t (Fin.castLE hj m) ∈ M) :
    ∃ x : Fin n → M, IsSeparatingTranscendenceBasis k x ∧ ∀ m : Fin j, (x (Fin.castLE hj m) : K) = t (Fin.castLE hj m) := by
  classical
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : Algebra.EssFiniteType k M := essFiniteType_of_pow_mem ht M a hpow
  have htr : Algebra.trdeg k M = n := trdeg_eq_of_pow_mem ht M a hpow
  obtain ⟨s0, hs0, hsep0⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k M
  have hcard : Fintype.card s0 = n := by
    have := hs0.lift_cardinalMk_eq_trdeg
    rw [htr] at this
    simpa using this
  let e0 : Fin n ≃ s0 := (Fintype.equivFinOfCardEq hcard).symm
  let s : Fin n → M := fun i => (e0 i : M)
  have hrange : Set.range s = (s0 : Set M) := by
    ext z; constructor
    · rintro ⟨i, rfl⟩; exact (e0 i).2
    · intro hz; exact ⟨e0.symm ⟨z, hz⟩, by simp [s]⟩
  have hs : IsSeparatingTranscendenceBasis k s := by
    refine ⟨hs0.1.comp e0 e0.injective, fun g => ?_⟩
    rw [hrange]; exact Algebra.IsSeparable.isSeparable _ g
  obtain ⟨dM, hdM⟩ := exists_derivations_dual_to_basis (p := p) hs
  obtain ⟨dK, hdK⟩ := exists_derivations_dual_to_basis (p := p) ht
  let bM : Fin j → M := fun m => ⟨t (Fin.castLE hj m), hb m⟩
  let A : Matrix (Fin j) (Fin n) M := fun m i => dM i (bM m)
  have hDer : ∀ l : Fin n, IsLeibnizMap k (fun h : M => dK l (h : K)) := fun l =>
    { add := fun a b => by simp
      mul := fun a b => by
        simp only [IntermediateField.coe_mul, Derivation.leibniz, smul_eq_mul, Algebra.smul_def]; rfl
      alg := fun c => by
        rw [show ((algebraMap k M c : M) : K) = algebraMap k K c from rfl, Derivation.map_algebraMap] }
  have hAW : A.map (algebraMap M K) * (Matrix.of fun i l => dK (Fin.castLE hj l) (s i : K)) = 1 := by
    ext m l
    have := (hDer (Fin.castLE hj l)).eq_sum_smul_map_basis hs dM hdM (bM m)
    simp only [bM] at this
    rw [hdK] at this
    simp only [(Fin.castLE_injective hj).eq_iff] at this
    rw [Matrix.mul_apply, Matrix.one_apply, this]
    simp only [Matrix.of_apply, A, bM, Algebra.smul_def]
    rfl
  obtain ⟨e, he, hdet⟩ := exists_injective_det_submatrix_ne_zero _ _ hAW
  have hdetM : (A.submatrix id e).det ≠ 0 := by
    intro h0; apply hdet
    have : (A.map (algebraMap M K)).submatrix id e = (algebraMap M K).mapMatrix (A.submatrix id e) := rfl
    rw [this, ← RingHom.map_det, h0, map_zero]
  let φ : Desingularization.NonarchimedeanAnalysis.FrameIndex n j ≃ {i : Fin n // i ∉ Set.range e} :=
    Fintype.equivOfCardEq (by rw [card_frameIndex_eq_sub n j, card_compl_range n j e he])
  let x : Fin n → M := fun i => if h : (i : ℕ) < j then bM ⟨i, h⟩ else s (φ ⟨i, not_lt.1 h⟩).1
  have hxb : ∀ m : Fin j, x (Fin.castLE hj m) = bM m := fun m => by
    simp only [x, Fin.val_castLE, dif_pos m.2]
  have hxs : ∀ i : Fin n, i ∉ Set.range e → ∃ l, x l = s i := by
    intro i hi
    refine ⟨(φ.symm ⟨i, hi⟩).1, ?_⟩
    have h1 : ¬ (((φ.symm ⟨i, hi⟩).1 : Fin n) : ℕ) < j := not_lt.2 (φ.symm ⟨i, hi⟩).2
    simp only [x, dif_neg h1, Subtype.coe_eta, Equiv.apply_symm_apply]
  refine ⟨x, ?_, fun m => by rw [hxb]⟩
  set F := IntermediateField.adjoin k (Set.range x)
  have hD : IsLeibnizMap k (fun h : M => KaehlerDifferential.D F M h) :=
    { add := fun a b => map_add _ a b
      mul := fun a b => Derivation.leibniz _ a b
      alg := fun c => by
        show KaehlerDifferential.D F M (algebraMap k M c) = 0
        rw [IsScalarTower.algebraMap_apply k F M, Derivation.map_algebraMap] }
  have hx0 : ∀ l, KaehlerDifferential.D F M (x l) = 0 := fun l => by
    have : x l = algebraMap F M ⟨x l, IntermediateField.subset_adjoin k _ ⟨l, rfl⟩⟩ := rfl
    rw [this, Derivation.map_algebraMap]
  have hnot : ∀ i, i ∉ Set.range e → KaehlerDifferential.D F M (s i) = 0 := by
    intro i hi; obtain ⟨l, hl⟩ := hxs i hi; rw [← hl]; exact hx0 l
  have hall : ∀ i, KaehlerDifferential.D F M (s i) = 0 := by
    intro i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨c, rfl⟩ := hi
      have hsys : ∀ m : Fin j,
          ∑ c', (A.submatrix id e) m c' • KaehlerDifferential.D F M (s (e c')) = 0 := by
        intro m
        have hg := hD.eq_sum_smul_map_basis hs dM hdM (bM m)
        rw [← hxb m, hx0, hxb m] at hg
        rw [hg]
        exact Fintype.sum_of_injective e he _ (fun i => dM i (bM m) • KaehlerDifferential.D F M (s i))
          (fun i hi => by rw [hnot i hi, smul_zero]) (fun c' => rfl)
      exact eq_zero_of_det_ne_zero _ hdetM _ hsys c
    · exact hnot i hi
  have hzero : ∀ h : M, KaehlerDifferential.D F M h = 0 := hD.eq_zero_of_map_basis_eq_zero hs hall
  have htop : (⊤ : Submodule M (Ω[M⁄F])) ≤ ⊥ := by
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨z, rfl⟩
    simp [hzero z]
  have hsub : Subsingleton (Ω[M⁄F]) := ⟨fun u w => by
    have hu : u ∈ (⊥ : Submodule M (Ω[M⁄F])) := htop Submodule.mem_top
    have hw : w ∈ (⊥ : Submodule M (Ω[M⁄F])) := htop Submodule.mem_top
    rw [Submodule.mem_bot] at hu hw
    rw [hu, hw]⟩
  have : Algebra.FormallyUnramified F M := ⟨hsub⟩
  have : Algebra.EssFiniteType F M := Algebra.EssFiniteType.of_comp k F M
  have : Algebra.IsSeparable F M := Algebra.FormallyUnramified.isSeparable F M
  refine ⟨?_, fun g => Algebra.IsSeparable.isSeparable F g⟩
  have : Algebra.IsAlgebraic F M := inferInstance
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) M :=
    (IntermediateField.isAlgebraic_adjoin_iff_top).1 this
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k x
    (by rw [htr]; simp)).1

end

end Desingularization.SemistableReduction.AnalyticFrames.FiberBlockHomogeneity

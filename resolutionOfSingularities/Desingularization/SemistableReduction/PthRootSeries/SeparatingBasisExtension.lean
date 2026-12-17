import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PthRootSeries.LeibnizMap
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.SeparatingTranscendenceBasis
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc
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

lemma exists_dual_derivations [Desingularization.PerfectBaseField k] [CharP k p] {L : Type u} [Field L] [Algebra k L] {n : ℕ}
    {s : Fin n → L} (hs : IsSeparatingTranscendenceBasis k s) :
    ∃ d : Fin n → Derivation k L L, ∀ i l, d i (s l) = if l = i then 1 else 0 := by
  obtain ⟨T, hT0, hT1, -⟩ := existsTaylorMapWithHasseBound (k := k) (p := p) L n s hs
  exact ⟨fun i => AlmostOrthogonalPBasis.taylorDerivation T hT0 i, fun i l => AlmostOrthogonalPBasis.taylorDerivation_apply_coord T hT0 s hT1 i l⟩

theorem exists_separatingBasis_extending [Desingularization.PerfectBaseField k] [CharP k p] [Algebra.EssFiniteType k K] {n j : ℕ}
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
  obtain ⟨dM, hdM⟩ := exists_dual_derivations (p := p) hs
  obtain ⟨dK, hdK⟩ := exists_dual_derivations (p := p) ht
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
    have := (hDer (Fin.castLE hj l)).apply_eq_sum_derivation_smul hs dM hdM (bM m)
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
    Fintype.equivOfCardEq (by rw [card_eq_sub n j, card_compl_range n j e he])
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
        have hg := hD.apply_eq_sum_derivation_smul hs dM hdM (bM m)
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

end Desingularization.SemistableReduction.ArtinSchreierDiscs.SeparatingTranscendenceBasis

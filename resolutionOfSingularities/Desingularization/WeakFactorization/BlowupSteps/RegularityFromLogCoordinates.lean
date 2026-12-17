import Desingularization.SemistableReduction.LogChartAlgebra.SncRegularLocalRing
import Desingularization.Statements
open scoped BigOperators

namespace Desingularization.WeakFactorization.BlowupSteps
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra IsLocalRing Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

private theorem coe_prod_zpow_of_nonneg {r : ℕ} (e : Fin r → Kˣ) (b : Fin r → ℤ) (hb : ∀ i, 0 ≤ b i) :
    ((∏ i, e i ^ b i : Kˣ) : K) = ∏ i, (e i : K) ^ (b i).toNat := by
  rw [Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (hb i)
  rw [hn, zpow_natCast, Units.val_pow_eq_pow_val, Int.toNat_natCast]

private theorem radical_singleton_eq_of_mem_span (R : Subalgebra k K) {g h : K} (N : ℕ)
    (hg : g ∈ Submodule.span R {h}) (hh : h ^ N ∈ Submodule.span R {g}) :
    _root_.Desingularization.LogRegularModels.radical R {g} =
      _root_.Desingularization.LogRegularModels.radical R {h} := by
  rw [Submodule.mem_span_singleton] at hg hh
  obtain ⟨a, rfl⟩ := hg
  obtain ⟨b, hb⟩ := hh
  ext f
  simp only [_root_.Desingularization.LogRegularModels.radical, _root_.Desingularization.LogRegularModels.spanIn,
    Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨hf, n, c, hc⟩
    exact ⟨hf, n, c * a, by rw [← hc, mul_smul]⟩
  · rintro ⟨hf, n, c, hc⟩
    refine ⟨hf, n * N, c ^ N * b, ?_⟩
    rw [pow_mul, ← hc, smul_pow, ← hb, mul_smul]

theorem regular_of_log_coordinates (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hP : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.DimensionFormulaAtPoint k) (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) [IsLocalRing R]
    (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R) (C : _root_.Desingularization.LogRegularModels.LogCoordinates R (π R)) (hQ : ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i) :
    IsRegularLocalRing R ∧ ∃ z : Fin (C.r + C.c) → R, (∀ i, (z (Fin.castAdd C.c i) : K) = C.e i) ∧
      (∀ j, (z (Fin.natAdd C.r j) : K) = C.y j) ∧
      Ideal.span (Set.range z) = IsLocalRing.maximalIdeal R ∧ ringKrullDim R = ((C.r + C.c : ℕ) : WithBot ℕ∞) ∧
      _root_.Desingularization.LogRegularModels.radical R (π R) = _root_.Desingularization.LogRegularModels.radical R {((∏ i ∈ Finset.univ.map (Fin.castAddEmb C.c), z i : R) : K)} := by
  classical
  have hU : ∀ x : R, _root_.Desingularization.LogRegularModels.IsUnitIn R (x : K) ↔ IsUnit x :=
    fun x => hB.isU_iff x
  obtain ⟨hreg, -⟩ := isRegularLocalRing_and_exists_params_of_snc hB hP π R hR ⟨C, hQ⟩
  have hnonneg : ∀ a ∈ C.Q, ∀ i, 0 ≤ a i := fun a ha => (hQ a).1 ha
  have hgen : ∀ x ∈ ({f | ∃ a ∈ C.Q, a ≠ 0 ∧ f = ↑(∏ i, C.e i ^ a i)} ∪ Set.range C.y : Set K),
      x ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
    intro x hx
    rw [C.maxl]
    exact Submodule.subset_span hx
  have hyn : ∀ j, C.y j ∈ _root_.Desingularization.LogRegularModels.nonUnits R :=
    fun j => hgen _ (Or.inr ⟨j, rfl⟩)
  have hy : ∀ j, C.y j ∈ R := fun j => (hyn j).1
  have hsingle : ∀ i, ((∏ j, C.e j ^ (Pi.single i 1 : Fin C.r → ℤ) j : Kˣ) : K) = C.e i := by
    intro i
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp
  have hen : ∀ i, (C.e i : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
    intro i
    rw [← hsingle i]
    exact hgen _ (Or.inl ⟨Pi.single i 1, (hQ _).2 (piSingle_one_nonneg i), piSingle_one_ne_zero i, rfl⟩)
  have he : ∀ i, (C.e i : K) ∈ R := fun i => (hen i).1
  obtain ⟨z, hzl, hzr⟩ : ∃ z : Fin (C.r + C.c) → R, (∀ i, (z (Fin.castAdd C.c i) : K) = C.e i) ∧
      (∀ j, (z (Fin.natAdd C.r j) : K) = C.y j) :=
    ⟨Fin.append (fun i => (⟨(C.e i : K), he i⟩ : R)) (fun j => (⟨C.y j, hy j⟩ : R)),
      fun i => by simp, fun j => by simp⟩
  have hzn : ∀ m, (z m : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
    intro m
    refine Fin.addCases (fun i => ?_) (fun j => ?_) m
    · rw [hzl]; exact hen i
    · rw [hzr]; exact hyn j
  
  have hmax : Ideal.span (Set.range z) = IsLocalRing.maximalIdeal R := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨m, rfl⟩
      rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← hU]
      exact (hzn m).2
    · intro x hx
      have hxK : (x : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R :=
        ⟨x.2, fun h => (IsLocalRing.mem_maximalIdeal _).1 hx ((hU x).1 h)⟩
      rw [C.maxl] at hxK
      have hle : Submodule.span R ({f | ∃ a ∈ C.Q, a ≠ 0 ∧ f = ↑(∏ i, C.e i ^ a i)} ∪ Set.range C.y) ≤
          Submodule.map (Algebra.linearMap R K) (Ideal.span (Set.range z)) := by
        rw [Submodule.span_le]
        rintro f (⟨a, ha, ha0, rfl⟩ | ⟨j, rfl⟩)
        · obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
            by_contra h
            push Not at h
            exact ha0 (funext h)
          have hai := hnonneg a ha i
          obtain ⟨m, hm⟩ : ∃ m, (a i).toNat = m + 1 := ⟨(a i).toNat - 1, by omega⟩
          have huR : (C.e i : K) ^ m * ∏ j ∈ Finset.univ.erase i, (C.e j : K) ^ (a j).toNat ∈ R :=
            R.mul_mem (R.pow_mem (he i) _) (R.prod_mem fun j _ => R.pow_mem (he j) _)
          have hf : ((∏ j, C.e j ^ a j : Kˣ) : K) =
              (C.e i : K) * ((C.e i : K) ^ m * ∏ j ∈ Finset.univ.erase i, (C.e j : K) ^ (a j).toNat) := by
            rw [coe_prod_zpow_of_nonneg _ _ (hnonneg a ha), ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
            simp only [hm, pow_succ']
            ring
          refine ⟨z (Fin.castAdd C.c i) * ⟨_, huR⟩, Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨_, rfl⟩), ?_⟩
          rw [hf]
          simp [hzl]
        · exact ⟨z (Fin.natAdd C.r j), Ideal.subset_span ⟨_, rfl⟩, by simp [hzr]⟩
      obtain ⟨w, hw, hwx⟩ := hle hxK
      have hwx' : w = x := Subtype.ext (by simpa using hwx)
      rw [← hwx']
      exact hw
  
  have hWR : ∀ i, C.W i ∈ R := fun i => by
    have := C.res.1 (MvPolynomial.X i) (MvPolynomial.X_ne_zero i)
    simpa using this.1
  have hval : ∀ {ι : Type} (v : ι → R) (p : MvPolynomial ι k),
      ((MvPolynomial.aeval v p : R) : K) = MvPolynomial.aeval (fun i => (v i : K)) p := by
    intro ι v p
    have := MvPolynomial.aeval_algebraMap_apply K v p
    simpa using this.symm
  have hres : ∀ {ι : Type} (v : ι → R) (p : MvPolynomial ι k),
      IsLocalRing.residue R (MvPolynomial.aeval v p) =
        MvPolynomial.aeval (fun i => IsLocalRing.residue R (v i)) p := by
    intro ι v p
    have := MvPolynomial.aeval_algebraMap_apply (IsLocalRing.ResidueField R) v p
    simpa [IsLocalRing.ResidueField.algebraMap_eq, Function.comp_def] using this.symm
  let W' : Fin C.d → R := fun i => ⟨C.W i, hWR i⟩
  let w : Fin C.d → IsLocalRing.ResidueField R := fun i => IsLocalRing.residue R (W' i)
  have hind : AlgebraicIndependent k w := by
    rw [algebraicIndependent_iff]
    intro p hp
    by_contra hp0
    have hu := C.res.1 p hp0
    have h1 : ((MvPolynomial.aeval W' p : R) : K) = MvPolynomial.aeval C.W p := hval W' p
    rw [← h1, hU] at hu
    have h2 : MvPolynomial.aeval w p = IsLocalRing.residue R (MvPolynomial.aeval W' p) := (hres W' p).symm
    rw [h2, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hp
    exact hp hu
  have halg : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range w)) (IsLocalRing.ResidueField R) := by
    constructor
    intro x
    obtain ⟨f, rfl⟩ := IsLocalRing.residue_surjective x
    obtain ⟨q, hq0, hq⟩ := C.res.2 (f : K) f.2
    have hnot : ¬ AlgebraicIndependent k
        (fun o : Option (Fin C.d) => o.elim (IsLocalRing.residue R f) w) := by
      intro hi
      apply hq0
      refine algebraicIndependent_iff.1 hi q ?_
      let v : Option (Fin C.d) → R := fun o => o.elim f W'
      have e1 : (fun o : Option (Fin C.d) => o.elim (IsLocalRing.residue R f) w) =
          fun o => IsLocalRing.residue R (v o) := by
        funext o; cases o <;> rfl
      have e2 : (fun o : Option (Fin C.d) => o.elim (f : K) C.W) = fun o => ((v o : R) : K) := by
        funext o; cases o <;> rfl
      rw [e1, ← hres v q, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        ← hU, hval v q, ← e2]
      exact hq.2
    rw [AlgebraicIndependent.option_iff_transcendental hind] at hnot
    exact not_not.1 hnot
  have htb : IsTranscendenceBasis k w :=
    isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.2 ⟨hind, halg⟩
  have hcard := htb.lift_cardinalMk_eq_trdeg
  obtain ⟨h, d', hdim, htr, hsum⟩ := hP K R (C.r + C.c + C.d) hR C.dim
  rw [htr] at hcard
  simp at hcard
  
  obtain ⟨a₀, ha₀, hall, hrad⟩ := C.bdry
  have ht : ∀ i, 1 ≤ (a₀ i).toNat := by
    intro i
    obtain ⟨n, hn⟩ := hall _ ((hQ _).2 (piSingle_one_nonneg i))
    have h1 : 0 ≤ n • a₀ i - (Pi.single i 1 : Fin C.r → ℤ) i := (hQ _).1 hn i
    have h0 := hnonneg a₀ ha₀ i
    rw [Pi.single_eq_same, nsmul_eq_mul] at h1
    by_contra hc
    have h00 : a₀ i = 0 := by omega
    rw [h00, mul_zero] at h1
    omega
  have hprod : ((∏ i ∈ Finset.univ.map (Fin.castAddEmb C.c), z i : R) : K) = ∏ i, (C.e i : K) := by
    rw [Finset.prod_map]
    push_cast
    simp [hzl]
  refine ⟨hreg, z, hzl, hzr, hmax, ?_, ?_⟩
  · rw [hdim, show h = C.r + C.c by omega]
  · rw [hprod, hrad, coe_prod_zpow_of_nonneg _ _ (hnonneg a₀ ha₀)]
    apply radical_singleton_eq_of_mem_span R (∑ i, (a₀ i).toNat)
    · refine Submodule.mem_span_singleton.2
        ⟨⟨∏ i, (C.e i : K) ^ ((a₀ i).toNat - 1), R.prod_mem fun i _ => R.pow_mem (he i) _⟩, ?_⟩
      rw [Subalgebra.smul_def, smul_eq_mul, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_succ, Nat.sub_add_cancel (ht i)]
    · refine Submodule.mem_span_singleton.2
        ⟨⟨∏ i, (C.e i : K) ^ ((∑ j, (a₀ j).toNat) - (a₀ i).toNat),
          R.prod_mem fun i _ => R.pow_mem (he i) _⟩, ?_⟩
      rw [Subalgebra.smul_def, smul_eq_mul, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_add, Nat.sub_add_cancel (Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i))]

end Desingularization.WeakFactorization.BlowupSteps

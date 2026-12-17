import Foliation.AllRanks.Local.LieAndTame.EtaleKummerClosure
import Foliation.Algebra.OstrowskiAlgClosed

open Polynomial IsLocalRing

universe u

namespace Foliation.AllRanks.Local.LieAndTame

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω] {E : Subfield Ω}

theorem norm_pow_sub_pow_le_norm_sub {x y : Ω} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ ‖x - y‖ := by
  rw [← geom_sum₂_mul, norm_mul]
  have : ‖∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)‖ ≤ 1 :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by
      rw [norm_mul, norm_pow, norm_pow]
      exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hx) (by positivity) (pow_le_one₀ (norm_nonneg _) hy)
  calc _ ≤ 1 * ‖x - y‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
    _ = _ := one_mul _

theorem norm_eval_sub_eval_le_norm_sub {P : Polynomial Ω} (hc : ∀ i, ‖P.coeff i‖ ≤ 1) {x y : Ω} (hx : ‖x‖ ≤ 1)
    (hy : ‖y‖ ≤ 1) : ‖P.eval x - P.eval y‖ ≤ ‖x - y‖ := by
  rw [eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
  intro i _
  rw [← mul_sub, norm_mul]
  calc _ ≤ 1 * ‖x - y‖ := mul_le_mul (hc i) (norm_pow_sub_pow_le_norm_sub hx hy i) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

noncomputable def etaleKummerIntegersHom (E : Subfield Ω) : Algebra.normLeOneValuationSubring (etaleKummerClosure E) →+* Ω :=
  (algebraMap (etaleKummerClosure E) Ω).comp (Algebra.normLeOneValuationSubring (etaleKummerClosure E)).subtype

theorem norm_etaleKummerIntegersHom_le_one (z : Algebra.normLeOneValuationSubring (etaleKummerClosure E)) : ‖etaleKummerIntegersHom E z‖ ≤ 1 := Algebra.norm_le_one_of_normLeOneValuationSubring z

theorem etaleKummerIntegersHom_mem_etaleKummerClosureSet (z : Algebra.normLeOneValuationSubring (etaleKummerClosure E)) : etaleKummerIntegersHom E z ∈ etaleKummerClosureSet E := ((z : etaleKummerClosure E)).2

theorem etaleKummerIntegersHom_injective : Function.Injective (etaleKummerIntegersHom E) :=
  (algebraMap (etaleKummerClosure E) Ω).injective.comp Subtype.val_injective

theorem mem_maximalIdeal_iff_norm_etaleKummerIntegersHom_lt_one (z : Algebra.normLeOneValuationSubring (etaleKummerClosure E)) : z ∈ maximalIdeal (Algebra.normLeOneValuationSubring (etaleKummerClosure E)) ↔
    ‖etaleKummerIntegersHom E z‖ < 1 := Algebra.mem_maximalIdeal_normLeOneValuationSubring_iff z

theorem isUnit_iff_norm_etaleKummerIntegersHom_eq_one (z : Algebra.normLeOneValuationSubring (etaleKummerClosure E)) : IsUnit z ↔ ‖etaleKummerIntegersHom E z‖ = 1 := Algebra.isUnit_normLeOneValuationSubring_iff z

def toEtaleKummerIntegers {α : Ω} (hα : α ∈ etaleKummerClosureSet E) (hn : ‖α‖ ≤ 1) : Algebra.normLeOneValuationSubring (etaleKummerClosure E) :=
  ⟨⟨α, hα⟩, (Algebra.mem_normLeOneValuationSubring_iff _).mpr hn⟩

theorem etaleKummerIntegersHom_toEtaleKummerIntegers {α : Ω} (hα : α ∈ etaleKummerClosureSet E) (hn : ‖α‖ ≤ 1) : etaleKummerIntegersHom E (toEtaleKummerIntegers hα hn) = α := rfl

theorem henselianLocalRing_normLeOneValuationSubring_etaleKummerClosure : HenselianLocalRing (Algebra.normLeOneValuationSubring (etaleKummerClosure E)) := by
  refine { toIsLocalRing := inferInstance, is_henselian := ?_ }
  intro f hfm a₀ h0 h1
  set φ := etaleKummerIntegersHom E
  set G0 := f.comp (X + C a₀) with hG0
  have hG0m : G0.Monic := hfm.comp_X_add_C a₀
  set G := G0.map φ with hG
  have hGm : G.Monic := hG0m.map φ
  have hGc : ∀ i, ‖G.coeff i‖ ≤ 1 := fun i => by rw [hG, coeff_map]; exact norm_etaleKummerIntegersHom_le_one _
  have hG00 : ‖G.coeff 0‖ < 1 := by
    rw [hG, coeff_map, coeff_zero_eq_eval_zero, hG0, eval_comp, eval_add, eval_X, eval_C, zero_add]
    exact (mem_maximalIdeal_iff_norm_etaleKummerIntegersHom_lt_one _).mp h0
  obtain ⟨η, hη, hηs⟩ := Curves.Local.Derivations.exists_small_root_of_monic_of_norm_coeff_le_one hGm hGc hG00
  set Fp := f.map φ with hFp
  have hFm : Fp.Monic := hfm.map φ
  have hFc : ∀ i, ‖Fp.coeff i‖ ≤ 1 := fun i => by rw [hFp, coeff_map]; exact norm_etaleKummerIntegersHom_le_one _
  have hFroot : Fp.eval (η + φ a₀) = 0 := by
    have e : G = Fp.comp (X + C (φ a₀)) := by
      rw [hG, hG0, Polynomial.map_comp, Polynomial.map_add, map_X, map_C]
    have := hη
    rw [IsRoot, e, eval_comp, eval_add, eval_X, eval_C] at this
    exact this
  have hαn : ‖η + φ a₀‖ ≤ 1 := Curves.Local.Derivations.ultrametric_norm_add_le_one hηs.le (norm_etaleKummerIntegersHom_le_one _)
  have hdc : ∀ i, ‖Fp.derivative.coeff i‖ ≤ 1 := fun i => by
    rw [hFp, derivative_map, coeff_map]; exact norm_etaleKummerIntegersHom_le_one _
  have hd0 : ‖Fp.derivative.eval (φ a₀)‖ = 1 := by
    rw [hFp, derivative_map, eval_map, eval₂_at_apply]; exact (isUnit_iff_norm_etaleKummerIntegersHom_eq_one _).mp h1
  have hd : ‖Fp.derivative.eval (η + φ a₀)‖ = 1 := by
    have hsub := norm_eval_sub_eval_le_norm_sub hdc hαn (norm_etaleKummerIntegersHom_le_one a₀)
    rw [add_sub_cancel_right] at hsub
    have e : Fp.derivative.eval (η + φ a₀) = Fp.derivative.eval (φ a₀) +
        (Fp.derivative.eval (η + φ a₀) - Fp.derivative.eval (φ a₀)) := by ring
    rw [e, Curves.Local.Derivations.ultrametric_norm_add_eq_left (by rw [hd0]; exact lt_of_le_of_lt hsub hηs), hd0]
  have hαT : η + φ a₀ ∈ etaleKummerClosureSet E :=
    etale_root_mem_etaleKummerClosureSet hFm (fun i => by rw [hFp, coeff_map]; exact etaleKummerIntegersHom_mem_etaleKummerClosureSet _) hFc hFroot hd
  refine ⟨toEtaleKummerIntegers hαT hαn, ?_, ?_⟩
  · apply etaleKummerIntegersHom_injective
    rw [_root_.map_zero, ← eval₂_at_apply, ← eval_map, ← hFp, etaleKummerIntegersHom_toEtaleKummerIntegers]
    exact hFroot
  · rw [mem_maximalIdeal_iff_norm_etaleKummerIntegersHom_lt_one, _root_.map_sub, etaleKummerIntegersHom_toEtaleKummerIntegers, add_sub_cancel_right]
    exact hηs

theorem charZero_residueField_normLeOneValuationSubring_etaleKummerClosure (hres : ∀ n : ℕ, n ≠ 0 → ‖(n : Ω)‖ = 1) :
    CharZero (ResidueField (Algebra.normLeOneValuationSubring (etaleKummerClosure E))) := by
  refine charZero_of_inj_zero fun n hn => ?_
  by_contra hn0
  rw [← _root_.map_natCast (residue _), residue_eq_zero_iff, mem_maximalIdeal_iff_norm_etaleKummerIntegersHom_lt_one, _root_.map_natCast, hres n hn0] at hn
  exact lt_irrefl _ hn

theorem norm_eval_le_of_norm_coeff_le {P : Polynomial Ω} {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ i, ‖P.coeff i‖ ≤ c) {x : Ω}
    (hx : ‖x‖ ≤ 1) : ‖P.eval x‖ ≤ c := by
  rw [eval_eq_sum_range]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc0
  intro i _
  rw [norm_mul, norm_pow]
  calc _ ≤ c * 1 := mul_le_mul (hc i) (pow_le_one₀ (norm_nonneg _) hx) (by positivity) hc0
    _ = c := mul_one c

theorem isAlgClosed_residueField_normLeOneValuationSubring_etaleKummerClosure (hres : ∀ n : ℕ, n ≠ 0 → ‖(n : Ω)‖ = 1) :
    IsAlgClosed (ResidueField (Algebra.normLeOneValuationSubring (etaleKummerClosure E))) := by
  set O := Algebra.normLeOneValuationSubring (etaleKummerClosure E)
  haveI : CharZero (ResidueField O) := charZero_residueField_normLeOneValuationSubring_etaleKummerClosure hres
  apply IsAlgClosed.of_exists_root
  intro p hpm hpirr
  obtain ⟨u, v, huv⟩ : IsCoprime p (derivative p) := PerfectField.separable_of_irreducible hpirr
  have hsurj : Function.Surjective (residue O) := residue_surjective
  obtain ⟨P0, hP0, -, hP0m⟩ := lifts_and_natDegree_eq_and_monic (p := p)
    ((lifts_iff_coeff_lifts p).mpr fun i => hsurj _) hpm
  obtain ⟨U, rfl⟩ := map_surjective _ hsurj u
  obtain ⟨V, rfl⟩ := map_surjective _ hsurj v
  set φ := etaleKummerIntegersHom E
  set P := P0.map φ with hP
  have hPm : P.Monic := hP0m.map φ
  have hPc : ∀ i, ‖P.coeff i‖ ≤ 1 := fun i => by rw [hP, coeff_map]; exact norm_etaleKummerIntegersHom_le_one _
  have hdeg : P.degree ≠ 0 := by
    intro h
    have h1 : P.natDegree = 0 := natDegree_eq_of_degree_eq_some h
    rw [hP, hP0m.natDegree_map] at h1
    have h2 : p.natDegree = 0 := by
      rw [← hP0]
      exact Nat.eq_zero_of_le_zero ((natDegree_map_le).trans h1.le)
    exact (Polynomial.natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hpirr)).ne' h2
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root P hdeg
  have hαn : ‖α‖ ≤ 1 := Curves.Local.Derivations.norm_root_le_one_of_monic_of_norm_coeff_le_one hPm hPc hα
  set R := U * P0 + V * derivative P0 - 1 with hR
  have hRmap : R.map (residue O) = 0 := by
    rw [hR, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      ← derivative_map, hP0, Polynomial.map_one, huv, sub_self]
  have hRc : ∀ i, ‖φ (R.coeff i)‖ < 1 := by
    intro i
    have : residue O (R.coeff i) = 0 := by rw [← coeff_map, hRmap, coeff_zero]
    rw [residue_eq_zero_iff, mem_maximalIdeal_iff_norm_etaleKummerIntegersHom_lt_one] at this
    exact this

  obtain ⟨c, hc0, hc1, hcR⟩ : ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ i, ‖φ (R.coeff i)‖ ≤ c := by
    refine ⟨(Finset.range (R.natDegree + 1)).sup' (by simp) (fun i => ‖φ (R.coeff i)‖), ?_, ?_, ?_⟩
    · exact (norm_nonneg _).trans (Finset.le_sup' (fun i => ‖φ (R.coeff i)‖)
        (Finset.mem_range.mpr (Nat.succ_pos _)))
    · exact (Finset.sup'_lt_iff _).mpr fun i _ => hRc i
    · intro i
      by_cases hi : i ≤ R.natDegree
      · exact Finset.le_sup' (fun i => ‖φ (R.coeff i)‖) (Finset.mem_range.mpr (by omega))
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), _root_.map_zero, norm_zero]
        exact (norm_nonneg _).trans (Finset.le_sup' (fun i => ‖φ (R.coeff i)‖)
          (Finset.mem_range.mpr (Nat.succ_pos _)))
  have hRe : ‖(R.map φ).eval α‖ < 1 :=
    lt_of_le_of_lt (norm_eval_le_of_norm_coeff_le hc0 (fun i => by rw [coeff_map]; exact hcR i) hαn) hc1
  have hPα : P.eval α = 0 := hα
  have hRe' : (R.map φ).eval α = (V.map φ).eval α * (derivative P).eval α - 1 := by
    rw [hR, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_one, eval_sub, eval_add, eval_mul, eval_mul, eval_one, ← hP, hPα, mul_zero,
      zero_add, derivative_map]
  rw [hRe'] at hRe
  have hVP : ‖(V.map φ).eval α * (derivative P).eval α‖ = 1 := by
    have e : (V.map φ).eval α * (derivative P).eval α =
        1 + ((V.map φ).eval α * (derivative P).eval α - 1) := by ring
    rw [e, Curves.Local.Derivations.ultrametric_norm_add_eq_left (by rwa [norm_one]), norm_one]
  have hV1 : ‖(V.map φ).eval α‖ ≤ 1 :=
    norm_eval_le_one_of_norm_coeff_le_one (fun i => by rw [coeff_map]; exact norm_etaleKummerIntegersHom_le_one _) hαn
  have hD1 : ‖(derivative P).eval α‖ ≤ 1 :=
    norm_eval_le_one_of_norm_coeff_le_one (fun i => by rw [hP, derivative_map, coeff_map]; exact norm_etaleKummerIntegersHom_le_one _) hαn
  have hD : ‖(derivative P).eval α‖ = 1 := by
    rw [norm_mul] at hVP
    by_contra hne
    have hlt : ‖(derivative P).eval α‖ < 1 := lt_of_le_of_ne hD1 hne
    have : ‖(V.map φ).eval α‖ * ‖(derivative P).eval α‖ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hV1) hlt
    linarith
  have hαT : α ∈ etaleKummerClosureSet E :=
    etale_root_mem_etaleKummerClosureSet hPm (fun i => by rw [hP, coeff_map]; exact etaleKummerIntegersHom_mem_etaleKummerClosureSet _) hPc hPα hD
  refine ⟨residue O (toEtaleKummerIntegers hαT hαn), ?_⟩
  rw [← hP0, eval_map, eval₂_at_apply, residue_eq_zero_iff]
  have : P0.eval (toEtaleKummerIntegers hαT hαn) = 0 := by
    apply etaleKummerIntegersHom_injective
    rw [_root_.map_zero, ← eval₂_at_apply, ← eval_map, ← hP, etaleKummerIntegersHom_toEtaleKummerIntegers]
    exact hPα
  rw [this]; exact Ideal.zero_mem _

theorem exists_valuation_pow_eq_etaleKummerClosure : ∀ x : etaleKummerClosure E, x ≠ 0 → ∀ n : ℕ, 0 < n →
    ∃ y : etaleKummerClosure E, NormedField.valuation y ^ n = NormedField.valuation x := by
  intro x _ n hn
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (x : Ω) hn
  have hαT : α ∈ etaleKummerClosureSet E := root_mem_etaleKummerClosureSet n hn x.2 hα
  refine ⟨⟨α, hαT⟩, ?_⟩
  rw [← _root_.map_pow]
  congr 1
  exact Subtype.ext (by simpa using hα)

theorem isAlgClosed_etaleKummerClosure (hres : ∀ n : ℕ, n ≠ 0 → ‖(n : Ω)‖ = 1) : IsAlgClosed (etaleKummerClosure E) :=
  Algebra.algClosedOfHenselianDivisibleAlgClosedResidue (etaleKummerClosure E) NNReal NormedField.valuation henselianLocalRing_normLeOneValuationSubring_etaleKummerClosure
    (charZero_residueField_normLeOneValuationSubring_etaleKummerClosure hres) (isAlgClosed_residueField_normLeOneValuationSubring_etaleKummerClosure hres) exists_valuation_pow_eq_etaleKummerClosure

theorem mem_of_isAlgebraic_of_isAlgClosed {L : Type*} [Field L] [Algebra L Ω] (K : IntermediateField L Ω)
    [IsAlgClosed K] {x : Ω} (hx : IsAlgebraic K x) : x ∈ K := by
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hx.isIntegral)
  obtain ⟨y, hy⟩ := minpoly.mem_range_of_degree_eq_one K x hdeg
  rw [← hy]; exact y.2

theorem exists_isEtaleKummerTower_mem_of_isAlgebraic (hres : ∀ n : ℕ, n ≠ 0 → ‖(n : Ω)‖ = 1) {a : Ω} (ha : IsAlgebraic E a) :
    ∃ M, IsEtaleKummerTower E M ∧ a ∈ M := by
  haveI := isAlgClosed_etaleKummerClosure (E := E) hres
  exact mem_of_isAlgebraic_of_isAlgClosed (etaleKummerClosure E) (ha.tower_top (etaleKummerClosure E))

end Foliation.AllRanks.Local.LieAndTame

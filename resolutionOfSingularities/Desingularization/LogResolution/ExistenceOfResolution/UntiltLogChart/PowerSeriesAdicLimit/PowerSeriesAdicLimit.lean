import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Smooth.AdicCompletion
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.PowerSeriesAdicLimit
section

open MvPowerSeries

variable {σ : Type*} {R : Type*} [CommRing R]

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.augmentationIdeal (σ : Type*) (R : Type*) [CommRing R] : Ideal (MvPowerSeries σ R) :=
  RingHom.ker (constantCoeff (σ := σ) (R := R))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.coeff_eq_zero_of_mem_pow {m : ℕ} {f : MvPowerSeries σ R} (hf : f ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.augmentationIdeal σ R ^ m)
    (d : σ →₀ ℕ) (hd : d.degree < m) : coeff d f = 0 := by
  classical
  induction m generalizing f d with
  | zero => exact absurd hd (Nat.not_lt_zero _)
  | succ m ih =>
    rw [pow_succ] at hf
    revert d
    refine Submodule.mul_induction_on (C := fun f => ∀ d : σ →₀ ℕ, d.degree < m + 1 →
      coeff d f = 0) hf ?_ ?_
    · intro a ha b hb d hd
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_antidiagonal] at hx
      by_cases h2 : x.2 = 0
      · have hb0 : constantCoeff b = 0 := hb
        rw [h2, coeff_zero_eq_constantCoeff_apply, hb0, mul_zero]
      · have h2' : 1 ≤ x.2.degree := by
          rw [Nat.one_le_iff_ne_zero]
          intro h
          exact h2 ((Finsupp.degree_eq_zero_iff _).1 h)
        have : x.1.degree < m := by
          have := congrArg Finsupp.degree hx
          rw [map_add] at this
          omega
        rw [ih ha x.1 this, zero_mul]
    · intro a b ha hb d hd
      rw [map_add, ha d hd, hb d hd, add_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.iInf_augmentationIdeal_pow_eq_bot : ⨅ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.augmentationIdeal σ R ^ i = ⊥ := by
  ext f
  simp only [Ideal.mem_iInf, Ideal.mem_bot]
  refine ⟨fun h => ?_, fun h i => by simp [h]⟩
  ext d
  simpa using _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.coeff_eq_zero_of_mem_pow (h (d.degree + 1)) d (Nat.lt_succ_self _)

section

open AdicCompletion

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.mk_eq_evalₐ_of_le {x : AdicCompletion (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.augmentationIdeal σ R) (MvPowerSeries σ R)} {m k : ℕ}
    (hkm : k ≤ m)
    {a : MvPowerSeries σ R} (ha : Ideal.Quotient.mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.augmentationIdeal σ R ^ m) a = evalₐ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.augmentationIdeal σ R) m x) :
    Ideal.Quotient.mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.augmentationIdeal σ R ^ k) a = evalₐ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.augmentationIdeal σ R) k x := by
  have h1 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.augmentationIdeal σ R ^ m : Ideal (MvPowerSeries σ R)) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.augmentationIdeal σ R ^ m • ⊤ := by simp
  have h2 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.augmentationIdeal σ R ^ k • ⊤ : Ideal (MvPowerSeries σ R)) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.augmentationIdeal σ R ^ k := by simp
  have hm : x.val m = Ideal.Quotient.mk _ a := by
    rw [← eval_apply, ← factor_evalₐ_eq_eval _ x h1, ← ha, Ideal.Quotient.factor_mk]
  rw [← factor_eval_eq_evalₐ _ x h2, eval_apply, ← transitionMap_comp_eval_apply _ _ hkm x, hm]
  rfl

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.limitCoeffs (x : AdicCompletion (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.augmentationIdeal σ R) (MvPowerSeries σ R)) :
    MvPowerSeries σ R := fun d =>
  coeff d (Function.surjInv Ideal.Quotient.mk_surjective (evalₐ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.augmentationIdeal σ R) (d.degree + 1) x))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.coeff_limitCoeffs {x : AdicCompletion (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.augmentationIdeal σ R) (MvPowerSeries σ R)} {m : ℕ}
    {a : MvPowerSeries σ R}
    (ha : Ideal.Quotient.mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.augmentationIdeal σ R ^ m) a = evalₐ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.augmentationIdeal σ R) m x) (d : σ →₀ ℕ)
    (hd : d.degree < m) : coeff d (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.limitCoeffs x) = coeff d a := by
  rw [coeff_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.limitCoeffs]
  have hr := Function.surjInv_eq (f := Ideal.Quotient.mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.augmentationIdeal σ R ^ (d.degree + 1)))
    Ideal.Quotient.mk_surjective (evalₐ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.augmentationIdeal σ R) (d.degree + 1) x)
  have ha' := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.mk_eq_evalₐ_of_le (Nat.succ_le_of_lt hd) ha
  rw [← hr, Ideal.Quotient.eq] at ha'
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.coeff_eq_zero_of_mem_pow ha' d (Nat.lt_succ_self _)
  rw [map_sub, sub_eq_zero] at this
  exact this.symm

end

section

open AdicCompletion

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.degree_lt_of_mem_antidiagonal [DecidableEq σ] {d : σ →₀ ℕ} {e : (σ →₀ ℕ) × (σ →₀ ℕ)}
    (he : e ∈ Finset.antidiagonal d) : e.1.degree < d.degree + 1 ∧ e.2.degree < d.degree + 1 := by
  rw [Finset.mem_antidiagonal] at he
  have := congrArg Finsupp.degree he
  rw [map_add] at this
  omega

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.limit : AdicCompletion (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.augmentationIdeal σ R) (MvPowerSeries σ R) →+* MvPowerSeries σ R where
  toFun := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.limitCoeffs
  map_one' := by
    ext d
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.coeff_limitCoeffs (m := d.degree + 1) (a := 1) (by simp) d (Nat.lt_succ_self _)]
  map_zero' := by
    ext d
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.coeff_limitCoeffs (m := d.degree + 1) (a := 0) (by simp) d (Nat.lt_succ_self _)]
  map_add' x y := by
    ext d
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.augmentationIdeal σ R ^ (d.degree + 1))
      (evalₐ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.augmentationIdeal σ R) (d.degree + 1) x)
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (I := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.augmentationIdeal σ R ^ (d.degree + 1))
      (evalₐ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.augmentationIdeal σ R) (d.degree + 1) y)
    have hab : Ideal.Quotient.mk _ (a + b) = evalₐ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.augmentationIdeal σ R) (d.degree + 1) (x + y) := by
      rw [map_add, map_add, ha, hb]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.coeff_limitCoeffs hab d (Nat.lt_succ_self _), map_add, map_add,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.coeff_limitCoeffs ha d (Nat.lt_succ_self _), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.coeff_limitCoeffs hb d (Nat.lt_succ_self _)]
  map_mul' x y := by
    classical
    ext d
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.augmentationIdeal σ R ^ (d.degree + 1))
      (evalₐ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.augmentationIdeal σ R) (d.degree + 1) x)
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (I := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.augmentationIdeal σ R ^ (d.degree + 1))
      (evalₐ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.augmentationIdeal σ R) (d.degree + 1) y)
    have hab : Ideal.Quotient.mk _ (a * b) = evalₐ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.augmentationIdeal σ R) (d.degree + 1) (x * y) := by
      rw [map_mul, map_mul, ha, hb]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.coeff_limitCoeffs hab d (Nat.lt_succ_self _), coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨h1, h2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.degree_lt_of_mem_antidiagonal he
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.coeff_limitCoeffs ha _ h1, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.coeff_limitCoeffs hb _ h2]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.limit_of (b : MvPowerSeries σ R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.limit (of (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.augmentationIdeal σ R) (MvPowerSeries σ R) b) = b := by
  ext d
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.coeff_limitCoeffs (m := d.degree + 1) (a := b) (by rw [evalₐ_of]) d (Nat.lt_succ_self _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.constantCoeff_limit (x : AdicCompletion (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.augmentationIdeal σ R) (MvPowerSeries σ R)) (c : R)
    (hx : evalOneₐ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.augmentationIdeal σ R) x = Ideal.Quotient.mk _ (C c)) : constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.limit x) = c := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.augmentationIdeal σ R ^ 1) (evalₐ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.augmentationIdeal σ R) 1 x)
  have h0 : (0 : σ →₀ ℕ).degree < 1 := by simp
  rw [← coeff_zero_eq_constantCoeff_apply]
  change coeff 0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.limitCoeffs x) = c
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.coeff_limitCoeffs ha 0 h0, coeff_zero_eq_constantCoeff_apply]
  have h := congrArg (Ideal.Quotient.factor (show _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.augmentationIdeal σ R ^ 1 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.augmentationIdeal σ R by simp)) ha
  rw [Ideal.Quotient.factor_mk, factorₐ_evalₐ_one, hx, Ideal.Quotient.eq] at h
  have h' : constantCoeff (a - C c) = 0 := h
  rw [map_sub, constantCoeff_C, sub_eq_zero] at h'
  exact h'

end

section

variable {T : Type*} [CommRing T]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.exists_unique_lift (τ : MvPolynomial σ ℤ →+* T) (hτ : τ.FormallyEtale)
    (φ : MvPolynomial σ ℤ →+* MvPowerSeries σ R) (j : T →+* R)
    (hφ : (constantCoeff (σ := σ) (R := R)).comp φ = j.comp τ) :
    (∃ J : T →+* MvPowerSeries σ R, constantCoeff.comp J = j ∧ J.comp τ = φ) ∧
    ∀ J J' : T →+* MvPowerSeries σ R, constantCoeff.comp J = j → J.comp τ = φ →
      constantCoeff.comp J' = j → J'.comp τ = φ → J = J' := by
  let := τ.toAlgebra
  let := φ.toAlgebra
  have : Algebra.FormallyEtale (MvPolynomial σ ℤ) T := hτ
  constructor
  · let f : T →ₐ[MvPolynomial σ ℤ] MvPowerSeries σ R ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.augmentationIdeal σ R :=
      { toRingHom := (Ideal.Quotient.mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.augmentationIdeal σ R)).comp (C.comp j)
        commutes' := fun q => by
          rw [← Ideal.Quotient.mk_algebraMap, RingHom.algebraMap_toAlgebra,
            RingHom.algebraMap_toAlgebra]
          change Ideal.Quotient.mk _ (C (j (τ q))) = Ideal.Quotient.mk _ (φ q)
          rw [Ideal.Quotient.eq]
          change constantCoeff (C (j (τ q)) - φ q) = 0
          rw [map_sub, constantCoeff_C, ← RingHom.comp_apply constantCoeff φ, hφ,
            RingHom.comp_apply, sub_self] }
    obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_adicCompletionEvalOneₐ_comp_eq f
    refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.limit.comp g.toRingHom, ?_, ?_⟩
    · ext s
      refine _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.constantCoeff_limit (g s) (j s) ?_
      have := AlgHom.congr_fun hg s
      exact this
    · refine RingHom.ext fun q => ?_
      change _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.limit (g (algebraMap (MvPolynomial σ ℤ) T q)) = φ q
      rw [g.commutes, AdicCompletion.algebraMap_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.limit_of, RingHom.algebraMap_toAlgebra]
  · intro J J' h1 h2 h1' h2'
    let G : T →ₐ[MvPolynomial σ ℤ] MvPowerSeries σ R :=
      { toRingHom := J
        commutes' := fun q => by
          rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra]
          exact RingHom.congr_fun h2 q }
    let G' : T →ₐ[MvPolynomial σ ℤ] MvPowerSeries σ R :=
      { toRingHom := J'
        commutes' := fun q => by
          rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra]
          exact RingHom.congr_fun h2' q }
    have hG : G = G' := by
      refine Algebra.FormallyUnramified.ext_of_iInf (I := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.augmentationIdeal σ R) _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.iInf_augmentationIdeal_pow_eq_bot fun x => ?_
      rw [Ideal.Quotient.eq]
      change constantCoeff (J x - J' x) = 0
      rw [map_sub, ← RingHom.comp_apply constantCoeff J, h1, ← RingHom.comp_apply constantCoeff J',
        h1', sub_self]
    exact RingHom.ext fun x => AlgHom.congr_fun hG x

end

end

section

open MvPowerSeries

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.existsUniquePowerSeriesExtension (n : ℕ) (S : Type w) [CommRing S] : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ExistsUniquePowerSeriesExtension (p := p) (O := O) n S := by
  intro C j
  let φ : MvPolynomial (Fin n) ℤ →+* MvPowerSeries (Fin n) (WittVector p O) :=
    MvPolynomial.eval₂Hom (Int.castRingHom _) fun i =>
      algebraMap (WittVector p O) _ (j (C.coord i)) +
        algebraMap (WittVector p O) _ (j (C.logCoordOrOne i)) * X i
  have hφX : ∀ i, φ (MvPolynomial.X i) = algebraMap (WittVector p O) _ (j (C.coord i)) +
      algebraMap (WittVector p O) _ (j (C.logCoordOrOne i)) * X i := fun i =>
    MvPolynomial.eval₂Hom_X' _ _ i
  have hint : ∀ (F G : MvPolynomial (Fin n) ℤ →+* MvPowerSeries (Fin n) (WittVector p O))
      (r : ℤ), F (MvPolynomial.C r) = G (MvPolynomial.C r) := fun F G r =>
    RingHom.congr_fun (RingHom.ext_int (F.comp MvPolynomial.C) (G.comp MvPolynomial.C)) r
  have hφ : (constantCoeff (σ := Fin n) (R := WittVector p O)).comp φ = j.comp C.τ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (RingHom.ext_int ((constantCoeff.comp φ).comp MvPolynomial.C)
        ((j.comp C.τ).comp MvPolynomial.C)) r
    · intro i
      rw [RingHom.comp_apply, hφX, RingHom.comp_apply]
      simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.coord, MvPowerSeries.algebraMap_apply]
  obtain ⟨hex, huniq⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.exists_unique_lift C.τ C.etale φ j hφ
  have key : ∀ J : S →+* MvPowerSeries (Fin n) (WittVector p O),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j J ↔ (constantCoeff.comp J = j ∧ J.comp C.τ = φ) := by
    intro J
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨RingHom.ext h1, MvPolynomial.ringHom_ext (hint _ _) fun i => ?_⟩
      rw [RingHom.comp_apply, hφX]
      exact h2 i
    · rintro ⟨h1, h2⟩
      refine ⟨fun s => RingHom.congr_fun h1 s, fun i => ?_⟩
      rw [← hφX, ← h2]
      rfl
  refine ⟨?_, fun J J' hJ hJ' => ?_⟩
  · obtain ⟨J, hJ⟩ := hex
    exact ⟨J, (key J).2 hJ⟩
  · exact huniq J J' ((key J).1 hJ).1 ((key J).1 hJ).2 ((key J').1 hJ').1 ((key J').1 hJ').2

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.PowerSeriesAdicLimit

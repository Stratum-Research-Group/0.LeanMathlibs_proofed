import Desingularization.SemistableReduction.SeriesFamilies.LinearExtension
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.SeriesFamilies.FlatPowerSeries
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.EtaleDescent

open MvPowerSeries

def ofCoeff {σ A : Type*} (c : (σ →₀ ℕ) → A) : MvPowerSeries σ A := c

theorem coeff_ofCoeff {σ A : Type*} [Semiring A] (c : (σ →₀ ℕ) → A) (d : σ →₀ ℕ) : coeff d (ofCoeff c) = c d := rfl

theorem exists_lift_of_coeff_mem_range {X A₀ K : Type*} {σ : Type*} [CommRing X] [CommRing A₀] [CommRing K] (ι : A₀ →+* K) (hι : Function.Injective ι)
    (f : X →+* MvPowerSeries σ K) (h : ∀ x d, coeff d (f x) ∈ Set.range ι) :
    ∃ f' : X →+* MvPowerSeries σ A₀, ∀ x, MvPowerSeries.map ι (f' x) = f x := by
  choose c hc using h
  have hm : ∀ x, MvPowerSeries.map ι (ofCoeff (c x)) = f x := by
    intro x
    ext d
    rw [coeff_map, coeff_ofCoeff]
    exact hc x d
  have hinj : Function.Injective (MvPowerSeries.map ι : MvPowerSeries σ A₀ →+* MvPowerSeries σ K) := by
    intro F G hFG
    ext d
    have := congrArg (coeff d) hFG
    rw [coeff_map, coeff_map] at this
    exact hι this
  exact ⟨{ toFun := fun x => ofCoeff (c x)
           map_one' := hinj (by rw [hm]; simp)
           map_mul' := fun x y => hinj (by rw [hm, map_mul, map_mul, hm, hm])
           map_zero' := hinj (by rw [hm]; simp)
           map_add' := fun x y => hinj (by rw [hm, map_add, map_add, hm, hm]) }, hm⟩

theorem map_injective_of_injective {A₀ K : Type*} {σ : Type*} [CommRing A₀] [CommRing K] (ι : A₀ →+* K) (hι : Function.Injective ι) :
    Function.Injective (MvPowerSeries.map ι : MvPowerSeries σ A₀ →+* MvPowerSeries σ K) := by
  intro F G hFG
  ext d
  have := congrArg (coeff d) hFG
  rw [coeff_map, coeff_map] at this
  exact hι this

theorem exists_flat_lift_of_etale {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : K →ₐ[k] MvPowerSeries σ K)
    (hτ : ∀ f, constantCoeff (τ f) = f) {A₀ B' : Type u} [CommRing A₀] [IsNoetherianRing A₀] [CommRing B'] (ι : A₀ →+* K)
    (hι : Function.Injective ι) (hK : ∀ a d, coeff d (τ (ι a)) ∈ Set.range ι) (t' : MvPolynomial σ A₀ →+* B') (ht : t'.Etale)
    (φ : B' →+* MvPowerSeries σ K) (hX : ∀ i, φ (t' (MvPolynomial.X i)) = X i) (hC : ∀ a, φ (t' (MvPolynomial.C a)) = τ (ι a))
    (hφ : ∀ z d, coeff d (φ z) ∈ Set.range ι) :
    ∃ j : B' →+* MvPowerSeries σ A₀, j.Flat ∧ ∀ z, MvPowerSeries.map ι (j z) = φ z := by
  obtain ⟨θ, -, hθX, hθC, -, hS⟩ := Desingularization.SemistableReduction.BallFamilies.SubstitutionInverse.exists_linearExtension_algEquiv τ hτ
  have hKeep : Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs (⇑τ) ((ι.range.toAddSubgroup : AddSubgroup K) : Set K) := by
    rintro _ ⟨a, rfl⟩ d
    exact hK a d
  have hco : ∀ F : MvPowerSeries σ A₀, Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn ((ι.range.toAddSubgroup : AddSubgroup K) : Set K) (MvPowerSeries.map ι F) :=
    fun F d => by rw [coeff_map]; exact ⟨_, rfl⟩
  obtain ⟨r1, hr1⟩ := exists_lift_of_coeff_mem_range ι hι ((θ : MvPowerSeries σ K →+* MvPowerSeries σ K).comp (MvPowerSeries.map ι))
    (fun F d => ((hS _ hKeep (MvPowerSeries.map ι F)).mpr (hco F)) d)
  obtain ⟨r2, hr2⟩ := exists_lift_of_coeff_mem_range ι hι ((θ.symm : MvPowerSeries σ K →+* MvPowerSeries σ K).comp (MvPowerSeries.map ι))
    (fun F d => ((hS _ hKeep (θ.symm (MvPowerSeries.map ι F))).mp (by simpa using hco F)) d)
  obtain ⟨j0, hj0⟩ := exists_lift_of_coeff_mem_range ι hι φ hφ
  have hinj := map_injective_of_injective (σ := σ) ι hι
  let j' := r2.comp j0
  have hcomp : j'.comp t' = algebraMap (MvPolynomial σ A₀) (MvPowerSeries σ A₀) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      apply hinj
      show MvPowerSeries.map ι (r2 (j0 (t' _))) = _
      rw [hr2, RingHom.comp_apply, hj0, hC a, MvPowerSeries.algebraMap_apply', Algebra.algebraMap_self, MvPowerSeries.map_id]
      show θ.symm (τ (ι a)) = MvPowerSeries.map ι ((MvPolynomial.C a : MvPolynomial σ A₀) : MvPowerSeries σ A₀)
      rw [MvPolynomial.coe_C, MvPowerSeries.map_C, ← hθC]
      simp
    · intro i
      apply hinj
      show MvPowerSeries.map ι (r2 (j0 (t' _))) = _
      rw [hr2, RingHom.comp_apply, hj0, hX i, MvPowerSeries.algebraMap_apply', Algebra.algebraMap_self, MvPowerSeries.map_id]
      show θ.symm (X i) = MvPowerSeries.map ι ((MvPolynomial.X i : MvPolynomial σ A₀) : MvPowerSeries σ A₀)
      rw [MvPolynomial.coe_X, MvPowerSeries.map_X, AlgEquiv.symm_apply_eq, hθX]
  have hj' : j'.Flat := Desingularization.SemistableReduction.BallFamilies.DenominatorsAlongUnitSection.flat_of_etale_comp t' j' ht (by
    rw [hcomp]; exact RingHom.flat_algebraMap_iff.mpr (Desingularization.SemistableReduction.BallFamilies.DenominatorsAlongUnitSection.flat_mvPowerSeries_of_isNoetherianRing σ A₀))
  have hbij : Function.Bijective r1 := by
    constructor
    · intro F G h
      have := congrArg (MvPowerSeries.map ι) h
      rw [hr1, hr1] at this
      exact hinj (by simpa using this)
    · intro F
      refine ⟨r2 F, hinj ?_⟩
      rw [hr1, RingHom.comp_apply, hr2]
      simp
  refine ⟨r1.comp j', hj'.comp (RingHom.Flat.of_bijective hbij), fun z => ?_⟩
  show MvPowerSeries.map ι (r1 (r2 (j0 z))) = _
  rw [hr1, RingHom.comp_apply, hr2, RingHom.comp_apply, hj0]
  simp

theorem exists_sum_eq_one_mul_mem_range_of_flat {K : Type u} [Field K] {σ : Type} {A₀ B' : Type u} [CommRing A₀] [CommRing B'] (ι : A₀ →+* K)
    (hι : Function.Injective ι) (φ : B' →+* MvPowerSeries σ K) (j : B' →+* MvPowerSeries σ A₀) (hj : j.Flat)
    (hjφ : ∀ z, MvPowerSeries.map ι (j z) = φ z) (b' c' : B') (x : MvPowerSeries σ K) (hx : ∀ d, coeff d x ∈ Set.range ι)
    (hb : φ b' ≠ 0) (hbx : φ b' * x = φ c') :
    ∃ (n : ℕ) (a : Fin n → B') (y : Fin n → MvPowerSeries σ K), (∀ l d, coeff d (y l) ∈ Set.range ι) ∧
      (1 : MvPowerSeries σ K) = ∑ l, φ (a l) * y l ∧ ∀ l, x * φ (a l) ∈ Set.range φ := by
  have hinj := map_injective_of_injective (σ := σ) ι hι
  let _ := j.toAlgebra
  have : Module.Flat B' (MvPowerSeries σ A₀) := hj
  have hjb' : ∀ z : B', MvPowerSeries.map ι (algebraMap B' (MvPowerSeries σ A₀) z) = φ z := hjφ
  choose x0 hx0 using hx
  let X0 : MvPowerSeries σ A₀ := ofCoeff x0
  have hX0 : MvPowerSeries.map ι X0 = x := by
    ext d
    rw [coeff_map, coeff_ofCoeff]
    exact hx0 d
  have hsum : ∑ i, (![b', -c'] : Fin 2 → B') i • (![X0, 1] : Fin 2 → MvPowerSeries σ A₀) i = 0 := by
    apply hinj
    simp only [Fin.sum_univ_two, Algebra.smul_def, map_add, map_mul, mul_one, map_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, hjb', hX0]
    simp [hbx]
  have htr : Module.IsTrivialRelation (![b', -c'] : Fin 2 → B') (![X0, 1] : Fin 2 → MvPowerSeries σ A₀) :=
    Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := B') (M := MvPowerSeries σ A₀) hsum
  obtain ⟨n, a, y, hxy, hrel⟩ := htr
  have ha : ∀ l, φ (a 0 l) = x * φ (a 1 l) := by
    intro l
    have h := congrArg φ (hrel l)
    simp [Fin.sum_univ_two] at h
    rw [← hbx] at h
    have h' : φ b' * (φ (a 0 l) - x * φ (a 1 l)) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hb)
  refine ⟨n, a 1, fun l => MvPowerSeries.map ι (y l), fun l d => by rw [coeff_map]; exact ⟨_, rfl⟩, ?_, fun l => ⟨a 0 l, ha l⟩⟩
  have := congrArg (MvPowerSeries.map ι) (hxy 1)
  rw [show (![X0, 1] : Fin 2 → MvPowerSeries σ A₀) 1 = 1 from rfl, map_one, map_sum] at this
  rw [this]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Algebra.smul_def, map_mul, hjb']

end Desingularization.SemistableReduction.LevelIdeals.EtaleDescent

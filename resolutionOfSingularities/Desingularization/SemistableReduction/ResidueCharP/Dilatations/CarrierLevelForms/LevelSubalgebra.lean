import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ChartsDefinedOverForms
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LinearlyDisjointSquare
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.LevelSubalgebra

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] {σ : Type}

noncomputable abbrev powerSeriesMap (L : FunctionFieldForm g K) : MvPowerSeries σ L.FormField →+* MvPowerSeries σ K := MvPowerSeries.map L.incl

theorem isSeriesOverForm_iff_mem_range (L : FunctionFieldForm g K) (F : MvPowerSeries σ K) : IsSeriesOverForm L F ↔ ∃ F', powerSeriesMap L F' = F := by
  constructor
  · intro h
    choose c hc using h
    let F' : MvPowerSeries σ L.FormField := fun d => c d
    refine ⟨F', ?_⟩
    ext d
    exact (coeff_map _ _ _).trans (hc d)
  · rintro ⟨F', rfl⟩ d
    exact ⟨coeff d F', (coeff_map _ _ _).symm⟩

def levelSubalgebra (L : FunctionFieldForm g K) (B : Subalgebra g.vE.integer (MvPowerSeries σ K)) : Subalgebra L.valuation.integer (MvPowerSeries σ L.FormField) where
  carrier := {b | powerSeriesMap L b ∈ B}
  mul_mem' := fun {a b} ha hb => by
    show powerSeriesMap L (a * b) ∈ B
    rw [map_mul]; exact B.mul_mem ha hb
  add_mem' := fun {a b} ha hb => by
    show powerSeriesMap L (a + b) ∈ B
    rw [map_add]; exact B.add_mem ha hb
  algebraMap_mem' := fun c => by
    have h : powerSeriesMap L (algebraMap L.valuation.integer (MvPowerSeries σ L.FormField) c) =
        algebraMap g.vE.integer (MvPowerSeries σ K) (⟨((c : L.E) : g.Eb), c.2⟩ : g.vE.integer) := by
      rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, map_C]
      congr 1
      exact L.compat (c : L.E)
    show powerSeriesMap L _ ∈ B
    rw [h]; exact B.algebraMap_mem _

noncomputable def levelSubalgebraHom (L : FunctionFieldForm g K) (B : Subalgebra g.vE.integer (MvPowerSeries σ K)) : levelSubalgebra L B →+* B where
  toFun x := ⟨powerSeriesMap L x, x.2⟩
  map_one' := by ext : 1; simp
  map_mul' a b := by ext : 1; simp
  map_zero' := by ext : 1; simp
  map_add' a b := by ext : 1; simp

theorem levelSubalgebraHom_apply_coe (L : FunctionFieldForm g K) (B : Subalgebra g.vE.integer (MvPowerSeries σ K)) (x : levelSubalgebra L B) :
    ((levelSubalgebraHom L B x : B) : MvPowerSeries σ K) = powerSeriesMap L x := rfl

theorem exists_sum_repr_of_mem_carrier (L : FunctionFieldForm g K) (B : Subalgebra g.vE.integer (MvPowerSeries σ K)) (hcar : IsCarrierDefinedOverForm L B)
    (z : MvPowerSeries σ K) (hz : z ∈ B) :
    ∃ (n : ℕ) (c : Fin n → g.Eb) (b : Fin n → MvPowerSeries σ L.FormField), (∀ i, g.vE (c i) ≤ 1 ∧ b i ∈ levelSubalgebra L B) ∧
      z = ∑ i, C (algebraMap g.Eb K (c i)) * powerSeriesMap L (b i) := by
  have hset : {b | b ∈ B ∧ IsSeriesOverForm L b} = powerSeriesMap L '' (levelSubalgebra L B : Set (MvPowerSeries σ L.FormField)) := by
    ext b
    constructor
    · rintro ⟨hb, hl⟩
      obtain ⟨b', rfl⟩ := (isSeriesOverForm_iff_mem_range L b).1 hl
      exact ⟨b', hb, rfl⟩
    · rintro ⟨b', hb', rfl⟩
      exact ⟨hb', (isSeriesOverForm_iff_mem_range L _).2 ⟨b', rfl⟩⟩
  have hcar' : B = Algebra.adjoin g.vE.integer {b | b ∈ B ∧ IsSeriesOverForm L b} := hcar
  have h0 : z ∈ Algebra.adjoin g.vE.integer {b | b ∈ B ∧ IsSeriesOverForm L b} := by rw [← hcar']; exact hz
  rw [hset] at h0
  have h1 : z ∈ Subalgebra.toSubmodule (Algebra.adjoin g.vE.integer (powerSeriesMap L '' (levelSubalgebra L B : Set (MvPowerSeries σ L.FormField)))) := h0
  rw [Algebra.adjoin_eq_span] at h1
  have hcl : (Submonoid.closure (powerSeriesMap L '' (levelSubalgebra L B : Set (MvPowerSeries σ L.FormField))) : Set (MvPowerSeries σ K)) =
      powerSeriesMap L '' (levelSubalgebra L B : Set (MvPowerSeries σ L.FormField)) := by
    have : powerSeriesMap L '' (levelSubalgebra L B : Set (MvPowerSeries σ L.FormField)) =
      (((levelSubalgebra L B).toSubsemiring.toSubmonoid.map (powerSeriesMap (σ := σ) L).toMonoidHom :
        Submonoid (MvPowerSeries σ K)) : Set (MvPowerSeries σ K)) := rfl
    rw [this, Submonoid.closure_eq]
  rw [hcl, Submodule.mem_span_image_iff_exists_fun] at h1
  obtain ⟨t, ht, c, hsum⟩ := h1
  refine ⟨t.card, fun i => (c (t.equivFin.symm i) : g.Eb), fun i => (t.equivFin.symm i : MvPowerSeries σ L.FormField),
    fun i => ⟨(c (t.equivFin.symm i)).2, ht (t.equivFin.symm i).2⟩, ?_⟩
  rw [← hsum, ← Equiv.sum_comp t.equivFin.symm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, MvPowerSeries.algebraMap_apply]
  rfl

section
variable (L : FunctionFieldForm g K) (A : Subalgebra g.vE.integer K) (B : Subalgebra g.vE.integer (MvPowerSeries σ K))
  (θ : K →ₐ[g.Eb] MvPowerSeries σ K) (θ' : L.FormField →+* MvPowerSeries σ L.FormField) (u : MvPolynomial σ A →+* B)

theorem map_algebraMap_eq_C (c : g.Eb) : θ (algebraMap g.Eb K c) = C (algebraMap g.Eb K c) := by
  rw [θ.commutes c, MvPowerSeries.algebraMap_apply]

noncomputable def integralConstant (c : g.Eb) (hc : g.vE c ≤ 1) : MvPolynomial σ A := MvPolynomial.C ⟨algebraMap g.Eb K c, ChartDefinedOverForm.algebraMap_mem_of_valuation_le_one A hc⟩

theorem map_integralConstant (hC : ∀ a : A, (u (MvPolynomial.C a) : MvPowerSeries σ K) = θ a) (c : g.Eb) (hc : g.vE c ≤ 1) :
    (u (integralConstant A c hc) : MvPowerSeries σ K) = C (algebraMap g.Eb K c) := by
  rw [integralConstant, hC, map_algebraMap_eq_C]

theorem exists_etale_levelForm_and_lies_over (hS : IntegersSplitOverLevelIntegers.{u}) (hLD : LinearIndepOverFieldFormOfLevelField.{u}) (hch : IsChartDefinedOverForm L A) (hcar : IsCarrierDefinedOverForm L B)
    (hθ : ∀ y, powerSeriesMap L (θ' y) = θ (L.incl y)) (h0 : ∀ y, constantCoeff (θ' y) = y)
    (hX : ∀ i, (u (MvPolynomial.X i) : MvPowerSeries σ K) = X i) (hC : ∀ a : A, (u (MvPolynomial.C a) : MvPowerSeries σ K) = θ a)
    (hu : u.Etale) :
    ∃ u' : MvPolynomial σ (L.restrictSubalgebra A) →+* levelSubalgebra L B,
      (∀ i, (u' (MvPolynomial.X i) : MvPowerSeries σ L.FormField) = X i) ∧
      (∀ a : L.restrictSubalgebra A, (u' (MvPolynomial.C a) : MvPowerSeries σ L.FormField) = θ' a) ∧ u'.Etale ∧
      (levelSubalgebraHom L B).comp u' = u.comp (MvPolynomial.map (L.restrictSubalgebraHom A)) ∧
      ∀ Q : Ideal (levelSubalgebra L B), Q.IsPrime → ∃ P : Ideal B, P.IsPrime ∧ P.comap (levelSubalgebraHom L B) = Q := by
  classical
  have hmθ : ∀ a : L.restrictSubalgebra A, (θ'.comp (L.restrictSubalgebra A).val.toRingHom) a ∈ levelSubalgebra L B := fun a => by
    show powerSeriesMap L (θ' (a : L.FormField)) ∈ B
    rw [hθ, ← hC ⟨L.incl a, a.2⟩]; exact (u _).2
  have hmX : ∀ i, (X i : MvPowerSeries σ L.FormField) ∈ levelSubalgebra L B := fun i => by
    show powerSeriesMap L (X i) ∈ B
    rw [map_X, ← hX i]; exact (u _).2
  let φ₀ : L.restrictSubalgebra A →+* levelSubalgebra L B := (θ'.comp (L.restrictSubalgebra A).val.toRingHom).codRestrict (levelSubalgebra L B) hmθ
  let u' : MvPolynomial σ (L.restrictSubalgebra A) →+* levelSubalgebra L B := MvPolynomial.eval₂Hom φ₀ fun i => ⟨X i, hmX i⟩
  have hX' : ∀ i, (u' (MvPolynomial.X i) : MvPowerSeries σ L.FormField) = X i := fun i => by
    simp only [u', MvPolynomial.eval₂Hom_X']
  have hC' : ∀ a : L.restrictSubalgebra A, (u' (MvPolynomial.C a) : MvPowerSeries σ L.FormField) = θ' a := fun a => by
    simp only [u', MvPolynomial.eval₂Hom_C]; rfl
  have hcomm : u.comp (MvPolynomial.map (L.restrictSubalgebraHom A)) = (levelSubalgebraHom L B).comp u' := by
    refine MvPolynomial.ringHom_ext (fun a => Subtype.ext ?_) (fun i => Subtype.ext ?_)
    · simp only [RingHom.comp_apply, MvPolynomial.map_C, levelSubalgebraHom_apply_coe, hC, hC', hθ]; rfl
    · simp only [RingHom.comp_apply, MvPolynomial.map_X, levelSubalgebraHom_apply_coe, hX, hX', map_X]
  have hinj : Function.Injective u' := by
    have h1 : (levelSubalgebra L B).val.toRingHom.comp u' =
        MvPolynomial.eval₂Hom (θ'.comp (L.restrictSubalgebra A).val.toRingHom) (fun i => (X i : MvPowerSeries σ L.FormField)) := by
      refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
      · simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C]; exact hC' a
      · simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X']; exact hX' i
    have h2 := LinearlyDisjointSquares.eval₂Hom_X_injective_of_constantCoeff (θ'.comp (L.restrictSubalgebra A).val.toRingHom) (fun a : L.restrictSubalgebra A => (a : L.FormField))
      (fun a ha => Subtype.ext ha) (fun a => h0 _)
    rw [← h1] at h2
    exact fun a b hab => h2 (by simp only [RingHom.comp_apply, hab])
  have hH : ∀ s : Finset (MvPolynomial σ A), ∃ (m : ℕ) (e : Fin (m + 1) → MvPolynomial σ A)
      (U : MvPolynomial σ A → Fin (m + 1) → MvPolynomial σ (L.restrictSubalgebra A)), e 0 = 1 ∧
      (∀ a ∈ s, a = ∑ j, MvPolynomial.map (L.restrictSubalgebraHom A) (U a j) * e j) ∧
      ∀ w : Fin (m + 1) → levelSubalgebra L B, ∑ j, u (e j) * levelSubalgebraHom L B (w j) = 0 → ∀ j, w j = 0 := by
    intro s
    obtain ⟨m, ε, v, he0, he, hind, hrep⟩ := ChartDefinedOverForm.exists_linearIndep_expansion_of_isChartDefinedOverForm hS L A hch (s.biUnion fun P => P.coeffs)
    refine ⟨m, fun j => integralConstant A (ε j) (he j), fun P j => ∑ α ∈ P.support, MvPolynomial.monomial α (v (P.coeff α) j), ?_, ?_, ?_⟩
    · show MvPolynomial.C _ = 1
      rw [← MvPolynomial.C_1]; congr 1; exact Subtype.ext (by simp [he0])
    · intro P hP
      refine MvPolynomial.ext _ _ fun α => ?_
      rw [MvPolynomial.coeff_sum]
      have hU : ∀ j, MvPolynomial.coeff α (∑ β ∈ P.support, MvPolynomial.monomial β (v (P.coeff β) j)) =
          if α ∈ P.support then v (P.coeff α) j else 0 := by
        intro j
        rw [MvPolynomial.coeff_sum]
        simp only [MvPolynomial.coeff_monomial]
        rw [Finset.sum_ite_eq']
      have hterm : ∀ j, MvPolynomial.coeff α (MvPolynomial.map (L.restrictSubalgebraHom A)
          (∑ β ∈ P.support, MvPolynomial.monomial β (v (P.coeff β) j)) * integralConstant A (ε j) (he j)) =
          (⟨algebraMap g.Eb K (ε j), ChartDefinedOverForm.algebraMap_mem_of_valuation_le_one A (he j)⟩ : A) * L.restrictSubalgebraHom A (if α ∈ P.support then v (P.coeff α) j else 0) := by
        intro j
        rw [mul_comm, integralConstant, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, hU]
      refine Eq.trans ?_ (Finset.sum_congr rfl fun j _ => (hterm j).symm)
      by_cases hα : α ∈ P.support
      · simp only [if_pos hα]
        apply Subtype.ext
        have hmem : P.coeff α ∈ s.biUnion fun P => P.coeffs :=
          Finset.mem_biUnion.mpr ⟨P, hP, MvPolynomial.coeff_mem_coeffs _ (MvPolynomial.mem_support_iff.mp hα)⟩
        rw [hrep _ hmem]
        have : ∀ z : Fin (m + 1) → A, ((∑ j, z j : A) : K) = ∑ j, (z j : K) := fun z => map_sum A.val z _
        rw [this]
        rfl
      · simp only [if_neg hα, map_zero, mul_zero, Finset.sum_const_zero]
        exact MvPolynomial.notMem_support_iff.mp hα
    · intro w hw j
      apply Subtype.ext
      ext d
      have h1 := congrArg (fun z : B => coeff d (z : MvPowerSeries σ K)) hw
      simp only at h1
      have h2 : ∀ z : Fin (m + 1) → B, ((∑ j, z j : B) : MvPowerSeries σ K) = ∑ j, (z j : MvPowerSeries σ K) :=
        fun z => map_sum B.val z _
      rw [h2, map_sum] at h1
      have h3 : ∑ j, algebraMap g.Eb K (ε j) * L.incl (coeff d (w j : MvPowerSeries σ L.FormField)) = 0 := by
        have h4 : (coeff d) ((0 : B) : MvPowerSeries σ K) = 0 := by simp
        rw [← h4, ← h1]
        refine Finset.sum_congr rfl fun j _ => ?_
        show _ = coeff d ((u (integralConstant A (ε j) (he j)) : MvPowerSeries σ K) * powerSeriesMap L (w j))
        rw [map_integralConstant A B θ u hC, coeff_C_mul, coeff_map]
      exact hLD kk g K L (m + 1) ε (fun j => coeff d (w j : MvPowerSeries σ L.FormField)) hind h3 j
  have hsurj : ∀ b : B, ∃ (n : ℕ) (a : Fin n → MvPolynomial σ A) (s : Fin n → levelSubalgebra L B), b = ∑ i, u (a i) * levelSubalgebraHom L B (s i) := by
    intro b
    obtain ⟨n, c, y, hcy, hrep⟩ := exists_sum_repr_of_mem_carrier L B hcar (b : MvPowerSeries σ K) b.2
    refine ⟨n, fun i => integralConstant A (c i) (hcy i).1, fun i => ⟨y i, (hcy i).2⟩, Subtype.ext ?_⟩
    rw [hrep]
    have : ∀ z : Fin n → B, ((∑ j, z j : B) : MvPowerSeries σ K) = ∑ j, (z j : MvPowerSeries σ K) := fun z => map_sum B.val z _
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    show _ = (u (integralConstant A (c i) (hcy i).1) : MvPowerSeries σ K) * powerSeriesMap L (y i)
    rw [map_integralConstant A B θ u hC]
  refine ⟨u', hX', hC', ?_, hcomm.symm, ?_⟩
  · exact (Desingularization.SemistableReduction.LevelSubrings.EtaleDescent.ringHom_etale_iff_etale_of_linearlyDisjoint (MvPolynomial.map (L.restrictSubalgebraHom A)) u' u (levelSubalgebraHom L B) hcomm hinj hH hsurj).1 hu
  · exact fun Q hQ => LinearlyDisjointSquares.exists_isPrime_comap_eq_of_linearIndep_square (MvPolynomial.map (L.restrictSubalgebraHom A)) u' u (levelSubalgebraHom L B) hcomm hinj hH hsurj Q hQ

end

end Desingularization.SemistableReduction.LevelIdeals.LevelSubalgebra

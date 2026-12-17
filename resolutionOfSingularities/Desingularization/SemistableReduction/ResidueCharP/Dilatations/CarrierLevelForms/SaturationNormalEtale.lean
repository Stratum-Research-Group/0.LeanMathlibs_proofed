import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LogChartNormalizedBlowup
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LevelMonoidAlgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.AdjoinTermsFG
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.EtalenessOverLogCoordinates
import Desingularization.SemistableReduction.LevelModels.PolytopeMonoid.PolytopeMonoid
open scoped BigOperators NNReal TensorProduct

universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.HomogeneousComponents

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {r c d : ℕ}

theorem uniformizerShift_normalForm_left (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (R : Subalgebra vk.integer K)
    (hsh : ∀ x ∈ monoidTermAlgebra (vk := vk) e Set.univ y W, ∃ n : ℕ, algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ n * x ∈ R)
    (hRL : R ≤ monoidTermAlgebra e Set.univ y W) {X : Type*} [AddCommGroup X] [Module R X] :
    letI := (Subalgebra.inclusion hRL).toRingHom.toAlgebra
    ∀ t : monoidTermAlgebra (vk := vk) e Set.univ y W ⊗[R] X, ∃ (n : ℕ) (x : X), t = uniformizerInvPow (vk := vk) e y W n ⊗ₜ[R] x := by
  let L₀ := monoidTermAlgebra (vk := vk) e Set.univ y W
  letI : CommRing R := R.toCommRing
  let alg : Algebra R L₀ := (Subalgebra.inclusion hRL).toRingHom.toAlgebra
  letI : Algebra R L₀ := alg
  letI : SMul R L₀ := alg.toSMul
  letI : Module R L₀ := alg.toModule
  letI : IsScalarTower R R L₀ := IsScalarTower.left R
  letI : IsScalarTower R R X := IsScalarTower.left R
  letI : TensorProduct.CompatibleSMul R R L₀ X := TensorProduct.CompatibleSMul.isScalarTower
  have hsi := algebraMap_uniformizer_mul_inv (vk := vk) (K := K)
  intro t
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by rw [TensorProduct.tmul_zero]⟩
  | tmul l x =>
    obtain ⟨n, hnl⟩ := hsh l l.2
    let p : R := ⟨algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ n * l, hnl⟩
    have hl : l = (p • (uniformizerInvPow (vk := vk) e y W n : L₀) : L₀) := by
      apply Subtype.ext
      rw [Algebra.smul_def, MulMemClass.coe_mul, algebraMap_inclusion_apply]
      change (l : K) = algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ n * l * algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk)⁻¹ ^ n
      rw [mul_right_comm, ← mul_pow, hsi, one_pow, one_mul]
    refine ⟨n, p • x, ?_⟩
    rw [hl, TensorProduct.smul_tmul]
  | add t1 t2 h1 h2 =>
    obtain ⟨n1, x1, rfl⟩ := h1
    obtain ⟨n2, x2, rfl⟩ := h2
    let m1 : R := ⟨algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ n1, R.pow_mem (algebraMap_uniformizer_mem R) n1⟩
    let m2 : R := ⟨algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ n2, R.pow_mem (algebraMap_uniformizer_mem R) n2⟩
    have e1 : uniformizerInvPow (vk := vk) e y W n1 = (m2 • (uniformizerInvPow (vk := vk) e y W (n1 + n2) : L₀) : L₀) := by
      apply Subtype.ext
      rw [Algebra.smul_def, MulMemClass.coe_mul, algebraMap_inclusion_apply]
      change algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk)⁻¹ ^ n1 = algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ n2 * algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk)⁻¹ ^ (n1 + n2)
      rw [pow_add, mul_left_comm, ← mul_pow, hsi, one_pow, mul_one]
    have e2 : uniformizerInvPow (vk := vk) e y W n2 = (m1 • (uniformizerInvPow (vk := vk) e y W (n1 + n2) : L₀) : L₀) := by
      apply Subtype.ext
      rw [Algebra.smul_def, MulMemClass.coe_mul, algebraMap_inclusion_apply]
      change algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk)⁻¹ ^ n2 = algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ n1 * algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk)⁻¹ ^ (n1 + n2)
      rw [pow_add, ← mul_assoc, ← mul_pow, hsi, one_pow, one_mul]
    refine ⟨n1 + n2, m2 • x1 + m1 • x2, ?_⟩
    rw [e1, e2, TensorProduct.smul_tmul, TensorProduct.smul_tmul, TensorProduct.tmul_add]

theorem uniformizerShift_normalForm_right (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (R : Subalgebra vk.integer K)
    (hsh : ∀ x ∈ monoidTermAlgebra (vk := vk) e Set.univ y W, ∃ n : ℕ, algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ n * x ∈ R)
    (hRL : R ≤ monoidTermAlgebra e Set.univ y W) {X : Type*} [AddCommGroup X] [Module R X] :
    letI := (Subalgebra.inclusion hRL).toRingHom.toAlgebra
    ∀ t : X ⊗[R] monoidTermAlgebra (vk := vk) e Set.univ y W, ∃ (n : ℕ) (x : X), t = x ⊗ₜ[R] uniformizerInvPow (vk := vk) e y W n := by
  let _ := (Subalgebra.inclusion hRL).toRingHom.toAlgebra
  intro t
  obtain ⟨n, x, hx⟩ := uniformizerShift_normalForm_left e y W R hsh hRL (X := X) (TensorProduct.comm R X _ t)
  refine ⟨n, x, ?_⟩
  have := congrArg (TensorProduct.comm R X (monoidTermAlgebra (vk := vk) e Set.univ y W)).symm hx
  rw [LinearEquiv.symm_apply_apply] at this
  rw [this, TensorProduct.comm_symm_tmul]

theorem mem_of_isIntegral_of_mul_mem (R : Subalgebra vk.integer K) [IsIntegrallyClosed R] {x b : K} (hx : IsIntegral R x) (hb : b ∈ R) (hb0 : b ≠ 0)
    (hbx : b * x ∈ R) : x ∈ R := by
  have hinj : Function.Injective (algebraMap R K) := Subtype.val_injective
  let φ : FractionRing R →+* K := IsFractionRing.lift hinj
  have hφ : ∀ a : R, φ (algebraMap R (FractionRing R) a) = (a : K) := fun a => IsFractionRing.lift_algebraMap hinj a
  let yy : FractionRing R := algebraMap R (FractionRing R) ⟨b * x, hbx⟩ / algebraMap R (FractionRing R) ⟨b, hb⟩
  have hy : φ yy = x := by
    simp only [yy, map_div₀, hφ]
    rw [mul_div_cancel_left₀ _ hb0]
  have hint : IsIntegral R yy := by
    obtain ⟨p, hp, hp0⟩ := hx
    refine ⟨p, hp, φ.injective ?_⟩
    rw [map_zero, Polynomial.hom_eval₂, hy]
    have : φ.comp (algebraMap R (FractionRing R)) = algebraMap R K := RingHom.ext hφ
    rw [this]; exact hp0
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  rw [← hy, ← ha, hφ]; exact a.2
end

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_uniformizer_pow_mul_mem_polytopeMonoid (L : DiscreteSubfieldOver g B) {r m : ℕ} (t : Fin m → Fin r → g.Ebˣ) (q : L.E × (Fin r → ℤ)) : ∃ n : ℕ, (L.subfieldUniformizer ^ n * q.1, q.2) ∈ polytopeMonoid L t := by
  obtain ⟨n, hn⟩ := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.exists_pow_mul_mem_polytopeMonoid (vk := g.vE) t L.lt ((q.1 : g.Eb), q.2)
  exact ⟨n, hn⟩

theorem monomialTerm_subfieldUniformizer_pow_mul (L : FunctionFieldFormOver g B K) {r : ℕ} (e : Fin r → L.FormFieldˣ) (q : L.E × (Fin r → ℤ)) (n : ℕ) :
    monomialTerm e (L.subfieldUniformizer ^ n * q.1, q.2) = L.uniformizerForm ^ n * monomialTerm e q := by
  show algebraMap L.E L.FormField (_ * q.1) * _ = _ * (algebraMap L.E L.FormField q.1 * _)
  rw [map_mul, map_pow, mul_assoc]; rfl

theorem exists_uniformizer_pow_mul_mem_logChartAlgebra (L : FunctionFieldFormOver g B K) {r s m : ℕ} (t : Fin m → Fin r → g.Ebˣ) (e : Fin r → L.FormFieldˣ) (z : Fin s → L.FormField) :
    ∀ x ∈ monoidTermAlgebra (vk := L.valuation) e Set.univ z (Fin.elim0 : Fin 0 → L.FormField), ∃ n : ℕ, algebraMap L.E L.FormField (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ L.valuation) ^ n * x ∈ logChartAlgebra L t e z := by
  intro x hx
  refine exists_pow_mul_mem_of_mem_adjoin _ _ (algebraMap_uniformizer_mem _) ?_ hx
  rintro _ ((⟨q, -, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · obtain ⟨n, hn⟩ := exists_uniformizer_pow_mul_mem_polytopeMonoid L.toDiscreteSubfieldOver t q
    refine ⟨n, ?_⟩
    have h := monomialTerm_mem_monoidTermAlgebra (vk := L.valuation) e z (Fin.elim0 : Fin 0 → L.FormField) hn
    rw [monomialTerm_subfieldUniformizer_pow_mul] at h
    exact h
  · exact ⟨0, by rw [pow_zero, one_mul]; exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))⟩
  · exact i.elim0

theorem saturationNormalEtale_of_specLocalization (L : FunctionFieldFormOver g B K) (hB : SpecLocalizationProperties L.valuation) : SaturationNormalEtale L := by
  intro A r s m m' t t' e z hch hm hm' hsub
  obtain ⟨hchart, -, ⟨hPA, hE⟩, hLI⟩ := hch
  have hPP' := monoidTermAlgebra_mono (vk := L.valuation) e z (Fin.elim0 : Fin 0 → L.FormField) hsub
  have hP'L := monoidTermAlgebra_mono (vk := L.valuation) e (Q := polytopeMonoid L.toDiscreteSubfieldOver t') z (Fin.elim0 : Fin 0 → L.FormField) (Set.subset_univ _)
  have hPL := monoidTermAlgebra_mono (vk := L.valuation) e (Q := polytopeMonoid L.toDiscreteSubfieldOver t) z (Fin.elim0 : Fin 0 → L.FormField) (Set.subset_univ _)
  have hAA' := le_adjoinTerms A e (polytopeMonoid L.toDiscreteSubfieldOver t')
  have hP'A' := monoidTermAlgebra_le_adjoinTerms A e (Q := polytopeMonoid L.toDiscreteSubfieldOver t) (Q' := polytopeMonoid L.toDiscreteSubfieldOver t') z (Fin.elim0 : Fin 0 → L.FormField) hPA
  have hgen : ∀ x ∈ adjoinTerms A e (polytopeMonoid L.toDiscreteSubfieldOver t'),
      x ∈ Algebra.adjoin L.valuation.integer ((A : Set L.FormField) ∪ monoidTermAlgebra (vk := L.valuation) e (polytopeMonoid L.toDiscreteSubfieldOver t') z (Fin.elim0 : Fin 0 → L.FormField)) := by
    intro x hx
    refine (Algebra.adjoin_le ?_ : adjoinTerms A e (polytopeMonoid L.toDiscreteSubfieldOver t') ≤ _) hx
    rintro w (hw | ⟨a, ha, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hw)
    · exact Algebra.subset_adjoin (Or.inr (monomialTerm_mem_monoidTermAlgebra e z _ ha))
  have hE' : IsEtaleInclusion (logChartAlgebra L t' e z) (adjoinTerms A e (polytopeMonoid L.toDiscreteSubfieldOver t')) hP'A' := by
    refine isEtaleInclusion_of_le_of_eq_tmul _ _ _ A _ hPP' hP'L hPL hPA hAA' hP'A' hgen ?_ hE
    intro τ
    let _ : Algebra (monoidTermAlgebra (vk := L.valuation) e (polytopeMonoid L.toDiscreteSubfieldOver t) z (Fin.elim0 : Fin 0 → L.FormField)) A := (Subalgebra.inclusion hPA).toRingHom.toAlgebra
    obtain ⟨n, x, hx⟩ := uniformizerShift_normalForm_left e z (Fin.elim0 : Fin 0 → L.FormField) _ (exists_uniformizer_pow_mul_mem_logChartAlgebra L t e z) hPL (X := A) τ
    exact ⟨_, x, uniformizerInvPow_ne_zero e z _ n, hx⟩
  have hπ0 : algebraMap L.E L.FormField (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ L.valuation) ≠ 0 := (map_ne_zero _).2 (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne (vk := L.valuation))
  have hle : adjoinTerms A e (polytopeMonoid L.toDiscreteSubfieldOver t') ≤ away A (algebraMap L.E L.FormField (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ L.valuation)) := by
    refine Algebra.adjoin_le ?_
    have hinv : (algebraMap L.E L.FormField (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ L.valuation))⁻¹ ∈ away A (algebraMap L.E L.FormField (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ L.valuation)) := Algebra.subset_adjoin (Or.inr rfl)
    rintro x (hx | ⟨q, -, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hx)
    · obtain ⟨n, hn⟩ := exists_uniformizer_pow_mul_mem_polytopeMonoid L.toDiscreteSubfieldOver t q
      have h1 : monomialTerm e q = monomialTerm e (L.subfieldUniformizer ^ n * q.1, q.2) * (algebraMap L.E L.FormField (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ L.valuation))⁻¹ ^ n := by
        rw [monomialTerm_subfieldUniformizer_pow_mul]
        show _ = algebraMap L.E L.FormField (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ L.valuation) ^ n * _ * _
        rw [mul_right_comm, ← mul_pow, mul_inv_cancel₀ hπ0, one_pow, one_mul]
      rw [h1]
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl (hPA (monomialTerm_mem_monoidTermAlgebra e z _ hn)))) (pow_mem hinv n)
  have hnor' : IsIntegrallyClosed (logChartAlgebra L t' e z) := logChartAlgebraIntegrallyClosed kk g B K L r s m' t' e z (fun h => by omega) hLI
  have hnorm : ∀ x : L.FormField, IsIntegral (adjoinTerms A e (polytopeMonoid L.toDiscreteSubfieldOver t')) x → x ∈ adjoinTerms A e (polytopeMonoid L.toDiscreteSubfieldOver t') := by
    refine mem_of_isIntegral_of_isEtaleInclusion hB _ _ A _ hP'L hP'A' hAA' hchart (algebraMap L.E L.FormField (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ L.valuation)) (algebraMap_uniformizer_mem A) hπ0 hle ?_ ?_ ?_ hE'
    · rw [← map_inv₀]; exact algebraMap_mem_monoidTermAlgebra_univ e z _ _
    · intro w hw
      let _ : Algebra (monoidTermAlgebra (vk := L.valuation) e (polytopeMonoid L.toDiscreteSubfieldOver t') z (Fin.elim0 : Fin 0 → L.FormField)) (monoidTermAlgebra (vk := L.valuation) e Set.univ z (Fin.elim0 : Fin 0 → L.FormField)) :=
        (Subalgebra.inclusion hP'L).toRingHom.toAlgebra
      obtain ⟨n, hn⟩ := exists_uniformizer_pow_mul_mem_logChartAlgebra L t' e z w w.2
      refine mem_of_isIntegral_of_mul_mem (logChartAlgebra L t' e z) ?_ (Subalgebra.pow_mem _ (algebraMap_uniformizer_mem _) n) (pow_ne_zero n hπ0) hn
      exact IsIntegral.map_of_comp_eq (RingHom.id _) (Subalgebra.val _).toRingHom (RingHom.ext fun _ => rfl) hw
    · intro τ
      let _ : Algebra (monoidTermAlgebra (vk := L.valuation) e (polytopeMonoid L.toDiscreteSubfieldOver t') z (Fin.elim0 : Fin 0 → L.FormField)) (adjoinTerms A e (polytopeMonoid L.toDiscreteSubfieldOver t')) :=
        (Subalgebra.inclusion hP'A').toRingHom.toAlgebra
      obtain ⟨n, x, hx⟩ := uniformizerShift_normalForm_right e z (Fin.elim0 : Fin 0 → L.FormField) _ (exists_uniformizer_pow_mul_mem_logChartAlgebra L t' e z) hP'L (X := adjoinTerms A e (polytopeMonoid L.toDiscreteSubfieldOver t')) τ
      exact ⟨x, _, uniformizerInvPow_ne_zero e z _ n, hx⟩
  exact ⟨hnorm, hP'A', hE'⟩

theorem logChartAway_of_specLocalization (L : FunctionFieldFormOver g B K) (hB : SpecLocalizationProperties L.valuation) : LogChartAway L := by
  intro A' r s m t e z f hch hf hf0
  obtain ⟨hc, hm, ⟨hPA, hE⟩, hLI⟩ := hch
  have hAa : A' ≤ away A' f := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  refine ⟨(hB.away_chart hc hf hf0).1, hm, ⟨hPA.trans hAa, ?_⟩, hLI⟩
  unfold IsEtaleInclusion at hE ⊢
  letI i1 : Algebra (logChartAlgebra L t e z) A' := (Subalgebra.inclusion hPA).toRingHom.toAlgebra
  letI i2 : Algebra A' (away A' f) := (Subalgebra.inclusion hAa).toRingHom.toAlgebra
  letI i3 : Algebra (logChartAlgebra L t e z) (away A' f) := (Subalgebra.inclusion (hPA.trans hAa)).toRingHom.toAlgebra
  letI : @IsScalarTower (logChartAlgebra L t e z) A' (away A' f) i1.toSMul i2.toSMul i3.toSMul :=
    @IsScalarTower.of_algebraMap_eq (logChartAlgebra L t e z) A' (away A' f)
      (logChartAlgebra L t e z).toCommSemiring A'.toCommSemiring (away A' f).toSemiring
      i1 i2 i3 (fun _ => rfl)
  have : IsLocalization.Away (⟨f, hf⟩ : A') (away A' f) := LogChartsNearGoodPoints.isLocalization_away hB (⟨f, hf⟩ : A') hf0
  have : Algebra.Etale A' (away A' f) := Algebra.Etale.of_isLocalizationAway (⟨f, hf⟩ : A')
  have : Algebra.Etale (logChartAlgebra L t e z) A' := hE
  exact Algebra.Etale.comp (logChartAlgebra L t e z) A' (away A' f)
end

end Desingularization.SemistableReduction.LevelIdeals

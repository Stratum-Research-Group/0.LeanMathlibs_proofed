import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RationalModuloPowers
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RescaledSeries
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type} (A : Subalgebra k K)

def restrictCoeffs (F : MvPowerSeries σ K) (h : HasCoeffsIn (A : Set K) F) : MvPowerSeries σ A := fun d => ⟨coeff d F, h d⟩

lemma map_val_restrictCoeffs (F : MvPowerSeries σ K) (h : HasCoeffsIn (A : Set K) F) :
    MvPowerSeries.map A.val.toRingHom (restrictCoeffs A F h) = F := by
  ext d
  rw [coeff_map]
  rfl

lemma eq_of_map_val_eq {F G : MvPowerSeries σ A}
    (h : MvPowerSeries.map A.val.toRingHom F = MvPowerSeries.map A.val.toRingHom G) : F = G := by
  ext d
  have := congrArg (coeff d) h
  rw [coeff_map, coeff_map] at this
  exact this

lemma mvPowerSeriesMap_val_coe_mvPolynomial (h : MvPolynomial σ A) :
    MvPowerSeries.map A.val.toRingHom (h : MvPowerSeries σ A) = ((h.map A.val.toRingHom : MvPolynomial σ K) : MvPowerSeries σ K) := by
  ext d
  rw [coeff_map, MvPolynomial.coeff_coe, MvPolynomial.coeff_coe, MvPolynomial.coeff_map]

lemma hasCoeffsIn_map_val (G : MvPowerSeries σ A) : HasCoeffsIn (A : Set K) (MvPowerSeries.map A.val.toRingHom G) := by
  intro d
  rw [coeff_map]
  exact (coeff d G).2

noncomputable def restrictPolyCoeffs (h : MvPolynomial σ K) (hh : ∀ d, h.coeff d ∈ A) : MvPolynomial σ A :=
  ∑ d ∈ h.support, MvPolynomial.monomial d ⟨h.coeff d, hh d⟩

lemma map_val_restrictPolyCoeffs (h : MvPolynomial σ K) (hh : ∀ d, h.coeff d ∈ A) : (restrictPolyCoeffs A h hh).map A.val.toRingHom = h := by
  classical
  rw [restrictPolyCoeffs, map_sum]
  conv_rhs => rw [h.as_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.map_monomial]
  rfl

lemma isRationalModulo_map_val_of_isRationalMod (t : A) (F : MvPowerSeries σ A) (hr : IsRationalMod t F) :
    IsRationalModulo (A : Set K) (t : K) (MvPowerSeries.map A.val.toRingHom F) := by
  obtain ⟨h, P, G, h0, e⟩ := hr
  refine ⟨h.map A.val.toRingHom, P.map A.val.toRingHom, MvPowerSeries.map A.val.toRingHom G,
    fun d => by rw [MvPolynomial.coeff_map]; exact (h.coeff d).2,
    fun d => by rw [MvPolynomial.coeff_map]; exact (P.coeff d).2, ?_, hasCoeffsIn_map_val A G, ?_⟩
  · rw [MvPolynomial.coeff_map, h0]; rfl
  · have := congrArg (MvPowerSeries.map A.val.toRingHom) e
    rw [map_sub, map_mul, map_mul, mvPowerSeriesMap_val_coe_mvPolynomial, mvPowerSeriesMap_val_coe_mvPolynomial, MvPowerSeries.map_C] at this
    exact this

lemma isRationalMod_restrictCoeffs_of_isRationalModulo (t : A) (F : MvPowerSeries σ K) (hF : HasCoeffsIn (A : Set K) F)
    (hr : IsRationalModulo (A : Set K) (t : K) F) : IsRationalMod t (restrictCoeffs A F hF) := by
  obtain ⟨h, P, G, hh, hP, h0, hG, e⟩ := hr
  refine ⟨restrictPolyCoeffs A h hh, restrictPolyCoeffs A P hP, restrictCoeffs A G hG, ?_, ?_⟩
  · apply Subtype.val_injective
    have := congrArg (fun q => MvPolynomial.coeff 0 q) (map_val_restrictPolyCoeffs A h hh)
    simp only [MvPolynomial.coeff_map] at this
    show _ = ((1 : A) : K)
    rw [OneMemClass.coe_one]
    exact this.trans h0
  · apply eq_of_map_val_eq A
    rw [map_sub, map_mul, map_mul, mvPowerSeriesMap_val_coe_mvPolynomial, mvPowerSeriesMap_val_coe_mvPolynomial, map_val_restrictPolyCoeffs, map_val_restrictPolyCoeffs, map_val_restrictCoeffs, map_val_restrictCoeffs, MvPowerSeries.map_C]
    exact e

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type} (A : Subalgebra k K)

lemma hasCoeffsIn_mul {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (A : Set K) F) (hG : HasCoeffsIn (A : Set K) G) :
    HasCoeffsIn (A : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact A.sum_mem fun x _ => A.mul_mem (hF _) (hG _)

lemma hasCoeffsIn_add {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (A : Set K) F) (hG : HasCoeffsIn (A : Set K) G) :
    HasCoeffsIn (A : Set K) (F + G) := fun d => by rw [map_add]; exact A.add_mem (hF d) (hG d)

lemma hasCoeffsIn_C {a : K} (ha : a ∈ A) : HasCoeffsIn (A : Set K) (C a : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_C]
  split_ifs
  · exact ha
  · exact A.zero_mem

lemma hasCoeffsIn_coe_mvPolynomial {h : MvPolynomial σ K} (hh : ∀ d, h.coeff d ∈ A) : HasCoeffsIn (A : Set K) (h : MvPowerSeries σ K) :=
  fun d => by rw [MvPolynomial.coeff_coe]; exact hh d

lemma coeff_mul_mem_of_coeff_mem {h h' : MvPolynomial σ K} (hh : ∀ d, h.coeff d ∈ A) (hh' : ∀ d, h'.coeff d ∈ A) :
    ∀ d, (h * h').coeff d ∈ A := by
  classical
  intro d
  rw [MvPolynomial.coeff_mul]
  exact A.sum_mem fun x _ => A.mul_mem (hh _) (hh' _)

lemma coeff_add_mem_of_coeff_mem {h h' : MvPolynomial σ K} (hh : ∀ d, h.coeff d ∈ A) (hh' : ∀ d, h'.coeff d ∈ A) :
    ∀ d, (h + h').coeff d ∈ A := fun d => by rw [MvPolynomial.coeff_add_apply]; exact A.add_mem (hh d) (hh' d)

lemma coeff_zero_mul_eq_one_of_eq_one (h h' : MvPolynomial σ K) (e : h.coeff 0 = 1) (e' : h'.coeff 0 = 1) : (h * h').coeff 0 = 1 := by
  have := map_mul (MvPolynomial.constantCoeff (σ := σ) (R := K)) h h'
  simp only [MvPolynomial.constantCoeff_eq] at this
  rw [this, e, e', one_mul]

def CoeffMemAndRationalModPow (T : K) (F : MvPowerSeries σ K) : Prop := HasCoeffsIn (A : Set K) F ∧ ∀ n : ℕ, IsRationalModulo (A : Set K) (T ^ n) F

lemma isRationalModulo_add {t : K} (ht : t ∈ A) {F G : MvPowerSeries σ K} (hF : IsRationalModulo (A : Set K) t F)
    (hG : IsRationalModulo (A : Set K) t G) : IsRationalModulo (A : Set K) t (F + G) := by
  obtain ⟨h1, P1, G1, hh1, hP1, e1, hG1, q1⟩ := hF
  obtain ⟨h2, P2, G2, hh2, hP2, e2, hG2, q2⟩ := hG
  refine ⟨h1 * h2, h2 * P1 + h1 * P2, (h2 : MvPowerSeries σ K) * G1 + (h1 : MvPowerSeries σ K) * G2,
    coeff_mul_mem_of_coeff_mem A hh1 hh2, coeff_add_mem_of_coeff_mem A (coeff_mul_mem_of_coeff_mem A hh2 hP1) (coeff_mul_mem_of_coeff_mem A hh1 hP2), coeff_zero_mul_eq_one_of_eq_one h1 h2 e1 e2,
    hasCoeffsIn_add A (hasCoeffsIn_mul A (hasCoeffsIn_coe_mvPolynomial A hh2) hG1) (hasCoeffsIn_mul A (hasCoeffsIn_coe_mvPolynomial A hh1) hG2), ?_⟩
  rw [MvPolynomial.coe_mul, MvPolynomial.coe_add, MvPolynomial.coe_mul, MvPolynomial.coe_mul]
  linear_combination (h2 : MvPowerSeries σ K) * q1 + (h1 : MvPowerSeries σ K) * q2

lemma isRationalModulo_mul {t : K} (ht : t ∈ A) {F G : MvPowerSeries σ K} (hF : IsRationalModulo (A : Set K) t F)
    (hG : IsRationalModulo (A : Set K) t G) : IsRationalModulo (A : Set K) t (F * G) := by
  obtain ⟨h1, P1, G1, hh1, hP1, e1, hG1, q1⟩ := hF
  obtain ⟨h2, P2, G2, hh2, hP2, e2, hG2, q2⟩ := hG
  refine ⟨h1 * h2, P1 * P2, G1 * (P2 : MvPowerSeries σ K) + (P1 : MvPowerSeries σ K) * G2 + C t * G1 * G2,
    coeff_mul_mem_of_coeff_mem A hh1 hh2, coeff_mul_mem_of_coeff_mem A hP1 hP2, coeff_zero_mul_eq_one_of_eq_one h1 h2 e1 e2,
    hasCoeffsIn_add A (hasCoeffsIn_add A (hasCoeffsIn_mul A hG1 (hasCoeffsIn_coe_mvPolynomial A hP2)) (hasCoeffsIn_mul A (hasCoeffsIn_coe_mvPolynomial A hP1) hG2))
      (hasCoeffsIn_mul A (hasCoeffsIn_mul A (hasCoeffsIn_C A ht) hG1) hG2), ?_⟩
  rw [MvPolynomial.coe_mul, MvPolynomial.coe_mul]
  linear_combination ((h2 : MvPowerSeries σ K) * G) * q1 + ((P1 : MvPowerSeries σ K) + C t * G1) * q2

lemma isRationalModulo_C {t a : K} (ha : a ∈ A) : IsRationalModulo (A : Set K) t (C a : MvPowerSeries σ K) := by
  classical
  refine ⟨1, MvPolynomial.C a, 0, fun d => ?_, fun d => ?_, by simp, fun d => by simp [A.zero_mem], by simp⟩
  · rw [MvPolynomial.coeff_one]; split_ifs
    · exact A.one_mem
    · exact A.zero_mem
  · rw [MvPolynomial.coeff_C]; split_ifs
    · exact ha
    · exact A.zero_mem

lemma coeffMemAndRationalModPow_add {T : K} (hT : T ∈ A) {F G : MvPowerSeries σ K} (hF : CoeffMemAndRationalModPow A T F) (hG : CoeffMemAndRationalModPow A T G) : CoeffMemAndRationalModPow A T (F + G) :=
  ⟨hasCoeffsIn_add A hF.1 hG.1, fun n => isRationalModulo_add A (A.pow_mem hT n) (hF.2 n) (hG.2 n)⟩

lemma coeffMemAndRationalModPow_mul {T : K} (hT : T ∈ A) {F G : MvPowerSeries σ K} (hF : CoeffMemAndRationalModPow A T F) (hG : CoeffMemAndRationalModPow A T G) : CoeffMemAndRationalModPow A T (F * G) :=
  ⟨hasCoeffsIn_mul A hF.1 hG.1, fun n => isRationalModulo_mul A (A.pow_mem hT n) (hF.2 n) (hG.2 n)⟩

lemma coeffMemAndRationalModPow_C {T a : K} (ha : a ∈ A) : CoeffMemAndRationalModPow A T (C a : MvPowerSeries σ K) := ⟨hasCoeffsIn_C A ha, fun _ => isRationalModulo_C A ha⟩

end

theorem isRationalModulo_pow_of_adjoin_eq_top {k K : Type u} [Field k] [Field K] [Algebra k K] {N : ℕ} (A : Subalgebra k K) (hA : GlobalPresentations.IsAffineChart A)
    (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin N) K) (hid : ∀ f, constantCoeff (τ f) = f) (T : K) (hT : T ∈ A)
    (hKeep : ∀ f ∈ A, HasCoeffsIn (A : Set K) (τ f)) (G : Set K) (hGA : G ⊆ A)
    (hG : ∀ g ∈ G, ∀ n : ℕ, IsRationalModulo (A : Set K) (T ^ n) (τ g)) (hk : ∀ c : k, algebraMap k K c ∈ G)
    {ι : Type} (v : ι → K) (hv : ∀ i, τ (v i) = C (v i)) (htop : IntermediateField.adjoin k (G ∪ Set.range v) = ⊤) :
    ∀ f ∈ A, ∀ n : ℕ, IsRationalModulo (A : Set K) (T ^ n) (τ f) := by
  classical
  let M : Subalgebra k K :=
    { carrier := {g | ∃ δ ∈ A, δ ≠ 0 ∧ CoeffMemAndRationalModPow A T (C δ * τ g)}
      mul_mem' := by
        rintro a b ⟨δ₁, h₁, n₁, e₁⟩ ⟨δ₂, h₂, n₂, e₂⟩
        refine ⟨δ₁ * δ₂, A.mul_mem h₁ h₂, mul_ne_zero n₁ n₂, ?_⟩
        have := coeffMemAndRationalModPow_mul A hT e₁ e₂
        rw [map_mul, map_mul]
        convert this using 1
        ring
      add_mem' := by
        rintro a b ⟨δ₁, h₁, n₁, e₁⟩ ⟨δ₂, h₂, n₂, e₂⟩
        refine ⟨δ₁ * δ₂, A.mul_mem h₁ h₂, mul_ne_zero n₁ n₂, ?_⟩
        have := coeffMemAndRationalModPow_add A hT (coeffMemAndRationalModPow_mul A hT (coeffMemAndRationalModPow_C A (σ := Fin N) (T := T) h₂) e₁) (coeffMemAndRationalModPow_mul A hT (coeffMemAndRationalModPow_C A (σ := Fin N) (T := T) h₁) e₂)
        rw [map_add, map_mul]
        convert this using 1
        ring
      algebraMap_mem' := by
        intro c
        refine ⟨1, A.one_mem, one_ne_zero, ?_⟩
        rw [map_one, one_mul]
        exact ⟨hKeep _ (hGA (hk c)), hG _ (hk c)⟩ }
  have hM : G ∪ Set.range v ⊆ M := by
    rintro g (hg | ⟨i, rfl⟩)
    · refine ⟨1, A.one_mem, one_ne_zero, ?_⟩
      rw [map_one, one_mul]
      exact ⟨hKeep _ (hGA hg), hG _ hg⟩
    · obtain ⟨a, ha, b, hb, hb0, e⟩ := hA.2.1 (v i)
      refine ⟨b, hb, hb0, ?_⟩
      rw [hv, ← map_mul, e, mul_div_cancel₀ _ hb0]
      exact coeffMemAndRationalModPow_C A ha
  intro f hf n
  have hf' : f ∈ IntermediateField.adjoin k (G ∪ Set.range v) := by rw [htop]; trivial
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hf'
  by_cases hs0 : s = 0
  · rw [hs0, div_zero, map_zero]
    simpa using isRationalModulo_C A (σ := Fin N) (t := T ^ n) A.zero_mem
  obtain ⟨δr, hδr, nr, er⟩ := (Algebra.adjoin_le hM) hr
  obtain ⟨δs, hδs, ns, es⟩ := (Algebra.adjoin_le hM) hs
  have eD := coeffMemAndRationalModPow_mul A hT (coeffMemAndRationalModPow_C A (σ := Fin N) (T := T) hδr) es
  have eN := coeffMemAndRationalModPow_mul A hT (coeffMemAndRationalModPow_C A (σ := Fin N) (T := T) hδs) er
  have hX := hKeep _ hf
  haveI : Algebra.FiniteType k A := Subalgebra.fg_iff_finiteType A |>.1 hA.1
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hDX : restrictCoeffs A _ eD.1 * restrictCoeffs A _ hX = restrictCoeffs A _ eN.1 := by
    apply eq_of_map_val_eq A
    rw [map_mul, map_val_restrictCoeffs, map_val_restrictCoeffs, map_val_restrictCoeffs]
    have e : τ s * τ (r / s) = τ r := by rw [← map_mul, mul_div_cancel₀ _ hs0]
    rw [show C δr * (C δs * τ s) * τ (r / s) = C δr * C δs * (τ s * τ (r / s)) by ring, e]
    ring
  have hD0 : restrictCoeffs A _ eD.1 ≠ 0 := by
    intro h0
    have := congrArg (MvPowerSeries.map A.val.toRingHom) h0
    rw [map_val_restrictCoeffs, map_zero] at this
    have h1 := congrArg constantCoeff this
    simp only [map_mul, constantCoeff_C, hid, map_zero] at h1
    exact mul_ne_zero nr (mul_ne_zero ns hs0) h1
  have key := isRationalMod_pow_of_mul_eq (⟨T, hT⟩ : A) _ _ _ hD0 hDX (fun m => isRationalMod_restrictCoeffs_of_isRationalModulo A _ _ eD.1 (by simpa using eD.2 m))
    (fun m => isRationalMod_restrictCoeffs_of_isRationalModulo A _ _ eN.1 (by simpa using eN.2 m)) n
  have := isRationalModulo_map_val_of_isRationalMod A _ _ key
  rw [map_val_restrictCoeffs] at this
  simpa using this

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RescaledSeries

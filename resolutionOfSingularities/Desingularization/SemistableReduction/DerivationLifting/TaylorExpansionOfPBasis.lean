import Desingularization.SemistableReduction.PthRootSeries.DiscCoordinates
import Desingularization.SemistableReduction.PthRootSeries.InitialCoordsPBasis
import Desingularization.SemistableReduction.TaylorPolydiscs.HullPointsJacobian
import Desingularization.SemistableReduction.OrthonormalFrames.RestrictedPowerSeriesBounds
import Desingularization.CompleteValuedFields.NormIntegralElements
universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.LastVariableCoordinates
open MvPowerSeries

section
variable {τ : Type*} {R : Type*} [CommRing R]

def CoeffsVanishBelowDegree (d : ℕ) (f : MvPowerSeries τ R) : Prop := ∀ K : τ →₀ ℕ, K.degree < d → coeff K f = 0

lemma CoeffsVanishBelowDegree.sum {d : ℕ} {ι : Type*} (s : Finset ι) {f : ι → MvPowerSeries τ R}
    (h : ∀ i ∈ s, CoeffsVanishBelowDegree d (f i)) : CoeffsVanishBelowDegree d (∑ i ∈ s, f i) := fun K hK => by
  rw [map_sum]
  exact Finset.sum_eq_zero fun i hi => h i hi K hK

lemma CoeffsVanishBelowDegree.mul {a b : ℕ} {f g : MvPowerSeries τ R} (hf : CoeffsVanishBelowDegree a f) (hg : CoeffsVanishBelowDegree b g) :
    CoeffsVanishBelowDegree (a + b) (f * g) := fun K hK => by
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have : x.1.degree + x.2.degree = K.degree := by rw [← hx, map_add]
  by_cases h1 : x.1.degree < a
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

lemma CoeffsVanishBelowDegree.mul_left {b : ℕ} (f : MvPowerSeries τ R) {g : MvPowerSeries τ R} (hg : CoeffsVanishBelowDegree b g) :
    CoeffsVanishBelowDegree b (f * g) := by
  simpa using (show CoeffsVanishBelowDegree 0 f from fun K hK => absurd hK (Nat.not_lt_zero _)).mul hg

lemma CoeffsVanishBelowDegree.pow {d : ℕ} {f : MvPowerSeries τ R} (hf : CoeffsVanishBelowDegree d f) : ∀ k : ℕ, CoeffsVanishBelowDegree (d * k) (f ^ k)
  | 0 => fun K hK => absurd hK (by simp)
  | k + 1 => by
    rw [pow_succ, mul_add, mul_one]
    exact (hf.pow k).mul hf

lemma coeffsVanishBelowDegree_one_iff {f : MvPowerSeries τ R} : CoeffsVanishBelowDegree 1 f ↔ constantCoeff f = 0 := by
  constructor
  · intro h
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact h 0 (by simp)
  · intro h K hK
    have : K = 0 := by
      have h0 : K.degree = 0 := by omega
      exact (Finsupp.degree_eq_zero_iff K).1 h0
    subst this
    rw [coeff_zero_eq_constantCoeff_apply, h]

lemma eq_zero_of_coeffsVanishBelowDegree {f : MvPowerSeries τ R} (h : ∀ K : τ →₀ ℕ, ∃ d, K.degree < d ∧ CoeffsVanishBelowDegree d f) :
    f = 0 := by
  ext K
  obtain ⟨d, hd, hf⟩ := h K
  rw [hf K hd, map_zero]

lemma charP_mvPowerSeries (p : ℕ) [CharP R p] : CharP (MvPowerSeries τ R) p :=
  charP_of_injective_ringHom (f := (C : R →+* MvPowerSeries τ R))
    (fun a b h => by simpa using congrArg constantCoeff h) p

theorem ringHom_ext_of_pBasis {D : Type*} [CommRing D] {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℕ) [hp : Fact p.Prime]
    [CharP R p] (u : ι → D)
    (hdec : ∀ x : D, ∃ a : (ι → Fin p) → D, x = ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p)
    (F G : D →+* MvPowerSeries τ R) (hu : ∀ m, F (u m) = G (u m))
    (hc : ∀ x, constantCoeff (F x) = constantCoeff (G x)) : F = G := by
  have := charP_mvPowerSeries (τ := τ) (R := R) p
  have key : ∀ N x, CoeffsVanishBelowDegree (p ^ N) (F x - G x) := by
    intro N
    induction N with
    | zero => intro x; rw [pow_zero, coeffsVanishBelowDegree_one_iff, map_sub, hc, sub_self]
    | succ N ih =>
      intro x
      obtain ⟨a, ha⟩ := hdec x
      rw [ha]
      have : F (∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p) - G (∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p) =
          ∑ I, (∏ m, F (u m) ^ (I m : ℕ)) * (F (a I) - G (a I)) ^ p := by
        simp only [map_sum, map_mul, map_prod, map_pow, hu]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [sub_pow_char, mul_sub]
      rw [this, pow_succ]
      exact CoeffsVanishBelowDegree.sum _ fun I _ => CoeffsVanishBelowDegree.mul_left _ ((ih (a I)).pow p)
  ext x K
  have h := eq_zero_of_coeffsVanishBelowDegree (f := F x - G x) fun K =>
    ⟨p ^ K.degree, Nat.lt_pow_self hp.out.one_lt, key _ x⟩
  rw [sub_eq_zero] at h
  rw [h]

theorem eq_C_constantCoeff_of_forall_exists_pow_char_eq {D : Type*} [CommRing D] (p : ℕ) [hp : Fact p.Prime] [CharP R p]
    (F : D →+* MvPowerSeries τ R) (S : Set D) (hS : ∀ x ∈ S, ∃ y ∈ S, y ^ p = x) :
    ∀ x ∈ S, F x = C (constantCoeff (F x)) := by
  have := charP_mvPowerSeries (τ := τ) (R := R) p
  have key : ∀ N, ∀ x ∈ S, CoeffsVanishBelowDegree (p ^ N) (F x - C (constantCoeff (F x))) := by
    intro N
    induction N with
    | zero => intro x _; rw [pow_zero, coeffsVanishBelowDegree_one_iff, map_sub, constantCoeff_C, sub_self]
    | succ N ih =>
      intro x hx
      obtain ⟨y, hy, rfl⟩ := hS x hx
      have : F (y ^ p) - C (constantCoeff (F (y ^ p))) = (F y - C (constantCoeff (F y))) ^ p := by
        rw [sub_pow_char, map_pow, map_pow, map_pow]
      rw [this, pow_succ]
      exact (ih y hy).pow p
  intro x hx
  have h := eq_zero_of_coeffsVanishBelowDegree (f := F x - C (constantCoeff (F x))) fun K =>
    ⟨p ^ K.degree, Nat.lt_pow_self hp.out.one_lt, key _ x hx⟩
  rwa [sub_eq_zero] at h

end

section
variable {σ τ : Type} {R : Type*} [CommRing R]

lemma hasSubst_of_constantCoeff_eq_zero [Finite σ] {a : σ → MvPowerSeries τ R} (ha : ∀ s, constantCoeff (a s) = 0) :
    HasSubst a := hasSubst_of_constantCoeff_zero ha

lemma constantCoeff_subst_of_constantCoeff_eq_zero [Finite σ] {a : σ → MvPowerSeries τ R}
    (ha : ∀ s, constantCoeff (a s) = 0) (f : MvPowerSeries σ R) :
    constantCoeff (subst a f) = constantCoeff f := by
  have hs := hasSubst_of_constantCoeff_eq_zero ha
  have hf : f = C (constantCoeff f) + (f - C (constantCoeff f)) := by ring
  conv_lhs => rw [hf]
  rw [subst_add hs, subst_C, map_add, constantCoeff_C,
    constantCoeff_subst_eq_zero hs ha (by rw [map_sub, constantCoeff_C, sub_self]), add_zero]

lemma degree_le_order_prod_pow {a : σ → MvPowerSeries τ R} (ha : ∀ i, constantCoeff (a i) = 0)
    (d : σ →₀ ℕ) : (d.degree : ℕ∞) ≤ order (d.prod fun s e => a s ^ e) := by
  unfold Finsupp.prod
  refine le_trans ?_ (le_order_prod _ _)
  have : (d.degree : ℕ∞) = ∑ i ∈ d.support, ((d i : ℕ) : ℕ∞) := by
    show ((∑ i ∈ d.support, d i : ℕ) : ℕ∞) = _
    push_cast; rfl
  rw [this]
  exact Finset.sum_le_sum fun s _ => le_order_pow_of_constantCoeff_eq_zero _ (ha s)

lemma coeff_single_one_prod_pow_of_degree_ne_one {a : σ → MvPowerSeries τ R} (ha : ∀ i, constantCoeff (a i) = 0)
    (d : σ →₀ ℕ) (b : τ) (hd : d.degree ≠ 1) :
    coeff (Finsupp.single b 1) (d.prod fun s e => a s ^ e) = 0 := by
  classical
  by_cases h0 : d.degree = 0
  · rw [Finsupp.degree_eq_zero_iff] at h0
    subst h0
    simp [coeff_one]
  · apply coeff_of_lt_order
    refine lt_of_lt_of_le ?_ (degree_le_order_prod_pow ha d)
    rw [Finsupp.degree_single]
    exact_mod_cast (by omega : 1 < d.degree)

lemma coeff_single_one_subst [Fintype σ] [DecidableEq σ] {a : σ → MvPowerSeries τ R}
    (ha : ∀ i, constantCoeff (a i) = 0) (f : MvPowerSeries σ R) (b : τ) :
    coeff (Finsupp.single b 1) (subst a f) =
      ∑ c, coeff (Finsupp.single c 1) f * coeff (Finsupp.single b 1) (a c) := by
  have hs : HasSubst a := hasSubst_of_constantCoeff_eq_zero ha
  rw [coeff_subst hs, finsum_eq_sum_of_support_subset (s := Finset.univ.image fun c => Finsupp.single c 1)]
  · rw [Finset.sum_image (fun x _ y _ h => Finsupp.single_left_injective one_ne_zero h)]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [Finsupp.prod_single_index, smul_eq_mul]
  · intro d hd
    simp only [Function.mem_support] at hd
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
    by_contra hne
    apply hd
    have : d.degree ≠ 1 := fun h1 => by
      obtain ⟨c, hc⟩ := Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation.exists_eq_single_of_degree_eq_one h1
      exact hne ⟨c, hc.symm⟩
    rw [coeff_single_one_prod_pow_of_degree_ne_one ha d b this, smul_zero]

lemma jacobianAtOrigin_eq_det_of_fixes_inr {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {P : Type u}
    [NormedField P] (F : α ⊕ β → MvPowerSeries (α ⊕ β) P) (hF : ∀ b, F (Sum.inr b) = X (Sum.inr b)) :
    Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin F = Matrix.det (Matrix.of fun a b => coeff (Finsupp.single (Sum.inl b) 1) (F (Sum.inl a))) := by
  unfold Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin
  have : (Matrix.of fun a b => coeff (Finsupp.single b 1) (F a)) =
      Matrix.fromBlocks (Matrix.of fun a b => coeff (Finsupp.single (Sum.inl b) 1) (F (Sum.inl a)))
        (Matrix.of fun a b => coeff (Finsupp.single (Sum.inr b) 1) (F (Sum.inl a))) 0 1 := by
    ext (a|a) (b|b)
    · simp
    · simp
    · simp [hF, coeff_X, Finsupp.single_left_inj (one_ne_zero (α := ℕ))]
    · by_cases h : a = b
      · subst h; simp [hF, coeff_X]
      · simp [hF, coeff_X, Finsupp.single_left_inj (one_ne_zero (α := ℕ)), Matrix.one_apply, h, Ne.symm h]
  rw [this, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

lemma jacobianAtOrigin_X {α : Type} [Fintype α] [DecidableEq α] {P : Type u} [NormedField P] :
    Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin (fun a => (X a : MvPowerSeries α P)) = 1 := by
  unfold Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin
  have : (Matrix.of fun a b => coeff (Finsupp.single b 1) (X a : MvPowerSeries α P)) = 1 := by
    ext a b
    by_cases h : a = b
    · subst h; simp [coeff_X]
    · simp [coeff_X, Finsupp.single_left_inj (one_ne_zero (α := ℕ)), Matrix.one_apply, h, Ne.symm h]
  rw [this, Matrix.det_one]

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {p : ℕ} [CharP Q p]
  {σ : Type} [Fintype σ] [DecidableEq σ]

noncomputable def taylorOfPBasis (hT : Desingularization.SemistableReduction.UniversalPolydiscs.ExistsUniqueTaylorMap.{u} p) (E : Subfield Q) (u : σ → E) (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) :
    E →+* MvPowerSeries σ Q :=
  (map E.subtype).comp (hT E σ u hu).exists.choose

variable (hT : Desingularization.SemistableReduction.UniversalPolydiscs.ExistsUniqueTaylorMap.{u} p) (E : Subfield Q) (u : σ → E) (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u)

lemma constantCoeff_taylorOfPBasis (x : E) : constantCoeff (taylorOfPBasis hT E u hu x) = x := by
  have h := (hT E σ u hu).exists.choose_spec
  simp [taylorOfPBasis, h.const]

lemma taylorOfPBasis_apply_coord (s : σ) : taylorOfPBasis hT E u hu (u s) = C (u s : Q) + X s := by
  have h := (hT E σ u hu).exists.choose_spec
  simp [taylorOfPBasis, h.gen]

lemma norm_coeff_taylorOfPBasis_le (x : E) (I : σ →₀ ℕ) : ‖coeff I (taylorOfPBasis hT E u hu x)‖ ≤ ‖(x : Q)‖ := by
  have h := (hT E σ u hu).exists.choose_spec
  simpa [taylorOfPBasis] using h.le x I

lemma norm_coeff_taylorOfPBasis_sub_C_le (x : E) (I : σ →₀ ℕ) : ‖coeff I (taylorOfPBasis hT E u hu x - C (x : Q))‖ ≤ ‖(x : Q)‖ := by
  classical
  by_cases hI : I = 0
  · subst hI; simp [constantCoeff_taylorOfPBasis]
  · rw [map_sub, coeff_C, if_neg hI, sub_zero]
    exact norm_coeff_taylorOfPBasis_le hT E u hu x I

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.LastVariableCoordinates

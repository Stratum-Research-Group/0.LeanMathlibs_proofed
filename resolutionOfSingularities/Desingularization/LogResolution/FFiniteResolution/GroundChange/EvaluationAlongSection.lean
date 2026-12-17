import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.GroundChange.SeparablePairAgreement
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.OrthogonalPBasisSphericallyComplete
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AdditivePolynomials Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

private lemma sum_C_diagonal_mul_X {R : Type u} [CommRing R] {m : ℕ} (w : Fin m → R) (a : Fin m) :
    (∑ l, MvPolynomial.C (Matrix.diagonal w a l) * MvPolynomial.X l : MvPolynomial (Fin m) R) =
      MvPolynomial.C (w a) * MvPolynomial.X a := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [Matrix.diagonal_apply, Ne.symm hb]
  · simp

private lemma coeff_linearSubst_diagonal {R : Type u} [CommRing R] {m : ℕ} (w : Fin m → R) (G : MvPolynomial (Fin m) R)
    (e : Fin m →₀ ℕ) :
    MvPolynomial.coeff e (linearSubst (Matrix.diagonal w) G) = (∏ a, w a ^ e a) * MvPolynomial.coeff e G := by
  have hs : linearSubst (Matrix.diagonal w) = MvPolynomial.aeval fun a => MvPolynomial.C (w a) * MvPolynomial.X a := by
    unfold linearSubst; congr 1; funext a; exact sum_C_diagonal_mul_X w a
  rw [hs]
  induction G using MvPolynomial.induction_on' with
  | monomial u c =>
    rw [MvPolynomial.aeval_monomial]
    have : (u.prod fun i k => (MvPolynomial.C (w i) * MvPolynomial.X i) ^ k : MvPolynomial (Fin m) R) =
        MvPolynomial.monomial u (∏ a, w a ^ u a) := by
      rw [MvPolynomial.monomial_eq]
      simp only [mul_pow, Finsupp.prod_mul]
      congr 1
      rw [Finsupp.prod_fintype _ _ (by simp), map_prod]; simp [map_pow]
    rw [this, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_monomial]
    split_ifs with h1 <;> simp_all [mul_comm]
  | add a b ha hb => rw [map_add, MvPolynomial.coeff_add_apply, ha, hb, MvPolynomial.coeff_add_apply, mul_add]

private lemma linearSubst_mul {R : Type u} [CommRing R] {m : ℕ} (A B : Matrix (Fin m) (Fin m) R) (G : MvPolynomial (Fin m) R) :
    linearSubst (A * B) G = linearSubst B (linearSubst A G) := by
  show _ = ((linearSubst B).comp (linearSubst A)) G
  congr 1
  apply MvPolynomial.algHom_ext; intro a
  simp only [linearSubst, AlgHom.comp_apply, MvPolynomial.aeval_X, map_sum, map_mul, MvPolynomial.algHom_C,
    Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun c _ => ?_
  simp [map_mul, mul_assoc]

private lemma linearSubst_one {R : Type u} [CommRing R] {m : ℕ} (G : MvPolynomial (Fin m) R) : linearSubst 1 G = G := by
  show _ = AlgHom.id R _ G
  congr 1
  apply MvPolynomial.algHom_ext; intro a
  simp [linearSubst, Matrix.one_apply]

private lemma isReduction_linearSubst_diagonal {E : Type u} [NormedField E] [IsUltrametricDist E] {m : ℕ} (w : Fin m → E) (wb : Fin m → Desingularization.NonarchimedeanAnalysis.NormResidueField E)
    (hw : ∀ a, ∃ δ : NormedField.valuation.valuationSubring (K := E), (δ : E) = w a ∧
      IsLocalRing.residue _ δ = wb a)
    (G : MvPolynomial (Fin m) E) (Gb : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField E)) (h : Desingularization.NonarchimedeanAnalysis.IsReduction (G : MvPowerSeries (Fin m) E) Gb) :
    Desingularization.NonarchimedeanAnalysis.IsReduction ((linearSubst (Matrix.diagonal w) G : MvPolynomial (Fin m) E) : MvPowerSeries (Fin m) E)
      (linearSubst (Matrix.diagonal wb) Gb) := by
  intro e
  obtain ⟨A, hA1, hA2⟩ := h e
  choose δ hδ1 hδ2 using hw
  rw [MvPolynomial.coeff_coe] at hA1
  refine ⟨(∏ a, δ a ^ e a) * A, ?_, ?_⟩
  · rw [MvPolynomial.coeff_coe, coeff_linearSubst_diagonal, ← hA1]
    simp [hδ1]
  · rw [map_mul, map_prod, coeff_linearSubst_diagonal, hA2]
    simp [map_pow, hδ2]

private lemma residue_ne_zero_and_exists_inv_of_norm_eq_one {E : Type u} [NormedField E] [IsUltrametricDist E] (x : E) (xb : Desingularization.NonarchimedeanAnalysis.NormResidueField E) (hx : ‖x‖ = 1)
    (δ : NormedField.valuation.valuationSubring (K := E)) (h1 : (δ : E) = x) (h2 : IsLocalRing.residue _ δ = xb) :
    xb ≠ 0 ∧ ∃ ε : NormedField.valuation.valuationSubring (K := E), (ε : E) = x⁻¹ ∧
      IsLocalRing.residue _ ε = xb⁻¹ := by
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx
  have hmem : x⁻¹ ∈ NormedField.valuation.valuationSubring (K := E) := by
    rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply]
    rw [← NNReal.coe_le_coe]; simp [hx]
  set ε : NormedField.valuation.valuationSubring (K := E) := ⟨x⁻¹, hmem⟩
  have hεδ : ε * δ = 1 := by
    apply Subtype.ext; simp [ε, h1, hx0]
  have hr : IsLocalRing.residue _ ε * xb = 1 := by rw [← h2, ← map_mul, hεδ, map_one]
  have hxb : xb ≠ 0 := by intro h; simp [h] at hr
  exact ⟨hxb, ε, rfl, eq_inv_of_mul_eq_one_left hr⟩

theorem frameReductionDiagonalMulEq : FrameReductionDiagonalMulEq.{u} := by
  intro E _ _ m M I d db hd hdb
  have hδ : ∀ a, ∃ δ : NormedField.valuation.valuationSubring (K := E), (δ : E) = d a ∧
      IsLocalRing.residue _ δ = db a := by
    intro a
    obtain ⟨δ, h1, h2⟩ := hdb a 0
    exact ⟨δ, by simpa using h1, by simpa using h2⟩
  have hinv : ∀ a, db a ≠ 0 ∧ ∃ ε : NormedField.valuation.valuationSubring (K := E), (ε : E) = (d a)⁻¹ ∧
      IsLocalRing.residue _ ε = (db a)⁻¹ := by
    intro a
    obtain ⟨δ, h1, h2⟩ := hδ a
    exact residue_ne_zero_and_exists_inv_of_norm_eq_one (d a) (db a) (hd a) δ h1 h2
  have hd0 : ∀ a, d a ≠ 0 := fun a h => by simpa [h] using hd a
  ext Gb
  simp only [frameReduction, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨G, hG, hR⟩
    refine ⟨linearSubst (Matrix.diagonal db) Gb, ⟨linearSubst (Matrix.diagonal d) G, ?_, isReduction_linearSubst_diagonal d db hδ G Gb hR⟩, ?_⟩
    · rwa [← linearSubst_mul]
    · rw [← linearSubst_mul, Matrix.diagonal_mul_diagonal]
      have : (fun a => db a * (db a)⁻¹) = fun _ => (1 : Desingularization.NonarchimedeanAnalysis.NormResidueField E) := funext fun a => mul_inv_cancel₀ (hinv a).1
      rw [this, Matrix.diagonal_one, linearSubst_one]
  · rintro ⟨Gb', ⟨G', hG', hR'⟩, rfl⟩
    refine ⟨linearSubst (Matrix.diagonal fun a => (d a)⁻¹) G', ?_,
      isReduction_linearSubst_diagonal (fun a => (d a)⁻¹) (fun a => (db a)⁻¹) (fun a => (hinv a).2) G' Gb' hR'⟩
    rw [linearSubst_mul (Matrix.diagonal d) M, ← linearSubst_mul (Matrix.diagonal fun a => (d a)⁻¹) (Matrix.diagonal d),
      Matrix.diagonal_mul_diagonal]
    have : (fun a => (d a)⁻¹ * d a) = fun _ => (1 : E) := funext fun a => inv_mul_cancel₀ (hd0 a)
    rw [this, Matrix.diagonal_one, linearSubst_one]; exact hG'

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F]

lemma norm_eq_of_norm_sub_lt {x y : F} (h : ‖x - y‖ < ‖x‖) : ‖y‖ = ‖x‖ := by
  have : y = x + -(x - y) := by ring
  rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg]; exact h.ne'), norm_neg]
  exact max_eq_left h.le

lemma pow_orthogonal_of_norm_sub_lt (p : ℕ) [Fact p.Prime] [CharP F p] {ι : Type} [Fintype ι] [Nonempty ι] (w : ι → F) (c c0 : ι → F)
    (h0 : ∀ J, ‖w J‖ * ‖c0 J‖ ^ p ≤ ‖∑ I, w I * c0 I ^ p‖)
    (happ : ∀ I, c0 I ≠ c I → ‖c I - c0 I‖ < ‖c I‖) :
    ∀ J, ‖w J‖ * ‖c J‖ ^ p ≤ ‖∑ I, w I * c I ^ p‖ := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hn : ∀ I, ‖c0 I‖ = ‖c I‖ := by
    intro I
    by_cases h : c0 I = c I
    · rw [h]
    · exact norm_eq_of_norm_sub_lt (happ I h)
  obtain ⟨J₀, -, hJ₀⟩ := Finset.exists_max_image Finset.univ (fun I => ‖w I‖ * ‖c I‖ ^ p) Finset.univ_nonempty
  set μ := ‖w J₀‖ * ‖c J₀‖ ^ p
  intro J
  have hJ : ‖w J‖ * ‖c J‖ ^ p ≤ μ := hJ₀ J (Finset.mem_univ _)
  rcases (show 0 ≤ μ by positivity).eq_or_lt with hμ | hμ
  · exact hJ.trans (hμ ▸ norm_nonneg _)
  refine hJ.trans ?_
  have hS0 : μ ≤ ‖∑ I, w I * c0 I ^ p‖ := by have := h0 J₀; rwa [hn] at this
  have hR : ‖∑ I, w I * (c I - c0 I) ^ p‖ < μ := by
    obtain ⟨I, -, hI⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (Finset.univ_nonempty (α := ι)) (fun I => w I * (c I - c0 I) ^ p)
    refine hI.trans_lt ?_
    rw [norm_mul, norm_pow]
    by_cases h : c0 I = c I
    · rw [h, sub_self, norm_zero, zero_pow hp0, mul_zero]; exact hμ
    · rcases (norm_nonneg (w I)).eq_or_lt with hw | hw
      · rw [← hw, zero_mul]; exact hμ
      · calc ‖w I‖ * ‖c I - c0 I‖ ^ p < ‖w I‖ * ‖c I‖ ^ p :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (happ I h) (norm_nonneg _) hp0) hw
          _ ≤ μ := hJ₀ I (Finset.mem_univ _)
  have hsplit : ∑ I, w I * c0 I ^ p = ∑ I, w I * c I ^ p - ∑ I, w I * (c I - c0 I) ^ p := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [sub_pow_char]; ring
  rw [hsplit] at hS0
  by_contra hlt
  push Not at hlt
  have := IsUltrametricDist.norm_add_le_max (∑ I, w I * c I ^ p) (-∑ I, w I * (c I - c0 I) ^ p)
  rw [← sub_eq_add_neg, norm_neg] at this
  have : max ‖∑ I, w I * c I ^ p‖ ‖∑ I, w I * (c I - c0 I) ^ p‖ < μ := max_lt hlt hR
  linarith

end

variable (p : ℕ) [Fact p.Prime]

private lemma eq_zero_of_mul_norm_pow_nonpos {F : Type u} [NormedField F] {m : ℝ} (hm : 0 < m) {y : F}
    (h : m * ‖y‖ ^ p ≤ 0) : y = 0 := by
  have h3 : ‖y‖ ^ p = 0 := le_antisymm (by nlinarith [pow_nonneg (norm_nonneg y) p]) (by positivity)
  exact norm_eq_zero.mp (pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.mp h3)

theorem orthogonalPBasisOfSphericallyCompleteImmediate : OrthogonalPBasisOfSphericallyCompleteImmediate.{u} p := by
  intro MT _ _ _ _ K₂ M n t hKM hcl hpb ht0 horth himm hsph
  classical
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  haveI : NeZero p := ⟨hp0⟩
  set u : Fin n → MT := fun i => (t i : MT) with hu
  have hmon0 : ∀ I, monomial p u I ≠ 0 := fun I =>
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (ht0 i)
  have happ : ∀ x : M, ∃ y : K₂, (y : MT) ≠ x → ‖(x : MT) - y‖ < ‖(x : MT)‖ := by
    intro x
    by_cases hx : (x : MT) = 0
    · exact ⟨0, fun h => (h (by simp [hx])).elim⟩
    · obtain ⟨c, hc, hlt⟩ := himm x x.2 hx
      exact ⟨⟨c, hc⟩, fun _ => hlt⟩
  choose ψ hψ using happ
  have horthM : ∀ (c : (Fin n → Fin p) → M) (J : Fin n → Fin p),
      ‖monomial p u J‖ * ‖(c J : MT)‖ ^ p ≤ ‖∑ I, monomial p u I * (c I : MT) ^ p‖ := by
    intro c J
    exact pow_orthogonal_of_norm_sub_lt p (monomial p u) (fun I => (c I : MT)) (fun I => ((ψ (c I) : K₂) : MT))
      (fun J => horth (fun I => ψ (c I)) J) (fun I h => hψ (c I) h) J
  refine ⟨?_, horthM⟩
  let Rep : ((Fin n → Fin p) → M) → MT := fun a => ∑ I, monomial p u I * (a I : MT) ^ p
  have hRepM : ∀ a, Rep a ∈ M := fun a => sum_mem fun I _ =>
    mul_mem (prod_mem fun i _ => pow_mem (hKM (t i).2) _) (pow_mem (a I).2 _)
  have hRepsub : ∀ a b, Rep a - Rep b = ∑ I, monomial p u I * ((a I : MT) - b I) ^ p := by
    intro a b; simp only [Rep, sub_pow_char, mul_sub, Finset.sum_sub_distrib]
  have hdist : ∀ a b I, ‖monomial p u I‖ * ‖(a I : MT) - b I‖ ^ p ≤ ‖Rep a - Rep b‖ := by
    intro a b I; rw [hRepsub]; simpa using horthM (fun I => a I - b I) I
  intro f
  set x : MT := (f : MT)
  let r : ((Fin n → Fin p) → M) → (Fin n → Fin p) → ℝ := fun a I => (‖x - Rep a‖ / ‖monomial p u I‖) ^ ((p : ℝ)⁻¹)
  have hppos : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp0
  have hr : ∀ a I (y : MT), ‖y‖ ≤ r a I ↔ ‖monomial p u I‖ * ‖y‖ ^ p ≤ ‖x - Rep a‖ := by
    intro a I y
    have hmI : 0 < ‖monomial p u I‖ := norm_pos_iff.mpr (hmon0 I)
    rw [Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (by positivity) hppos, Real.rpow_natCast, le_div_iff₀ hmI,
      mul_comm]
  have hr0 : ∀ a I, 0 ≤ r a I := fun a I => by positivity
  have key : ∀ I, ∃ b : M, ∀ a, ‖monomial p u I‖ * ‖(b : MT) - a I‖ ^ p ≤ ‖x - Rep a‖ := by
    intro I
    let S : Set (M × ℝ) := Set.range fun a => (a I, r a I)
    have hpair : ∀ c ∈ S, ∀ d ∈ S, (Metric.closedBall c.1 c.2 ∩ Metric.closedBall d.1 d.2).Nonempty := by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      have hab : ‖monomial p u I‖ * ‖(a I : MT) - b I‖ ^ p ≤ max ‖x - Rep a‖ ‖x - Rep b‖ := by
        refine (hdist a b I).trans ?_
        have : Rep a - Rep b = (x - Rep b) + -(x - Rep a) := by ring
        rw [this]; refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
        rw [norm_neg, max_comm]
      rcases le_total ‖x - Rep a‖ ‖x - Rep b‖ with h | h
      · rw [max_eq_right h] at hab
        refine ⟨a I, Metric.mem_closedBall_self (hr0 a I), ?_⟩
        rw [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm]
        exact (hr b I _).mpr hab
      · rw [max_eq_left h] at hab
        refine ⟨b I, ?_, Metric.mem_closedBall_self (hr0 b I)⟩
        rw [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm, norm_sub_rev]
        exact (hr a I _).mpr hab
    obtain ⟨b, hb⟩ := hsph S ⟨_, 0, rfl⟩ hpair
    refine ⟨b, fun a => ?_⟩
    have := Set.mem_iInter₂.mp hb (a I, r a I) ⟨a, rfl⟩
    rw [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm] at this
    exact (hr a I _).mp this
  choose b hb using key
  have hmin : ∀ a, ‖x - Rep b‖ ≤ ‖x - Rep a‖ := by
    intro a
    have h1 : ‖Rep a - Rep b‖ ≤ ‖x - Rep a‖ := by
      rw [hRepsub]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun I _ => ?_
      rw [norm_mul, norm_pow, norm_sub_rev]; exact hb I a
    have : x - Rep b = (x - Rep a) + (Rep a - Rep b) := by ring
    rw [this]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl h1)
  have hxb : x = Rep b := by
    by_contra hne
    obtain ⟨c, hc, hlt⟩ := himm (x - Rep b) (sub_mem f.2 (hRepM b)) (sub_ne_zero.mpr hne)
    obtain ⟨k, hk, -⟩ := hpb ⟨c, hc⟩
    have hk' : c = ∑ I, monomial p u I * ((k I : K₂) : MT) ^ p := by
      have := congrArg Subtype.val hk; simpa [monomial, u] using this
    let a : (Fin n → Fin p) → M := fun I => b I + ⟨(k I : MT), hKM (k I).2⟩
    have hRa : Rep a = Rep b + c := by
      rw [hk']; simp only [Rep, a, Subfield.coe_add, add_pow_char, mul_add, Finset.sum_add_distrib]
    have := hmin a
    rw [hRa, show x - (Rep b + c) = (x - Rep b) - c by ring] at this
    exact lt_irrefl _ (this.trans_lt hlt)
  refine ⟨b, ?_, ?_⟩
  · apply Subtype.ext
    simp only [x] at hxb
    rw [hxb]; simp [Rep, monomial, u]
  · intro a' ha'
    have h' : x = Rep a' := by
      have := congrArg Subtype.val ha'; simpa [Rep, monomial, u, x] using this
    funext J
    have := hdist a' b J
    rw [← h', ← hxb, sub_self, norm_zero] at this
    exact Subtype.ext (sub_eq_zero.mp (eq_zero_of_mul_norm_pow_nonpos p (norm_pos_iff.mpr (hmon0 J)) this))

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] (π : Multiplicative ℝ →* Fˣ)

def sectionValue (γ : ℝ) : F := ((π (Multiplicative.ofAdd γ) : Fˣ) : F)

lemma sectionValue_add (a b : ℝ) : sectionValue π (a + b) = sectionValue π a * sectionValue π b := by simp [sectionValue, ofAdd_add]
lemma sectionValue_zero : sectionValue π 0 = 1 := by simp [sectionValue]
lemma sectionValue_ne_zero (a : ℝ) : sectionValue π a ≠ 0 := Units.ne_zero _
lemma sectionValue_natCast_mul (k : ℕ) (a : ℝ) : sectionValue π ((k : ℝ) * a) = sectionValue π a ^ k := by
  rw [← nsmul_eq_mul, sectionValue, ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val]; rfl
lemma sectionValue_neg (a : ℝ) : sectionValue π (-a) = (sectionValue π a)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← sectionValue_add, neg_add_cancel, sectionValue_zero]
lemma sectionValue_sum {ι : Type} (s : Finset ι) (f : ι → ℝ) : sectionValue π (∑ i ∈ s, f i) = ∏ i ∈ s, sectionValue π (f i) := by
  simp only [sectionValue, ofAdd_sum, map_prod, Units.coe_prod]

variable (L : Subfield F)

noncomputable def evalAlongSection : (ℝ →₀ L) →+ F := Finsupp.liftAddHom fun a => (AddMonoidHom.mulRight (sectionValue π a)).comp L.subtype.toAddMonoidHom

lemma evalAlongSection_apply (g : ℝ →₀ L) : evalAlongSection π L g = g.sum fun a b => (b : F) * sectionValue π a := by
  rw [evalAlongSection, Finsupp.liftAddHom_apply]; rfl

lemma evalAlongSection_eq_sum_support (g : ℝ →₀ L) : evalAlongSection π L g = ∑ a ∈ g.support, (g a : F) * sectionValue π a := by
  rw [evalAlongSection_apply]; rfl

lemma norm_coeff_mul_exp_le_norm_evalAlongSection (hG : IsGaussSection L π) (g : ℝ →₀ L) (γ : ℝ) : ‖(g γ : F)‖ * Real.exp γ ≤ ‖evalAlongSection π L g‖ := by
  by_cases hγ : γ ∈ g.support
  · classical
    set s := g.support
    let e := s.equivFin
    have hinj : Function.Injective fun i : Fin s.card => ((e.symm i : s) : ℝ) :=
      fun i j h => e.symm.injective (Subtype.ext h)
    have := hG s.card (fun i => g (e.symm i)) (fun i => (e.symm i : ℝ)) hinj
    have hsum : ∑ i : Fin s.card, ((g (e.symm i) : L) : F) * ((π (Multiplicative.ofAdd ((e.symm i : s) : ℝ)) : Fˣ) : F)
        = evalAlongSection π L g := by
      rw [evalAlongSection_eq_sum_support, ← Finset.sum_coe_sort s]
      exact e.symm.sum_comp (fun x : s => ((g x : L) : F) * sectionValue π x)
    rw [hsum] at this
    rw [this]
    have hb : BddAbove (Set.range fun i : Fin s.card => ‖((g (e.symm i) : L) : F)‖ * Real.exp ((e.symm i : s) : ℝ)) :=
      (Set.finite_range _).bddAbove
    refine le_trans ?_ (le_ciSup hb (e ⟨γ, hγ⟩))
    simp
  · rw [Finsupp.notMem_support_iff.mp hγ]; simp

lemma exists_norm_evalAlongSection_le (hπ : ∀ a, ‖((π a : Fˣ) : F)‖ = Real.exp (Multiplicative.toAdd a)) (g : ℝ →₀ L) :
    ∃ γ, ‖evalAlongSection π L g‖ ≤ ‖(g γ : F)‖ * Real.exp γ := by
  obtain ⟨γ, -, h⟩ := IsUltrametricDist.exists_norm_finsetSum_le g.support (fun a => (g a : F) * sectionValue π a)
  refine ⟨γ, ?_⟩
  rw [evalAlongSection_eq_sum_support]; refine h.trans_eq ?_
  rw [norm_mul]; simp [sectionValue, hπ]

lemma exists_evalAlongSection_eq_of_mem_closure (x : F) (hx : x ∈ Subring.closure ((L : Set F) ∪ Set.range fun a => ((π a : Fˣ) : F))) :
    ∃ g : ℝ →₀ L, x = evalAlongSection π L g := by
  let φ := AddMonoidAlgebra.lift L F ℝ ((Units.coeHom F).comp π)
  have hle : Subring.closure ((L : Set F) ∪ Set.range fun a => ((π a : Fˣ) : F)) ≤ φ.range.toSubring := by
    rw [Subring.closure_le]
    rintro y (hy | ⟨a, rfl⟩)
    · refine ⟨algebraMap L _ ⟨y, hy⟩, ?_⟩
      show φ (algebraMap L _ ⟨y, hy⟩) = y
      rw [AlgHom.commutes]; rfl
    · refine ⟨AddMonoidAlgebra.single (Multiplicative.toAdd a) 1, ?_⟩
      show φ (AddMonoidAlgebra.single (Multiplicative.toAdd a) 1) = _
      rw [AddMonoidAlgebra.lift_single]; simp
  obtain ⟨y, rfl⟩ := hle hx
  refine ⟨y.coeff, ?_⟩
  show φ y = _
  rw [AddMonoidAlgebra.lift_apply, evalAlongSection_apply]; rfl

lemma exists_eq_evalAlongSection_div_of_mem_sup (x : F) (hx : x ∈ L ⊔ Subfield.closure (Set.range fun a => ((π a : Fˣ) : F))) :
    ∃ g h : ℝ →₀ L, x = evalAlongSection π L g / evalAlongSection π L h := by
  have hle : L ⊔ Subfield.closure (Set.range fun a => ((π a : Fˣ) : F)) ≤
      Subfield.closure ((L : Set F) ∪ Set.range fun a => ((π a : Fˣ) : F)) :=
    sup_le (fun y hy => Subfield.subset_closure (Or.inl hy))
      (Subfield.closure_mono Set.subset_union_right)
  obtain ⟨y, hy, w, hw, rfl⟩ := Subfield.mem_closure_iff.mp (hle hx)
  obtain ⟨g, rfl⟩ := exists_evalAlongSection_eq_of_mem_closure π L y hy
  obtain ⟨h, rfl⟩ := exists_evalAlongSection_eq_of_mem_closure π L w hw
  exact ⟨g, h, rfl⟩

end

lemma norm_div_sub_div_lt_of_norm_sub_lt {F : Type u} [NormedField F] [IsUltrametricDist F] {a b a' b' : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (ha' : ‖a - a'‖ < ‖a‖) (hb' : ‖b - b'‖ < ‖b‖) : ‖a / b - a' / b'‖ < ‖a / b‖ := by
  have hnb : ‖b'‖ = ‖b‖ := norm_eq_of_norm_sub_lt hb'
  have hb'0 : b' ≠ 0 := by intro h; rw [h, norm_zero] at hnb; exact hb (norm_eq_zero.mp hnb.symm)
  have hpa : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hpb : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have heq : a / b - a' / b' = (a * (b' - b) + (a - a') * b) / (b * b') := by field_simp; ring
  have hnum : ‖a * (b' - b) + (a - a') * b‖ < ‖a‖ * ‖b‖ := by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul, norm_sub_rev]; exact mul_lt_mul_of_pos_left hb' hpa
    · rw [norm_mul]; exact mul_lt_mul_of_pos_right ha' hpb
  rw [heq, norm_div, norm_div, norm_mul, hnb, div_lt_div_iff₀ (by positivity) hpb]
  calc ‖a * (b' - b) + (a - a') * b‖ * ‖b‖ < ‖a‖ * ‖b‖ * ‖b‖ := mul_lt_mul_of_pos_right hnum hpb
    _ = ‖a‖ * (‖b‖ * ‖b‖) := by ring

theorem immediateSectionClosureCompositum : ImmediateSectionClosureCompositum.{u} := by
  intro MT _ _ K₂ M π hKM himm hπ hG x hx hx0
  classical
  set CK : Subfield MT := K₂ ⊔ Subfield.closure (Set.range fun a => ((π a : MTˣ) : MT))
  have happ : ∀ y : M, ∃ c : K₂, (c : MT) ≠ y → ‖(y : MT) - c‖ < ‖(y : MT)‖ := by
    intro y
    by_cases hy : (y : MT) = 0
    · exact ⟨0, fun h => (h (by simp [hy])).elim⟩
    · obtain ⟨c, hc, hlt⟩ := himm y y.2 hy
      exact ⟨⟨c, hc⟩, fun _ => hlt⟩
  choose ψ hψ using happ
  have hev : ∀ f : ℝ →₀ M, evalAlongSection π M f ≠ 0 → ∃ r ∈ CK, ‖evalAlongSection π M f - r‖ < ‖evalAlongSection π M f‖ := by
    intro f hf
    refine ⟨∑ γ ∈ f.support, ((ψ (f γ) : K₂) : MT) * sectionValue π γ, ?_, ?_⟩
    · refine sum_mem fun γ _ => mul_mem ((le_sup_left : K₂ ≤ CK) (ψ (f γ)).2) ((le_sup_right : _ ≤ CK) ?_)
      exact Subfield.subset_closure ⟨_, rfl⟩
    have hne : f.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro h; apply hf; rw [evalAlongSection_eq_sum_support, h, Finset.sum_empty]
    rw [evalAlongSection_eq_sum_support, ← Finset.sum_sub_distrib]
    obtain ⟨γ, hγ, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
      (fun γ => ((f γ : M) : MT) * sectionValue π γ - ((ψ (f γ) : K₂) : MT) * sectionValue π γ)
    refine hle.trans_lt ?_
    rw [← sub_mul, norm_mul]
    have hP : ‖sectionValue π γ‖ = Real.exp γ := by simp [sectionValue, hπ]
    rw [hP]
    by_cases h : ((ψ (f γ) : K₂) : MT) = f γ
    · rw [h, sub_self, norm_zero, zero_mul, ← evalAlongSection_eq_sum_support]; exact norm_pos_iff.mpr hf
    · refine (mul_lt_mul_of_pos_right (hψ (f γ) h) (Real.exp_pos γ)).trans_le ?_
      rw [← evalAlongSection_eq_sum_support]; exact norm_coeff_mul_exp_le_norm_evalAlongSection π M hG f γ
  obtain ⟨w, hw, hxw⟩ := Metric.mem_closure_iff.mp hx ‖x‖ (norm_pos_iff.mpr hx0)
  rw [dist_eq_norm] at hxw
  have hnw : ‖w‖ = ‖x‖ := norm_eq_of_norm_sub_lt hxw
  have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hnw; exact hx0 (norm_eq_zero.mp hnw.symm)
  obtain ⟨f, g, rfl⟩ := exists_eq_evalAlongSection_div_of_mem_sup π M w hw
  have hf0 : evalAlongSection π M f ≠ 0 := by intro h; apply hw0; rw [h, zero_div]
  have hg0 : evalAlongSection π M g ≠ 0 := by intro h; apply hw0; rw [h, div_zero]
  obtain ⟨r, hr, hrl⟩ := hev f hf0
  obtain ⟨s, hs, hsl⟩ := hev g hg0
  refine ⟨r / s, subset_closure (div_mem hr hs), ?_⟩
  have h2 := norm_div_sub_div_lt_of_norm_sub_lt hf0 hg0 hrl hsl
  have : x - r / s = (x - evalAlongSection π M f / evalAlongSection π M g) + (evalAlongSection π M f / evalAlongSection π M g - r / s) := by ring
  rw [this]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hxw ?_)
  rw [← hnw]; exact h2

section
variable {F : Type u} [Field F] [NeZero p] {n : ℕ}

lemma monomial_update (z : Fin n → F) (I : Fin n → Fin p) (i : Fin n) (v : Fin p) :
    monomial p z (Function.update I i v) = z i ^ (v : ℕ) * ∏ j ∈ Finset.univ \ {i}, z j ^ (I j : ℕ) := by
  classical
  unfold monomial
  have : (fun j => z j ^ ((Function.update I i v j : Fin p) : ℕ)) =
      Function.update (fun j => z j ^ (I j : ℕ)) i (z i ^ (v : ℕ)) := by
    funext j; by_cases h : j = i
    · subst h; simp
    · simp [Function.update_apply, h]
  rw [this, Finset.prod_update_of_mem (Finset.mem_univ _)]

lemma monomial_mul_eq_monomial_update_mul_pow (hp2 : 2 ≤ p) (z : Fin n → F) (I : Fin n → Fin p) (i : Fin n) :
    monomial p z I * z i = monomial p z (Function.update I i (I i + 1)) *
      (if (I i : ℕ) + 1 = p then z i else 1) ^ p := by
  classical
  have h0 := monomial_update p z I i (I i)
  rw [Function.update_eq_self] at h0
  rw [h0, monomial_update]
  have hv : ((I i + 1 : Fin p) : ℕ) = ((I i : ℕ) + 1) % p := by
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < p)]
  rw [hv]
  have hlt := (I i).isLt
  by_cases h : (I i : ℕ) + 1 = p
  · rw [if_pos h, h, Nat.mod_self, pow_zero, one_mul]
    obtain ⟨k, hk⟩ : ∃ k, (I i : ℕ) = k := ⟨_, rfl⟩
    rw [hk] at h ⊢
    have hz : z i ^ p = z i ^ k * z i := by rw [← h, pow_succ]
    rw [hz]; ring
  · rw [if_neg h, one_pow, mul_one, Nat.mod_eq_of_lt (by omega), pow_succ]; ring

def updateAddOneEquiv (i : Fin n) : (Fin n → Fin p) ≃ (Fin n → Fin p) where
  toFun I := Function.update I i (I i + 1)
  invFun I := Function.update I i (I i - 1)
  left_inv I := by
    classical
    funext j; by_cases h : j = i
    · subst h; simp
    · simp [Function.update_apply, h]
  right_inv I := by
    classical
    funext j; by_cases h : j = i
    · subst h; simp
    · simp [Function.update_apply, h]

end

section
variable {NT : Type u} [NormedField NT] [IsUltrametricDist NT] [CharP NT p] (π : Multiplicative ℝ →* NTˣ)
  {N : Subfield NT} {n : ℕ} (t : Fin n → N)

noncomputable def logNormGenerator (a : Fin n) : ℝ := Real.log ‖(t a : NT)‖
noncomputable def logNormMonomial (I : Fin n → Fin p) : ℝ := ∑ a, ((I a : ℕ) : ℝ) * logNormGenerator t a
noncomputable def normalizedCoord : Fin n → NT := fun a => (t a : NT) / sectionValue π (logNormGenerator t a)

lemma norm_sectionValue (hπ : ∀ a, ‖((π a : NTˣ) : NT)‖ = Real.exp (Multiplicative.toAdd a)) (γ : ℝ) :
    ‖sectionValue π γ‖ = Real.exp γ := by simp [sectionValue, hπ]

lemma monomial_normalizedCoord (I : Fin n → Fin p) : monomial p (normalizedCoord π t) I = monomial p (fun a => (t a : NT)) I * sectionValue π (-logNormMonomial p t I) := by
  unfold monomial normalizedCoord
  simp only [div_pow, Finset.prod_div_distrib]
  rw [div_eq_mul_inv, sectionValue_neg, logNormMonomial, sectionValue_sum]
  congr 2
  exact Finset.prod_congr rfl fun a _ => (sectionValue_natCast_mul π _ _).symm

lemma norm_monomial_eq_exp_logNormMonomial (ht0 : ∀ a, (t a : NT) ≠ 0) (I : Fin n → Fin p) :
    ‖monomial p (fun a => (t a : NT)) I‖ = Real.exp (logNormMonomial p t I) := by
  unfold monomial
  rw [norm_prod, logNormMonomial, Real.exp_sum]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [norm_pow, Real.exp_nat_mul, logNormGenerator, Real.exp_log (norm_pos_iff.mpr (ht0 a))]

lemma norm_monomial_normalizedCoord (hπ : ∀ a, ‖((π a : NTˣ) : NT)‖ = Real.exp (Multiplicative.toAdd a)) (ht0 : ∀ a, (t a : NT) ≠ 0)
    (I : Fin n → Fin p) : ‖monomial p (normalizedCoord π t) I‖ = 1 := by
  rw [monomial_normalizedCoord, norm_mul, norm_monomial_eq_exp_logNormMonomial p t ht0, norm_sectionValue π hπ, ← Real.exp_add, add_neg_cancel, Real.exp_zero]

lemma norm_normalizedCoord (hπ : ∀ a, ‖((π a : NTˣ) : NT)‖ = Real.exp (Multiplicative.toAdd a)) (ht0 : ∀ a, (t a : NT) ≠ 0)
    (a : Fin n) : ‖normalizedCoord π t a‖ = 1 := by
  rw [normalizedCoord, norm_div, norm_sectionValue π hπ, logNormGenerator, Real.exp_log (norm_pos_iff.mpr (ht0 a)), div_self (norm_pos_iff.mpr (ht0 a)).ne']

lemma pow_orthogonal_normalizedCoord_evalAlongSection (hπ : ∀ a, ‖((π a : NTˣ) : NT)‖ = Real.exp (Multiplicative.toAdd a)) (ht0 : ∀ a, (t a : NT) ≠ 0)
    (horth : ∀ (c : (Fin n → Fin p) → N) (J : Fin n → Fin p),
      ‖monomial p (fun i => (t i : NT)) J‖ * ‖(c J : NT)‖ ^ p ≤ ‖∑ I, monomial p (fun i => (t i : NT)) I * (c I : NT) ^ p‖)
    (hG : IsGaussSection N π) (f : (Fin n → Fin p) → (ℝ →₀ N)) (J : Fin n → Fin p) :
    ‖evalAlongSection π N (f J)‖ ^ p ≤ ‖∑ I, monomial p (normalizedCoord π t) I * evalAlongSection π N (f I) ^ p‖ := by
  classical
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp0
  let mt : (Fin n → Fin p) → N := fun I => ∏ a, t a ^ (I a : ℕ)
  have hmt : ∀ I, ((mt I : N) : NT) = monomial p (fun a => (t a : NT)) I := by intro I; simp [mt, monomial]
  let g : (Fin n → Fin p) → ℝ → ℝ := fun I γ => (p : ℝ) * γ - logNormMonomial p t I
  have hginj : ∀ I, Function.Injective (g I) := by
    intro I a b h
    simp only [g, sub_left_inj] at h
    exact mul_left_cancel₀ hpR h
  let Fs : ℝ →₀ N := ∑ I, Finsupp.mapDomain (g I)
    (Finsupp.mapRange (fun c : N => mt I * c ^ p) (by simp [zero_pow hp0]) (f I))
  have hclaim1 : evalAlongSection π N Fs = ∑ I, monomial p (normalizedCoord π t) I * evalAlongSection π N (f I) ^ p := by
    simp only [Fs, map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [evalAlongSection_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; push_cast; rw [add_mul]),
      Finsupp.sum_mapRange_index (by simp), evalAlongSection_apply]
    unfold Finsupp.sum
    rw [sum_pow_char, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    dsimp only
    rw [Subfield.coe_mul, hmt]; push_cast
    simp only [g, mul_pow, sub_eq_add_neg, sectionValue_add, monomial_normalizedCoord]
    rw [← sectionValue_natCast_mul]; ring
  have hclaim2 : ∀ δ, ((Fs δ : N) : NT) =
      ∑ I, monomial p (fun a => (t a : NT)) I * ((f I ((δ + logNormMonomial p t I) / p) : N) : NT) ^ p := by
    intro δ
    simp only [Fs, Finsupp.finsetSum_apply]
    push_cast
    refine Finset.sum_congr rfl fun I _ => ?_
    have h1 := Finsupp.mapDomain_apply_of_injective (hginj I)
      (Finsupp.mapRange (fun c : N => mt I * c ^ p) (by simp [zero_pow hp0]) (f I)) ((δ + logNormMonomial p t I) / p)
    have h2 : g I ((δ + logNormMonomial p t I) / p) = δ := by simp only [g]; field_simp; ring
    rw [h2, Finsupp.mapRange_apply] at h1
    rw [h1]; push_cast; rw [hmt]
  obtain ⟨γ, hγ⟩ := exists_norm_evalAlongSection_le π N hπ (f J)
  set δ := (p : ℝ) * γ - logNormMonomial p t J with hδ
  have hγJ : (δ + logNormMonomial p t J) / p = γ := by rw [hδ]; field_simp; ring
  have h1 := horth (fun I => f I ((δ + logNormMonomial p t I) / p)) J
  rw [← hclaim2 δ, hγJ] at h1
  have h2 := norm_coeff_mul_exp_le_norm_evalAlongSection π N hG Fs δ
  rw [hclaim1] at h2
  calc ‖evalAlongSection π N (f J)‖ ^ p ≤ (‖((f J γ : N) : NT)‖ * Real.exp γ) ^ p :=
        pow_le_pow_left₀ (norm_nonneg _) hγ p
    _ = ‖monomial p (fun a => (t a : NT)) J‖ * ‖((f J γ : N) : NT)‖ ^ p * Real.exp δ := by
        rw [norm_monomial_eq_exp_logNormMonomial p t ht0, mul_pow, ← Real.exp_nat_mul, hδ]
        rw [show ((p : ℕ) : ℝ) * γ = logNormMonomial p t J + ((p : ℝ) * γ - logNormMonomial p t J) by ring, Real.exp_add]; ring
    _ ≤ ‖((Fs δ : N) : NT)‖ * Real.exp δ := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ ≤ _ := h2

end

lemma evalAlongSection_mem_closure {F : Type u} [NormedField F] [IsUltrametricDist F] (π : Multiplicative ℝ →* Fˣ) (L : Subfield F)
    (g : ℝ →₀ L) : evalAlongSection π L g ∈ Subring.closure ((L : Set F) ∪ Set.range fun a => ((π a : Fˣ) : F)) := by
  rw [evalAlongSection_eq_sum_support]
  exact sum_mem fun a _ => mul_mem (Subring.subset_closure (Or.inl (g a).2))
    (Subring.subset_closure (Or.inr ⟨Multiplicative.ofAdd a, rfl⟩))

lemma evalAlongSection_single_zero_one {F : Type u} [NormedField F] [IsUltrametricDist F] (π : Multiplicative ℝ →* Fˣ)
    (L : Subfield F) : evalAlongSection π L (Finsupp.single 0 1) = 1 := by
  rw [evalAlongSection_apply, Finsupp.sum_single_index (by simp), sectionValue_zero]; simp

section
variable {NT : Type u} [NormedField NT] [IsUltrametricDist NT] [CharP NT p] (π : Multiplicative ℝ →* NTˣ)
  {N : Subfield NT} {n : ℕ} (t : Fin n → N)

lemma pow_orthogonal_normalizedCoord_of_mem_sup_closure (hπ : ∀ a, ‖((π a : NTˣ) : NT)‖ = Real.exp (Multiplicative.toAdd a)) (ht0 : ∀ a, (t a : NT) ≠ 0)
    (horth : ∀ (c : (Fin n → Fin p) → N) (J : Fin n → Fin p),
      ‖monomial p (fun i => (t i : NT)) J‖ * ‖(c J : NT)‖ ^ p ≤ ‖∑ I, monomial p (fun i => (t i : NT)) I * (c I : NT) ^ p‖)
    (hG : IsGaussSection N π) (a : (Fin n → Fin p) → NT)
    (ha : ∀ I, a I ∈ N ⊔ Subfield.closure (Set.range fun a => ((π a : NTˣ) : NT))) (J : Fin n → Fin p) :
    ‖a J‖ ^ p ≤ ‖∑ I, monomial p (normalizedCoord π t) I * a I ^ p‖ := by
  classical
  choose g h hgh using fun I => exists_eq_evalAlongSection_div_of_mem_sup π N (a I) (ha I)
  let g' : (Fin n → Fin p) → ℝ →₀ N := fun I => if evalAlongSection π N (h I) = 0 then 0 else g I
  let h' : (Fin n → Fin p) → ℝ →₀ N := fun I => if evalAlongSection π N (h I) = 0 then Finsupp.single 0 1 else h I
  have hh'0 : ∀ I, evalAlongSection π N (h' I) ≠ 0 := by
    intro I; by_cases hc : evalAlongSection π N (h I) = 0
    · simp only [h', if_pos hc, evalAlongSection_single_zero_one]; exact one_ne_zero
    · simp only [h', if_neg hc]; exact hc
  have hagh' : ∀ I, a I = evalAlongSection π N (g' I) / evalAlongSection π N (h' I) := by
    intro I; by_cases hc : evalAlongSection π N (h I) = 0
    · simp only [g', h', if_pos hc, map_zero, zero_div]; rw [hgh I, hc, div_zero]
    · simp only [g', h', if_neg hc]; exact hgh I
  set s := ∏ I, evalAlongSection π N (h' I) with hs
  have hs0 : s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun I _ => hh'0 I
  have hb : ∀ I, s * a I ∈ Subring.closure ((N : Set NT) ∪ Set.range fun a => ((π a : NTˣ) : NT)) := by
    intro I
    rw [hagh' I, hs, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ I)]
    have : evalAlongSection π N (h' I) * (∏ K ∈ Finset.univ.erase I, evalAlongSection π N (h' K)) * (evalAlongSection π N (g' I) / evalAlongSection π N (h' I)) =
        evalAlongSection π N (g' I) * ∏ K ∈ Finset.univ.erase I, evalAlongSection π N (h' K) := by
      field_simp [hh'0 I]
    rw [this]
    exact mul_mem (evalAlongSection_mem_closure π N _) (prod_mem fun K _ => evalAlongSection_mem_closure π N _)
  choose G hG' using fun I => exists_evalAlongSection_eq_of_mem_closure π N _ (hb I)
  have key := pow_orthogonal_normalizedCoord_evalAlongSection p π t hπ ht0 horth hG G J
  simp only [← hG'] at key
  have heq : ∑ I, monomial p (normalizedCoord π t) I * (s * a I) ^ p = s ^ p * ∑ I, monomial p (normalizedCoord π t) I * a I ^ p := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun I _ => by ring
  rw [heq, norm_mul, norm_mul, mul_pow, norm_pow] at key
  exact le_of_mul_le_mul_left key (pow_pos (norm_pos_iff.mpr hs0) p)

end

theorem normalizedPBasisOrthonormalInSectionClosure : NormalizedPBasisOrthonormalInSectionClosure.{u} p := by
  intro NT _ _ _ _ N π n t hcl hpb ht0 horth hπ hG hdense
  classical
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp0
  haveI : NeZero p := ⟨hp0⟩
  show Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (normalizedCoord π t)
  set z := normalizedCoord π t with hz
  set C : Subfield NT := N ⊔ Subfield.closure (Set.range fun a => ((π a : NTˣ) : NT)) with hC
  have hnegp : ∀ x : NT, (-x) ^ p = -(x ^ p) := fun x => by
    have := sub_pow_char (0 : NT) x; simpa [zero_pow hp0] using this
  have horthAll : ∀ (a : (Fin n → Fin p) → NT) J, ‖a J‖ ^ p ≤ ‖∑ I, monomial p z I * a I ^ p‖ := by
    intro a J
    have happ : ∀ I, ∃ c ∈ C, c ≠ a I → ‖a I - c‖ < ‖a I‖ := by
      intro I
      by_cases h0 : a I = 0
      · exact ⟨0, zero_mem _, fun h => (h h0.symm).elim⟩
      · obtain ⟨w, hw, hlt⟩ := hdense (a I) ‖a I‖ (norm_pos_iff.mpr h0)
        exact ⟨w, hw, fun _ => hlt⟩
    choose c0 hc0C hc0 using happ
    have := pow_orthogonal_of_norm_sub_lt p (monomial p z) a c0
      (fun J => by rw [norm_monomial_normalizedCoord p π t hπ ht0, one_mul]; exact pow_orthogonal_normalizedCoord_of_mem_sup_closure p π t hπ ht0 horth hG c0 hc0C J) hc0 J
    rwa [norm_monomial_normalizedCoord p π t hπ ht0, one_mul] at this
  let V : Set NT := {x | ∃ a : (Fin n → Fin p) → NT, x = ∑ I, monomial p z I * a I ^ p}
  have hmon0 : monomial p z 0 = 1 := by simp [monomial]
  have hVpow : ∀ c : NT, c ^ p ∈ V := fun c => ⟨fun I => if I = 0 then c else 0, by
      rw [Finset.sum_eq_single 0 (fun I _ hI => by simp [hI, zero_pow hp0]) (by simp)]; simp [hmon0]⟩
  have hV0 : (0 : NT) ∈ V := by simpa [zero_pow hp0] using hVpow 0
  have hVone : (1 : NT) ∈ V := by simpa using hVpow 1
  have hVadd : ∀ x ∈ V, ∀ y ∈ V, x + y ∈ V := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact ⟨a + b, by simp only [Pi.add_apply, add_pow_char, mul_add, Finset.sum_add_distrib]⟩
  have hVneg : ∀ x ∈ V, -x ∈ V := by
    rintro _ ⟨a, rfl⟩
    exact ⟨-a, by simp only [Pi.neg_apply, hnegp, mul_neg, Finset.sum_neg_distrib]⟩
  have hVsmul : ∀ c, ∀ x ∈ V, c ^ p * x ∈ V := by
    rintro c _ ⟨a, rfl⟩
    exact ⟨fun I => c * a I, by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun I _ => by ring⟩
  have hVz : ∀ i, ∀ x ∈ V, x * z i ∈ V := by
    rintro i _ ⟨a, rfl⟩
    let σ := updateAddOneEquiv p (n := n) i
    let ε : (Fin n → Fin p) → NT := fun I => if (I i : ℕ) + 1 = p then z i else 1
    refine ⟨fun J => ε (σ.symm J) * a (σ.symm J), ?_⟩
    rw [Finset.sum_mul, ← σ.sum_comp (fun J => monomial p z J * (ε (σ.symm J) * a (σ.symm J)) ^ p)]
    refine Finset.sum_congr rfl fun I _ => ?_
    simp only [Equiv.symm_apply_apply]
    rw [mul_right_comm, monomial_mul_eq_monomial_update_mul_pow p hp2 z I i]
    simp only [σ, ε, updateAddOneEquiv, Equiv.coe_fn_mk]
    rw [mul_pow]; ring
  let V' : Subsemiring NT :=
    { carrier := {y | ∀ x ∈ V, x * y ∈ V}
      mul_mem' := fun {a b} ha hb x hx => by rw [← mul_assoc]; exact hb _ (ha x hx)
      one_mem' := fun x hx => by rwa [mul_one]
      add_mem' := fun {a b} ha hb x hx => by rw [mul_add]; exact hVadd _ (ha x hx) _ (hb x hx)
      zero_mem' := fun x _ => by rw [mul_zero]; exact hV0 }
  have hVV' : ∀ y ∈ V, y ∈ V' := by
    rintro _ ⟨b, rfl⟩
    refine sum_mem fun I _ => mul_mem (prod_mem fun i _ => pow_mem (show z i ∈ V' from fun x hx => hVz i x hx) _) ?_
    exact fun x hx => by rw [mul_comm]; exact hVsmul _ x hx
  have hVmul : ∀ x ∈ V, ∀ y ∈ V, x * y ∈ V := fun x hx y hy => hVV' y hy x hx
  have hVinv : ∀ x ∈ V, x⁻¹ ∈ V := by
    intro x hx
    by_cases h0 : x = 0
    · rw [h0, inv_zero]; exact hV0
    have hpow : ∀ k : ℕ, x ^ k ∈ V := fun k => by
      induction k with
      | zero => simpa using hVone
      | succ k ih => rw [pow_succ]; exact hVmul _ ih _ hx
    have hp1 : x ^ p = x ^ (p - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
    have : x⁻¹ = x ^ (p - 1) * x⁻¹ ^ p := by
      rw [inv_pow, hp1]; field_simp
    rw [this]; exact hVmul _ (hpow _) _ (hVpow _)
  let SV : Subfield NT :=
    { carrier := V
      mul_mem' := fun {a b} ha hb => hVmul a ha b hb
      one_mem' := hVone
      add_mem' := fun {a b} ha hb => hVadd a ha b hb
      zero_mem' := hV0
      neg_mem' := fun {x} hx => hVneg x hx
      inv_mem' := fun x hx => hVinv x hx }
  have hNV : N ≤ SV := by
    intro y hy
    obtain ⟨a, ha, -⟩ := hpb ⟨y, hy⟩
    have hy' : y = ∑ I, monomial p (fun i => (t i : NT)) I * ((a I : N) : NT) ^ p := by
      have := congrArg Subtype.val ha; simpa [monomial] using this
    refine ⟨fun I => sectionValue π (logNormMonomial p t I / p) * (a I : NT), ?_⟩
    rw [hy']; refine Finset.sum_congr rfl fun I _ => ?_
    rw [mul_pow, ← sectionValue_natCast_mul, mul_div_cancel₀ _ hpR, hz, monomial_normalizedCoord, sectionValue_neg]
    field_simp [sectionValue_ne_zero]
  have hPV : Set.range (fun a => ((π a : NTˣ) : NT)) ⊆ SV := by
    rintro _ ⟨a, rfl⟩
    show ((π a : NTˣ) : NT) ∈ V
    have : ((π a : NTˣ) : NT) = sectionValue π (Multiplicative.toAdd a) := rfl
    rw [this, show Multiplicative.toAdd a = (p : ℝ) * (Multiplicative.toAdd a / p) by field_simp, sectionValue_natCast_mul]
    exact hVpow _
  have hCV : C ≤ SV := sup_le hNV (Subfield.closure_le.mpr hPV)
  have hall : ∀ x : NT, x ∈ V := by
    intro x
    have happr : ∀ k : ℕ, ∃ w ∈ V, ‖x - w‖ < (1 / ((k : ℝ) + 1)) ^ p := by
      intro k
      obtain ⟨w, hw, hlt⟩ := hdense x ((1 / ((k : ℝ) + 1)) ^ p) (by positivity)
      exact ⟨w, hCV hw, hlt⟩
    choose w hwV hwx using happr
    choose a ha using hwV
    have hcoef : ∀ k l I, ‖a k I - a l I‖ ^ p ≤ ‖w k - w l‖ := by
      intro k l I
      have := horthAll (fun I => a k I - a l I) I
      rwa [show ∑ J, monomial p z J * (a k J - a l J) ^ p = w k - w l by
        rw [ha k, ha l, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun J _ => by rw [sub_pow_char]; ring] at this
    have hmono : ∀ k l : ℕ, l ≤ k → (1 / ((k : ℝ) + 1)) ^ p ≤ (1 / ((l : ℝ) + 1)) ^ p := by
      intro k l hkl
      apply pow_le_pow_left₀ (by positivity)
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.add_le_add_right hkl 1
    have hwkl : ∀ k l : ℕ, l ≤ k → ‖w k - w l‖ < (1 / ((l : ℝ) + 1)) ^ p := by
      intro k l hkl
      have : w k - w l = (x - w l) + -(x - w k) := by ring
      rw [this]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hwx l) ?_)
      rw [norm_neg]; exact (hwx k).trans_le (hmono k l hkl)
    have hcauchy : ∀ I, CauchySeq (fun k => a k I) := by
      intro I
      refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
      obtain ⟨N0, hN0⟩ := exists_nat_one_div_lt hε
      refine ⟨N0, fun k hk => ?_⟩
      rw [dist_eq_norm]
      have := (hcoef k N0 I).trans_lt (hwkl k N0 hk)
      exact (lt_of_pow_lt_pow_left₀ p (by positivity) this).trans hN0
    choose b hb using fun I => cauchySeq_tendsto_of_complete (hcauchy I)
    have h1 : Tendsto w atTop (𝓝 (∑ I, monomial p z I * b I ^ p)) := by
      have : w = fun k => ∑ I, monomial p z I * a k I ^ p := funext ha
      rw [this]
      exact tendsto_finsetSum _ fun I _ => ((hb I).pow p).const_mul _
    have h2 : Tendsto w atTop (𝓝 x) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
      rw [norm_sub_rev]
      refine (hwx k).le.trans ?_
      exact pow_le_of_le_one (by positivity) (by rw [div_le_one (by positivity)]; linarith [(k.cast_nonneg : (0:ℝ) ≤ k)]) hp0
    exact ⟨b, tendsto_nhds_unique h2 h1⟩
  exact ⟨hall, fun a J => ⟨horthAll a J, fun m => (norm_normalizedCoord π t hπ ht0 m).le⟩⟩

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.OrthogonalPBasisSphericallyComplete

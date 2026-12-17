import Desingularization.WeakFactorization.QuotientsAsBlowups.QuotientInBlowupChart
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.QuotientsAsBlowups
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism

universe u

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem isUnitIn_of_dominates {S R : Subalgebra k L} (h : _root_.Desingularization.LogRegularModels.Dominates S R) {x : L} (hx : x ∈ R) (hu : _root_.Desingularization.LogRegularModels.IsUnitIn S x) : _root_.Desingularization.LogRegularModels.IsUnitIn R x := by
  by_contra hn
  have hmem : x ∈ _root_.Desingularization.LogRegularModels.nonUnits R := ⟨hx, hn⟩
  exact (h.2 hmem).2 hu

theorem dominates_quotient (F : GradedExtension k K L) {S R : Subalgebra k L} (h : _root_.Desingularization.LogRegularModels.Dominates S R) : _root_.Desingularization.LogRegularModels.Dominates (F.degreeZero S) (F.degreeZero R) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun x hx => (Subalgebra.mem_comap _ _ _).2 (h1 ((Subalgebra.mem_comap _ _ _).1 hx)), ?_⟩
  rintro f ⟨hfR, hfn⟩
  have hfR' : F.embedding f ∈ R := (Subalgebra.mem_comap _ _ _).1 hfR
  refine ⟨(Subalgebra.mem_comap _ _ _).2 (h1 hfR'), fun hu => hfn ?_⟩
  obtain ⟨-, hf0, hfi⟩ := hu
  have hfi' : F.embedding f⁻¹ ∈ S := (Subalgebra.mem_comap _ _ _).1 hfi
  have hS : _root_.Desingularization.LogRegularModels.IsUnitIn S (F.embedding f) :=
    ⟨h1 hfR', (map_ne_zero F.embedding).2 hf0, by rw [← map_inv₀]; exact hfi'⟩
  have hR := isUnitIn_of_dominates ⟨h1, h2⟩ hfR' hS
  refine ⟨hfR, hf0, (Subalgebra.mem_comap _ _ _).2 ?_⟩
  rw [map_inv₀]
  exact hR.2.2

theorem monomial_mem_of_mem_coefficients (F : GradedExtension k K L) {charts : Set (Subalgebra k L)} {R0 : Subalgebra k K} {B : Subalgebra k L} (l : ℤ)
    (hR0B : ∀ r ∈ R0, F.embedding r ∈ B)
    (hB : ∀ A₁ ∈ charts, R0 ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A₁) → Algebra.adjoin k ((F.embedding '' (R0 : Set K)) ∪ (A₁ : Set L)) ≤ B) :
    ∀ g ∈ weightIdeal F charts l R0, F.embedding g * F.gradingElement ^ l ∈ B := by
  intro g hg
  have hg' : g ∈ Submodule.span R0 {g | ∃ A ∈ charts, R0 ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A) ∧
      F.embedding g * F.gradingElement ^ l ∈ Algebra.adjoin k ((F.embedding '' (R0 : Set K)) ∪ (A : Set L))} := hg
  clear hg
  induction hg' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A₁, hA₁, hR0A₁, hx⟩ := hx
    exact hB A₁ hA₁ hR0A₁ hx
  | zero =>
    rw [map_zero, zero_mul]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add, add_mul]
    exact add_mem hx hy
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul, mul_assoc]
    exact mul_mem (hR0B r r.2) hx

private theorem exists_div_of_mem_adjoin_of_forall {A R' : Subalgebra k L} {s : Set L}
    (hs : ∀ x ∈ s, ∃ a ∈ A, ∃ b ∈ A, _root_.Desingularization.LogRegularModels.IsUnitIn R' b ∧ x = a / b)
    {x : L} (hx : x ∈ Algebra.adjoin k (s ∪ (A : Set L))) :
    ∃ a ∈ A, ∃ b ∈ A, _root_.Desingularization.LogRegularModels.IsUnitIn R' b ∧ x = a / b := by
  have h1 : _root_.Desingularization.LogRegularModels.IsUnitIn R' 1 := ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact hs x hx
    · exact ⟨x, hx, 1, one_mem _, h1, (div_one x).symm⟩
  | algebraMap r => exact ⟨algebraMap k L r, Subalgebra.algebraMap_mem A r, 1, one_mem _, h1, (div_one _).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, hub, rfl⟩ := hx
    obtain ⟨a', ha', b', hb', hub', rfl⟩ := hy
    exact ⟨a * b' + b * a', add_mem (mul_mem ha hb') (mul_mem hb ha'), b * b', mul_mem hb hb',
      _root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mul hub hub', div_add_div _ _ hub.2.1 hub'.2.1⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, hub, rfl⟩ := hx
    obtain ⟨a', ha', b', hb', hub', rfl⟩ := hy
    exact ⟨a * a', mul_mem ha ha', b * b', mul_mem hb hb',
      _root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mul hub hub', div_mul_div_comm _ _ _ _⟩

theorem mem_spec_of_mem_spec_adjoin (F : GradedExtension k K L) {A : Subalgebra k L} {R0 : Subalgebra k K} (hR0 : R0 ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A))
    {R' : Subalgebra k L} (hR' : R' ∈ _root_.Desingularization.LogRegularModels.spec (Algebra.adjoin k ((F.embedding '' (R0 : Set K)) ∪ (A : Set L)))) :
    R' ∈ _root_.Desingularization.LogRegularModels.spec A := by
  obtain ⟨p, hp, rfl⟩ := hR0
  obtain ⟨q, hq, rfl⟩ := hR'
  have hAC : A ≤ Algebra.adjoin k ((F.embedding '' ((_root_.Desingularization.LogRegularModels.localizationAt (F.degreeZero A) p : Subalgebra k K) : Set K)) ∪ (A : Set L)) :=
    fun x hx => Algebra.subset_adjoin (Or.inr hx)
  have hCR := _root_.Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt
    (Algebra.adjoin k ((F.embedding '' ((_root_.Desingularization.LogRegularModels.localizationAt (F.degreeZero A) p : Subalgebra k K) : Set K)) ∪ (A : Set L))) q
  have hAR := hAC.trans hCR
  have hloc := _root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalSubalgebra_localizationAt hq
  have hs : ∀ x ∈ F.embedding '' ((_root_.Desingularization.LogRegularModels.localizationAt (F.degreeZero A) p : Subalgebra k K) : Set K),
      ∃ a ∈ A, ∃ b ∈ A, _root_.Desingularization.LogRegularModels.IsUnitIn
        (_root_.Desingularization.LogRegularModels.localizationAt (Algebra.adjoin k ((F.embedding '' ((_root_.Desingularization.LogRegularModels.localizationAt (F.degreeZero A) p : Subalgebra k K) : Set K)) ∪ (A : Set L))) q) b ∧ x = a / b := by
    rintro x ⟨r, hr, rfl⟩
    obtain ⟨a, b, hb, rfl⟩ := (_root_.Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_localizationAt_iff hp).1 hr
    have hbu := _root_.Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.isUnitIn_localizationAt (p := p) hb
    refine ⟨F.embedding a, a.2, F.embedding b, b.2, ⟨hAR b.2, (map_ne_zero F.embedding).2 hbu.2.1, ?_⟩, map_div₀ _ _ _⟩
    rw [← map_inv₀]
    exact hCR (Algebra.subset_adjoin (Or.inl ⟨_, hbu.2.2, rfl⟩))
  have hLoc : _root_.Desingularization.SemistableReduction.BirationalAlgebra.IsLocalizationOf A
      (_root_.Desingularization.LogRegularModels.localizationAt (Algebra.adjoin k ((F.embedding '' ((_root_.Desingularization.LogRegularModels.localizationAt (F.degreeZero A) p : Subalgebra k K) : Set K)) ∪ (A : Set L))) q) := by
    refine ⟨hAR, fun x hx => ?_⟩
    obtain ⟨c, d, hd, rfl⟩ := (_root_.Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_localizationAt_iff hq).1 hx
    obtain ⟨a1, ha1, b1, hb1, hu1, hc⟩ := exists_div_of_mem_adjoin_of_forall hs c.2
    obtain ⟨a2, ha2, b2, hb2, hu2, hd'⟩ := exists_div_of_mem_adjoin_of_forall hs d.2
    have hdu := _root_.Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.isUnitIn_localizationAt (p := q) hd
    have ha2' : a2 = (d : L) * b2 := by
      rw [hd']
      field_simp [hu2.2.1]
    refine ⟨a1 * b2, mul_mem ha1 hb2, b1 * a2, mul_mem hb1 ha2, ?_, ?_⟩
    · rw [ha2']
      exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mul hu1 (_root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mul hdu hu2)
    · rw [hc, hd', div_div_div_eq]
  have heq := _root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.eq_localizationAt_comapMaximalIdeal hloc hLoc
  refine ⟨_, ?_, heq⟩
  unfold _root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.comapMaximalIdeal
  exact Ideal.IsPrime.comap _

private theorem weight_mul_pos {s δ : ℤ} {Nw : ℕ} (hs : s = 1 ∨ s = -1) (hδ : δ ≠ 0) (hd : δ.natAbs ∣ Nw)
    (hsδ : 0 < s * δ) : δ * ((Nw / δ.natAbs : ℕ) : ℤ) = s * (Nw : ℤ) := by
  obtain ⟨c, rfl⟩ := hd
  rw [Nat.mul_div_cancel_left c (Int.natAbs_pos.2 hδ)]
  push_cast
  rcases hs with rfl | rfl
  · rw [abs_of_pos (by linarith)]; ring
  · rw [abs_of_neg (by linarith)]; ring

private theorem weight_mul_neg {s δ : ℤ} {Nw : ℕ} (hs : s = 1 ∨ s = -1) (hδ : δ ≠ 0) (hd : δ.natAbs ∣ Nw)
    (hsδ : s * δ < 0) : δ * ((Nw / δ.natAbs : ℕ) : ℤ) = -(s * (Nw : ℤ)) := by
  obtain ⟨c, rfl⟩ := hd
  rw [Nat.mul_div_cancel_left c (Int.natAbs_pos.2 hδ)]
  push_cast
  rcases hs with rfl | rfl
  · rw [abs_of_neg (by linarith)]; ring
  · rw [abs_of_pos (by linarith)]; ring

theorem exists_integral_of_weight_condition (F : GradedExtension k K L) (hV : IntegralOverWeightedGenerators F) {charts : Set (Subalgebra k L)} {A : Subalgebra k L} {G : Set L}
    {R0 : Subalgebra k K} {j : K} {s : ℤ} {Nw : ℕ} (hs : s = 1 ∨ s = -1) (hNw : 0 < Nw) (hAc : A ∈ charts)
    (hAG : A = Algebra.adjoin k G) (hGd : ∀ y ∈ G, ∃ δ : ℤ, y ∈ F.homogeneousPart δ ∧ (δ ≠ 0 → δ.natAbs ∣ Nw))
    (hR0 : R0 ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A)) (hj : j ≠ 0)
    (huC : F.embedding j * F.gradingElement ^ (s * Nw) ∈ Algebra.adjoin k ((F.embedding '' (R0 : Set K)) ∪ (A : Set L))) :
    ∀ (t : ℤ) (a : L), a ∈ A → a ∈ F.homogeneousPart (t * (s * Nw)) →
      ∃ x : K, IsIntegral (Algebra.adjoin k ((R0 : Set K) ∪ (fun f => f / j) '' weightIdeal F charts (s * Nw) R0)) x ∧
        F.embedding x = a * (F.embedding j * F.gradingElement ^ (s * (Nw : ℤ))) ^ (-t) := by
  intro t a ha hat
  have hw : ∀ (n : ℤ) (x : L), x ∈ F.homogeneousPart n ↔ ∃ g, x = F.embedding g * F.gradingElement ^ n :=
    fun n x => F.mem_grading_iff n x
  have hj0 : F.embedding j ≠ 0 := (map_ne_zero F.embedding).2 hj
  have ht0 : F.gradingElement ≠ 0 := fun h0 => F.transcendental (h0 ▸ isAlgebraic_zero)
  have htN : F.gradingElement ^ (s * (Nw : ℤ)) ≠ 0 := zpow_ne_zero _ ht0
  have hle : F.degreeZero A ≤ R0 := by
    obtain ⟨p, -, hp⟩ := hR0
    rw [hp]
    exact _root_.Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt _ p
  have hGA : ∀ y ∈ G, y ∈ A := fun y hy => by rw [hAG]; exact Algebra.subset_adjoin hy
  have hWI : ∀ g : K, F.embedding g * F.gradingElement ^ (s * (Nw : ℤ)) ∈
      Algebra.adjoin k ((F.embedding '' (R0 : Set K)) ∪ (A : Set L)) →
      g ∈ weightIdeal F charts (s * Nw) R0 := fun g hg =>
    Submodule.subset_span ⟨A, hAc, hR0, hg⟩
  have hT0 : ∀ g ∈ weightIdeal F charts (s * Nw) R0,
      g / j ∈ Algebra.adjoin k ((R0 : Set K) ∪ (fun f => f / j) '' weightIdeal F charts (s * Nw) R0) :=
    fun g hg => Algebra.subset_adjoin (Or.inr ⟨g, hg, rfl⟩)
  have hAadj : ∀ x ∈ A, x ∈ Algebra.adjoin k ((F.embedding '' (R0 : Set K)) ∪ (A : Set L)) :=
    fun x hx => Algebra.subset_adjoin (Or.inr hx)
  refine hV G _ _ s Nw hs hNw (mul_ne_zero hj0 htN) ((hw _ _).2 ⟨j, rfl⟩) ?_ t a (by rw [← hAG]; exact ha) hat
  intro y hy
  obtain ⟨δ, hyδ, hdiv⟩ := hGd y hy
  obtain ⟨g0, hg0⟩ := (hw δ y).1 hyδ
  have hyA := hGA y hy
  refine ⟨δ, hyδ, hdiv, ?_, ?_, ?_⟩
  · intro hδ
    subst hδ
    rw [zpow_zero, mul_one] at hg0
    refine ⟨g0, Algebra.subset_adjoin (Or.inl (hle ((Subalgebra.mem_comap _ _ _).2 (hg0 ▸ hyA)))), hg0.symm⟩
  · intro hsδ
    have hδ0 : δ ≠ 0 := by rintro rfl; simp at hsδ
    have hm := weight_mul_pos hs hδ0 (hdiv hδ0) hsδ
    have hym : y ^ (Nw / δ.natAbs) = F.embedding (g0 ^ (Nw / δ.natAbs)) * F.gradingElement ^ (s * (Nw : ℤ)) := by
      rw [hg0, mul_pow, map_pow, ← zpow_natCast (F.gradingElement ^ δ), ← zpow_mul, hm]
    refine ⟨g0 ^ (Nw / δ.natAbs) / j, hT0 _ (hWI _ ?_), ?_⟩
    · rw [← hym]
      exact hAadj _ (pow_mem hyA _)
    · rw [map_div₀, hym]
      field_simp
  · intro hsδ
    have hδ0 : δ ≠ 0 := by rintro rfl; simp at hsδ
    have hm := weight_mul_neg hs hδ0 (hdiv hδ0) hsδ
    have hym : y ^ (Nw / δ.natAbs) = F.embedding (g0 ^ (Nw / δ.natAbs)) * (F.gradingElement ^ (s * (Nw : ℤ)))⁻¹ := by
      rw [hg0, mul_pow, map_pow, ← zpow_natCast (F.gradingElement ^ δ), ← zpow_mul, hm, zpow_neg]
    have hmem : g0 ^ (Nw / δ.natAbs) * j ^ 2 ∈ weightIdeal F charts (s * Nw) R0 := by
      apply hWI
      have : F.embedding (g0 ^ (Nw / δ.natAbs) * j ^ 2) * F.gradingElement ^ (s * (Nw : ℤ)) =
          y ^ (Nw / δ.natAbs) * (F.embedding j * F.gradingElement ^ (s * (Nw : ℤ))) *
            (F.embedding j * F.gradingElement ^ (s * (Nw : ℤ))) := by
        rw [hym]
        simp only [map_mul, map_pow]
        field_simp
      rw [this]
      exact mul_mem (mul_mem (hAadj _ (pow_mem hyA _)) huC) huC
    have hx : g0 ^ (Nw / δ.natAbs) * j = (g0 ^ (Nw / δ.natAbs) * j ^ 2) / j := by
      field_simp
    refine ⟨g0 ^ (Nw / δ.natAbs) * j, hx ▸ hT0 _ hmem, ?_⟩
    rw [map_mul, hym]
    field_simp

end Desingularization.WeakFactorization.QuotientsAsBlowups

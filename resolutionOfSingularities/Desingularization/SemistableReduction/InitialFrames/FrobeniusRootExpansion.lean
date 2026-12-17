import Desingularization.SemistableReduction.InitialFrames.VerticalTranslation
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.ModelCoordinates
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K Q : Type u} [Field k] [Field K] [Algebra k K] [NormedField Q] [IsUltrametricDist Q]
  [CompleteSpace Q] [Algebra k Q] {n : ℕ} {M : IntermediateField k K}

noncomputable def translatedExpansion (Φs : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (hΦ : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Φs h)) (j : ℕ) {x : Fin n → Q}
    (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q where
  toFun h := Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translateVertical j x) (Φs h)
  map_one' := by rw [map_one, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_one]
  map_mul' a b := by
    obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hx
    rw [map_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_mul (admissible_translateVertical j hρ1.le hρ) hρ0 hρ1 (hΦ a) (hΦ b)]
  map_zero' := by rw [map_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero]
  map_add' a b := by
    obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hx
    rw [map_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add (admissible_translateVertical j hρ1.le hρ) hρ0 hρ1 (hΦ a) (hΦ b)]
  commutes' c := by
    show Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translateVertical j x) (Φs (algebraMap k M c)) = _
    rw [Φs.commutes, MvPowerSeries.algebraMap_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C]

lemma translatedExpansion_apply (Φs : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (hΦ : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Φs h)) (j : ℕ) {x : Fin n → Q}
    (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) (h : M) : translatedExpansion Φs hΦ j hx h = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translateVertical j x) (Φs h) := rfl

end

section
variable {k K Q : Type u} [Field k] [Field K] [Algebra k K] [NormedField Q] [IsUltrametricDist Q]
  [Algebra k Q] {p : ℕ} [Fact p.Prime] [CharP Q p] [PerfectRing Q p] {M : IntermediateField k K}

lemma pow_iterateFrobeniusEquiv_symm_eq_self (A : ℕ) (y : Q) : ((iterateFrobeniusEquiv Q p A).symm y) ^ p ^ A = y := by
  have h := (iterateFrobeniusEquiv Q p A).apply_symm_apply y
  rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def] at h
  exact h

lemma iterateFrobeniusEquiv_symm_pow_eq_self (A : ℕ) (x : Q) : (iterateFrobeniusEquiv Q p A).symm (x ^ p ^ A) = x := by
  have h := (iterateFrobeniusEquiv Q p A).symm_apply_apply x
  rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def] at h
  exact h

lemma iterateFrobenius_iterateFrobeniusEquiv_symm (A : ℕ) (y : Q) : iterateFrobenius Q p A ((iterateFrobeniusEquiv Q p A).symm y) = y := by
  rw [iterateFrobenius_def]; exact pow_iterateFrobeniusEquiv_symm_eq_self A y

def iterateFrobeniusInto [CharP K p] (A : ℕ) (hA : ∀ g : K, g ^ p ^ A ∈ M) : K →+* M where
  toFun g := ⟨g ^ p ^ A, hA g⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp [mul_pow])
  map_zero' := Subtype.ext (by
    show (0 : K) ^ p ^ A = 0
    exact zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  map_add' a b := Subtype.ext (by simp [add_pow_char_pow])

noncomputable def frobeniusRootExpansion [CharP K p] {m : ℕ} (A : ℕ) (hA : ∀ g : K, g ^ p ^ A ∈ M)
    (Ψ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q where
  toRingHom := (map ((iterateFrobeniusEquiv Q p A).symm : Q →+* Q)).comp (Ψ.toRingHom.comp (iterateFrobeniusInto A hA))
  commutes' c := by
    simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
      MonoidHom.coe_coe, RingHom.coe_comp, Function.comp_apply]
    have e : iterateFrobeniusInto (M := M) A hA (algebraMap k K c) = algebraMap k M (c ^ p ^ A) :=
      Subtype.ext (by show (algebraMap k K c) ^ p ^ A = _; rw [map_pow]; rfl)
    rw [e, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Ψ.commutes, MvPowerSeries.algebraMap_apply,
      map_C, MvPowerSeries.algebraMap_apply]
    congr 1
    rw [map_pow]
    exact iterateFrobeniusEquiv_symm_pow_eq_self A _

lemma frobeniusRootExpansion_apply [CharP K p] {m : ℕ} (A : ℕ) (hA : ∀ g : K, g ^ p ^ A ∈ M) (Ψ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) (h : K) :
    frobeniusRootExpansion A hA Ψ h = map ((iterateFrobeniusEquiv Q p A).symm : Q →+* Q) (Ψ ⟨h ^ p ^ A, hA h⟩) := rfl

lemma norm_iterateFrobeniusEquiv_symm_pow (A : ℕ) (y : Q) : ‖(iterateFrobeniusEquiv Q p A).symm y‖ ^ p ^ A = ‖y‖ := by
  rw [← norm_pow, pow_iterateFrobeniusEquiv_symm_eq_self]

lemma norm_iterateFrobeniusEquiv_symm_le (A : ℕ) {y : Q} {c : ℝ} (hc : 0 ≤ c) (h : ‖y‖ ≤ c ^ p ^ A) :
    ‖(iterateFrobeniusEquiv Q p A).symm y‖ ≤ c := by
  have hq : p ^ A ≠ 0 := (pow_pos (Fact.out : p.Prime).pos A).ne'
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) hc hq, norm_iterateFrobeniusEquiv_symm_pow]; exact h

lemma norm_iterateFrobeniusEquiv_symm_lt_one (A : ℕ) {y : Q} (h : ‖y‖ < 1) : ‖(iterateFrobeniusEquiv Q p A).symm y‖ < 1 := by
  have hq : p ^ A ≠ 0 := (pow_pos (Fact.out : p.Prime).pos A).ne'
  rw [← pow_lt_one_iff_of_nonneg (norm_nonneg _) hq, norm_iterateFrobeniusEquiv_symm_pow]; exact h

lemma evalAt_map_iterateFrobeniusEquiv_symm [CompleteSpace Q] {m : ℕ} (A : ℕ) {z : Fin m → Q} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => (iterateFrobeniusEquiv Q p A).symm (z l))
      (map ((iterateFrobeniusEquiv Q p A).symm : Q →+* Q) F) =
      (iterateFrobeniusEquiv Q p A).symm (Desingularization.NonarchimedeanAnalysis.evalTsum z F) := by
  set φ := (iterateFrobeniusEquiv Q p A).symm
  have hw : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun l => φ (z l) := fun l => norm_iterateFrobeniusEquiv_symm_lt_one A (hz l)
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (φ : Q →+* Q) F) := by
    obtain ⟨C0, hC⟩ := hF
    refine ⟨max 1 C0, fun I => ?_⟩
    rw [coeff_map]
    by_cases h1 : ‖φ (coeff I F)‖ ≤ 1
    · exact h1.trans (le_max_left _ _)
    · push_neg at h1
      have hq : 1 ≤ p ^ A := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
      calc ‖φ (coeff I F)‖ ≤ ‖φ (coeff I F)‖ ^ p ^ A := le_self_pow₀ h1.le (by omega)
        _ = ‖coeff I F‖ := norm_iterateFrobeniusEquiv_symm_pow A _
        _ ≤ max 1 C0 := (hC I).trans (le_max_right _ _)
  have hs := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hw hb).hasSum
  have hcont : Continuous (iterateFrobenius Q p A) := by
    have : (iterateFrobenius Q p A : Q → Q) = fun x => x ^ p ^ A := by
      funext x; exact iterateFrobenius_def p A x
    rw [this]; exact continuous_pow _
  have h2 := hs.map (iterateFrobenius Q p A).toAddMonoidHom hcont
  have e : ((iterateFrobenius Q p A).toAddMonoidHom ∘ fun I => coeff I (map (φ : Q →+* Q) F) *
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun l => φ (z l)) I) = fun I => coeff I F * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval z I := by
    funext I
    simp only [Function.comp_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, map_mul,
      coeff_map]
    have h3 : ∀ y : Q, iterateFrobenius Q p A (φ y) = y := fun y => iterateFrobenius_iterateFrobeniusEquiv_symm A y
    show iterateFrobenius Q p A (φ (coeff I F)) * _ = _
    rw [h3]
    congr 1
    simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, map_prod, map_pow, h3]
  rw [e] at h2
  have h4 : iterateFrobenius Q p A (Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => φ (z l)) (map (φ : Q →+* Q) F)) = Desingularization.NonarchimedeanAnalysis.evalTsum z F := by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq z F, h2.tsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]; rfl
  rw [← h4, iterateFrobenius_def, iterateFrobeniusEquiv_symm_pow_eq_self]

end

end Desingularization.SemistableReduction.AffinoidFrames.ModelCoordinates
